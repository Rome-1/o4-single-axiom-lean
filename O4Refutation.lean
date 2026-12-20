/-! O4 = CCCpqCorCsCCrpCtp is not a single axiom for classical C/o logic.

Lines 14-56 state the problem: formulas, two-valued truth, substitution, the axiom O4, derivability
`Der` (substitution instances of O4 closed under modus ponens), and `Goal` (every tautology is
derivable). Only this part needs reading to know what is claimed; the rest is checked by Lean.

`answer : Refute` proves `¬ Goal`: transitivity CCpqCCqrCpr is a tautology with no derivation.
`notL4` proves that the basis formula L4 = CCCpqrCCrpCsp is not derivable either.
The final two lines print the axioms each proof uses.

Check with Lean 4.33.1 alone (no Mathlib, no project):
  elan run leanprover/lean4:v4.33.1 lean O4Refutation.lean -/

/-! Is O4 = CCCpqCorCsCCrpCtp a single axiom for classical logic in the language {→, ⊤}?

Formulas are built from variables, the verum `⊤` and implication. -/

inductive Fm where
  | v : Nat → Fm
  | top : Fm
  | imp : Fm → Fm → Fm

open Fm

/-- Truth value of a formula under a valuation of the variables; `⊤` is true and `→` is the
material conditional. -/
def eval (val : Nat → Bool) : Fm → Bool
  | v n => val n
  | top => true
  | imp a b => !eval val a || eval val b

/-- Two-valued validity: true under every valuation. -/
def Taut (φ : Fm) : Prop := ∀ val : Nat → Bool, eval val φ = true

/-- Simultaneous substitution of formulas for variables. -/
def subst (σ : Nat → Fm) : Fm → Fm
  | v n => σ n
  | top => top
  | imp a b => imp (subst σ a) (subst σ b)

/-- O4 = `CCCpqCorCsCCrpCtp` in Polish notation, with `C` implication and `o` verum,
where `p q r s t` are the variables `0 1 2 3 4`:
`((p → q) → (⊤ → r)) → (s → ((r → p) → (t → p)))`. -/
def O4 : Fm :=
  imp (imp (imp (v 0) (v 1)) (imp top (v 2))) (imp (v 3) (imp (imp (v 2) (v 0)) (imp (v 4) (v 0))))

/-- The formulas derivable from O4 by substitution and modus ponens: every substitution
instance of O4 is derivable, and `b` is derivable when `a → b` and `a` are. -/
inductive Der : Fm → Prop where
  | ax (σ : Nat → Fm) : Der (subst σ O4)
  | mp {a b : Fm} : Der (imp a b) → Der a → Der b

/-- Every tautology of {→, ⊤} is derivable from O4. -/
def Goal : Prop := ∀ φ : Fm, Taut φ → Der φ

def Refute : Prop := ¬ Goal

-- Proof

open Fm
infixr:60 " ⇒ " => Fm.imp

inductive Lift : Fm → Fm → Prop where
  | base : Lift a a
  | step : Lift a b → Lift a (top ⇒ b)

mutual
inductive Good : Fm → Prop where
  | ver : Good top
  | ident : Good (a ⇒ a)
  | weak : Good (a ⇒ b ⇒ a)
  | pref : Good b → Good (a ⇒ b)
  | raise : Good (a ⇒ b) → Good ((top ⇒ a) ⇒ b)
  | ax : Good (((a ⇒ b) ⇒ top ⇒ c) ⇒ d ⇒ (c ⇒ a) ⇒ e ⇒ a)
  | ax' : Good (((a ⇒ b) ⇒ top ⇒ c) ⇒ (c ⇒ a) ⇒ e ⇒ a)
  | left : Good (a ⇒ (a ⇒ b) ⇒ c ⇒ b)
  | right : Good (a ⇒ (b ⇒ a) ⇒ c ⇒ a)
  | one : Link a b → Good ((a ⇒ b) ⇒ b)
  | two : Link a b → Good ((a ⇒ b) ⇒ c ⇒ b)
inductive Link : Fm → Fm → Prop where
  | fst : Good a → Link a b
  | snd : Good b → Link a b
  | up : Lift a t → Link a (t ⇒ b)
  | down : Lift a t → Link (t ⇒ b) a
  | special : Link ((a ⇒ b) ⇒ c ⇒ b) (b ⇒ d)
  | rev : Link (b ⇒ d) ((a ⇒ b) ⇒ c ⇒ b)
end

theorem peel (h : Good (top ⇒ a)) : Good a := by
  cases h <;> first | assumption | exact .ver | exact .pref .ver | exact .two (.fst .ver) | exact .pref (.pref .ver)

theorem Lift.le (l : Lift a b) : sizeOf a ≤ sizeOf b := by
  induction l with
  | base => exact Nat.le_refl _
  | step _ ih => simp; omega

theorem Lift.pop (l : Lift a b) (h : Good b) : Good a := by
  induction l with
  | base => exact h
  | step _ ih => exact ih (peel h)

theorem Lift.push (l : Lift a b) (h : Good (a ⇒ c)) : Good (b ⇒ c) := by
  induction l with
  | base => exact h
  | step _ ih => exact .raise ih

theorem Lift.trans (l : Lift a b) (k : Lift b c) : Lift a c := by
  induction k with
  | base => exact l
  | step _ ih => exact .step ih

theorem Link.flip (h : Link a b) : Link b a := by
  cases h with
  | fst g => exact .snd g
  | snd g => exact .fst g
  | up g => exact .down g
  | down g => exact .up g
  | special => exact .rev
  | rev => exact .special

theorem axstep (h : Good ((a ⇒ b) ⇒ top ⇒ c)) : Link c a := by
  cases h with
  | ident | raise => exact .snd .ver
  | weak => exact .down .base
  | pref g => exact .fst (peel g)
  | ax => exact .special
  | two g => exact g.flip
  | one g =>
    cases g with
    | fst g => exact .snd g
    | snd g => exact .fst (peel g)
    | up l => exact .snd (l.pop .ver)
    | down l => exact .up (Lift.trans (.step .base) l)
    | special => exact .snd (.pref (.pref .ver))

theorem same (h : Link t b) (l : Lift b t) : Good b := by
  cases h with
  | fst g => exact l.pop g
  | snd g => exact g
  | up k => have hl := l.le; have hk := k.le; simp at hl; omega
  | down k => cases l; · have hk := k.le; simp at hk; omega
              exact k.pop .ver
  | special => cases l
  | rev => cases l; exact .pref (.pref .ver)
theorem more (h : Link t b) (l : Lift (c ⇒ b) t) : Good (c ⇒ b) := by
  cases h with
  | fst g => exact l.pop g
  | snd g => exact .pref g
  | up k => have hl := l.le; have hk := k.le; simp at hl; omega
  | down k => cases l; · exact k.push .ident
              exact .pref (k.pop .ver)
  | special => cases l; exact .pref .ident
  | rev => cases l; · exact .right
           exact .pref (.pref (.pref .ver))

theorem last (h : Link b (c ⇒ b)) : Good ((a ⇒ b) ⇒ c ⇒ b) := by
  cases h with
  | fst g => exact .pref (.pref g)
  | snd g => exact .pref g
  | up k => exact .pref (k.push .ident)
  | down k => have hk := k.le; simp at hk; omega
  | special => exact .pref .right
  | rev => exact .pref (.pref .ident)

theorem revstep (h : Good ((b ⇒ d) ⇒ (a ⇒ b) ⇒ c ⇒ b)) : Good ((a ⇒ b) ⇒ c ⇒ b) := by
  cases h with
  | weak => exact .pref .ident
  | pref g => exact g
  | raise => exact .pref (.pref .ver)
  | ax => exact .pref (.pref .ident)
  | left => exact .two (.down .base)
  | two k => exact last k
  | one k =>
    cases k with
    | fst g => exact .pref (.pref g)
    | snd g => exact g
    | up l => cases l; exact .two (.fst .ver)
    | down l => have hl := l.le; simp at hl; omega

theorem specialstep (h : Good (((a ⇒ b) ⇒ c ⇒ b) ⇒ b ⇒ d)) : Good (b ⇒ d) := by
  cases h with
  | weak => exact .right
  | pref g => exact g
  | ax => exact .left
  | one => exact .ident
  | two => exact .weak

theorem downstep (h : Good ((t ⇒ b) ⇒ a)) (l : Lift a t) : Good a := by
  have hl := l.le
  cases h with
  | ident | weak | left | right => simp at hl; omega
  | pref g => exact g
  | raise => exact l.pop .ver
  | ax => cases l; · exact .right
          exact .pref (.pref (.pref .ver))
  | ax' => cases l; exact .pref (.pref .ver)
  | one k => exact same k l
  | two k => exact more k l

theorem Lift.good (l : Lift a t) (h : Good a) : Good t := by
  induction l with
  | base => exact h
  | step _ ih => exact .pref ih

theorem upstep (h : Good (a ⇒ t ⇒ b)) (l : Lift a t) : Good (t ⇒ b) := by
  have hl := l.le
  cases h with
  | ident | one => simp at hl; omega
  | weak => exact l.push .ident
  | pref g => exact g
  | raise g => exact upstep g (Lift.trans (.step .base) l)
  | ax => exact l.push .ax'
  | ax' => cases l with
    | step k => have hk := k.le; simp at hk; omega
  | left => cases l with
    | step k => exact .pref (.pref (k.good .ver))
  | right => cases l; exact .two (.fst .ver)
  | two k => exact l.push (.one k)
termination_by sizeOf a
decreasing_by decreasing_tactic

theorem useLink (h : Link a b) (g : Good (a ⇒ b)) (prev : Good a → Good b) : Good b := by
  cases h with
  | fst k => exact prev k
  | snd k => exact k
  | up k => exact upstep g k
  | down k => exact downstep g k
  | special => exact specialstep g
  | rev => exact revstep g

theorem detach (h : Good (a ⇒ b)) (g : Good a) : Good b := by
  cases h with
  | ident => exact g
  | weak => exact .pref g
  | right => exact .pref (.pref g)
  | pref k => exact k
  | raise k => exact detach k (peel g)
  | ax => exact .pref (.two (axstep g))
  | ax' => exact .two (axstep g)
  | left => exact .two (.fst g)
  | one k => exact useLink k g (fun m => detach g m)
  | two k => exact .pref (useLink k g (fun m => detach g m))
termination_by sizeOf a
decreasing_by all_goals decreasing_tactic

theorem invariant (h : Der a) : Good a := by
  induction h with
  | ax σ => exact Good.ax (a := σ 0) (b := σ 1) (c := σ 2) (d := σ 3) (e := σ 4)
  | mp _ _ major minor => exact detach major minor

theorem answer : Refute := by
  intro complete
  have valid : Taut ((v 0 ⇒ v 1) ⇒ (v 1 ⇒ v 2) ⇒ v 0 ⇒ v 2) := by
    intro val
    simp only [eval]
    cases val 0 <;> cases val 1 <;> cases val 2 <;> decide
  have bad := invariant (complete _ valid)
  cases bad with
  | pref tail =>
    cases tail with
    | pref lastImp => cases lastImp with
      | pref atom => cases atom
    | two link => cases link with
      | fst atom | snd atom => cases atom



/-- The paper's criterion: a single axiom must derive the basis L4 = CCCpqrCCrpCsp, o.
L4 is not derivable from O4, so O4 fails that criterion directly, with no appeal to the
completeness of {L4, o}. -/
theorem notL4 : ¬ Der (((v 0 ⇒ v 1) ⇒ v 2) ⇒ (v 2 ⇒ v 0) ⇒ v 3 ⇒ v 0) := by
  intro h
  have bad := invariant h
  cases bad with
  | pref tail =>
    cases tail with
    | pref lastImp => cases lastImp with
      | pref atom => cases atom
    | two link => cases link with
      | fst atom | snd atom => cases atom

#print axioms answer
#print axioms notL4
