# O4 is not a single axiom for classical C/o logic

`O4Refutation.lean` is a self-contained Lean 4 proof that

    O4 = CCCpqCorCsCCrpCtp  =  ((p → q) → (⊤ → r)) → (s → ((r → p) → (t → p)))

is not a single axiom for classical sentential logic in implication and verum (C/o).

It proves two statements:

- `answer`: transitivity, (p → q) → ((q → r) → (p → r)), is a tautology that cannot be derived from O4 by substitution and modus ponens.
- `notL4`: the basis axiom L4 = CCCpqrCCrpCsp cannot be derived either.

Condensed detachment derives no more than substitution and modus ponens, so O4 is not a single axiom under condensed detachment either. The same holds for its instance O4[t:=s] = CCCpqCorCsCCrpCsp.

B. Fitelson and M. Walsh, *New Short(est) Single Axioms for Classical Logic* (forthcoming, Australasian Journal of Logic), list O4 as the last unsettled 17-symbol C/o candidate. By their Theorem 3, the result means no single axiom for C/o has fewer than 19 symbols.

## What is claimed

Lines 14-56 of the file state the problem: formulas, two-valued truth, substitution, the axiom, derivability and `Goal`. Reading those lines is enough to know what is proved; Lean checks the rest.

## How the proof works

The proof defines a set of formulas by eleven formation rules and shows three things about it:

- it contains every substitution instance of O4;
- it is closed under modus ponens;
- it contains neither transitivity nor L4.

## Checking

The proof needs Lean 4.33.1 with its core library only: no Mathlib and no Lake project.

    lean O4Refutation.lean

The `lean-toolchain` file pins that version under elan. Without elan's directory override, run:

    elan run leanprover/lean4:v4.33.1 lean O4Refutation.lean

The last two lines of output list the axioms the proofs use: only `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

GPT-6.3 Astra wrote the main proof, working alone with no internet access and given only the problem statement. The `notL4` lemma was added during review and reuses Astra's invariant unchanged.
