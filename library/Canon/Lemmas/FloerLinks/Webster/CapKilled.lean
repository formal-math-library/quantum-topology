import Canon.FoamCategories.Webster.Coevaluation

/-!
# What the box of a cap kills

Below the maximum of a cap at a place `x` the element `z` of the algebra at the bottom stands for
the cap with `z` under it. This file names the right ideal of the `z` that the box of the cap
kills, the two chains of crossings that take a strand under the cap, and the two loops they form
(Webster, Lemma 7.16).

## Main definitions

* `FloerLinks.Webster.boxKilled`: the right ideal killed by the box.
* `FloerLinks.Webster.chainFromLeft`, `FloerLinks.Webster.chainFromRight`: the crossings of
  the relations of the cap.
* `FloerLinks.Webster.HasCapLoops`: a loop under the cap is the scalar.
-/

universe u v

open MulOpposite

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

/-- The right ideal of what is killed below the maximum at `x`: the complement of the box, and
the images of what is killed in the module of the box. -/
noncomputable def boxKilled (x : CapPlace lamPlus j ν) :
    Submodule (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))ᵐᵒᵖ
      (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
  Submodule.span _ (insert (1 - capIdem C Q w x) ((fun v => insertDiagram x v) ''
    {v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)) |
      TensorProductAlgebra.flip Q (capPair lamPlus j)
          (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
        Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
          (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
            Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)))}))

/-- The crossings that take the black strand on the right of the maximum at `y` to the left of
the maximum, under the cap, as in the relations of the cap. -/
noncomputable def chainFromLeft (y : CapPlace lamPlus j ν) :
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  redAt Q lamPlus j.castSucc *
    ((List.range (Multiset.card (capContent C w lamPlus j))).map
      fun i => crossAt Q lamPlus (y.pos + i)).prod *
    redAt Q lamPlus j.succ * capIdem C Q w y

/-- The crossings that take the black strand on the right of the maximum at `x` under the cap to
the place `y`, as in the relations of the cap. -/
noncomputable def chainFromRight (x y : CapPlace lamPlus j ν) :
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  redAt Q lamPlus j.succ *
    ((List.range (Multiset.card (capContent C w lamPlus j))).reverse.map
      fun i => crossAt Q lamPlus (x.pos + i)).prod *
    redAt Q lamPlus j.castSucc * capIdem C Q w y

variable (lamPlus j ν) in
/-- Webster, Lemma 7.16: a black strand that goes under the cap and back is, modulo what the box
kills, the straight strand times the scalar of the cap. Here `p` has the strand on the right of
the maximum and `q` on its left. -/
abbrev HasCapLoops : Prop :=
  ∀ (p q : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)), p.triple = q.triple →
    p.Passes q b →
    chainFromRight C Q w p q * chainFromLeft C Q w p -
        capScalar C Q w lamPlus j (p.triple.seq b) • capIdem C Q w p ∈ boxKilled C Q D w p ∧
    chainFromLeft C Q w p * chainFromRight C Q w p q -
        capScalar C Q w lamPlus j (p.triple.seq b) • capIdem C Q w q ∈ boxKilled C Q D w q

end FloerLinks.Webster
