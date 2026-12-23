import Canon.Lemmas.FloerLinks.Webster.CapKilled

/-!
# The bimodule of a coevaluation at one triple above

Above the cap fix a triple and a place `x` of the maximum over it. What the element `z` below
stands for is the class of `FoamCat.Webster.capTensor 1 x z`. The statement of this file is that
these classes give the part of the bimodule at that triple and that exactly the right ideal
`FloerLinks.Webster.boxKilled` of the box goes to zero, so that this part is the module of the
box with straight strands added (Webster, Lemma 7.17).

## Main definitions

* `FloerLinks.Webster.capRelations`: the left ideal of the relations of the bimodule.
* `FloerLinks.Webster.HasCapModules`: the part at each triple is the module of the box.
-/

universe u v

open MulOpposite
open scoped TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
  {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (ν : Multiset I)

/-- The left ideal by which the bimodule of a coevaluation is the quotient. -/
noncomputable def capRelations :
    Submodule (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
  Submodule.span _ (capKilled C Q D w lamPlus j ν :
    Set (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)))

/-- The classes below a place `x` give the part of the bimodule at the triple of `x`, and only
the box is killed. -/
abbrev HasCapModules : Prop :=
  ∀ x : CapPlace lamPlus j ν,
    (∀ z, capTensor C Q w 1 x z ∈ capRelations C Q D w lamPlus j ν ↔
      z ∈ boxKilled C Q D w x) ∧
    ∀ a, ∃ z, (TensorProductAlgebra.idem Q _ x.triple ⊗ₜ 1) * a - capTensor C Q w 1 x z ∈
      capRelations C Q D w lamPlus j ν

end FloerLinks.Webster
