import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.TensorCat.PivotalDuals

/-!
# Pivotal duals of representations of a Hopf algebra

A pivotal element `g` of a Hopf algebra makes its finite-dimensional representations a pivotal
category.  The dual space `M*` has the evaluation `ψ ⊗ x ↦ ψ x` on one side and `x ⊗ ψ ↦ ψ (g x)` on
the other.

## Main results

* `Hopf.FDRep.isPivotal_iff`
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Hopf.FDRep

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {g : A} (hg : IsPivotalElem k g)

/-- A two-sided dual of a representation is pivotal if and only if some isomorphism to the dual
space carries its evaluations to `ψ ⊗ x ↦ ψ x` and `x ⊗ ψ ↦ ψ (g x)`. -/
theorem isPivotal_iff {M N : FDRep k A} {D : TwoSidedDualB M N} :
    letI := pivotalCategory hg
    D.IsPivotal ↔ ∃ φ : N ≅ dual M, ∀ (y : N.V) (x : M.V),
      D.right.evaluation'.1 (y ⊗ₜ x) = contractLeft k _ (φ.hom.1 y ⊗ₜ x) ∧
        D.left.evaluation'.1 (x ⊗ₜ y) = contractLeft k _ (φ.hom.1 y ⊗ₜ M.ρ g x) := by
  let := pivotalCategory hg
  rw [TwoSidedDualB.isPivotal_iff_exists_iso]
  refine exists_congr fun φ => ?_
  rw [TwoSidedDualB.Balanced, MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight,
    Category.id_comp]
  constructor
  · rintro ⟨h₁, h₂⟩ y x
    rw [← h₁, h₂]
    exact ⟨rfl, rfl⟩
  · intro h
    exact ⟨hom_ext (TensorProduct.ext' fun y x => (h y x).1.symm),
      hom_ext (TensorProduct.ext' fun x y => (h y x).2)⟩

end Hopf.FDRep
