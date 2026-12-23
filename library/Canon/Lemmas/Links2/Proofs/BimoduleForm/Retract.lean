import Canon.Lemmas.Subfactor.InnerProductBimoduleRetract
import Canon.Published2.BimoduleForm.Summand

/-!
# Inner products on direct summands

The proofs restrict an inner product of a bimodule to a direct summand by means of a retraction and
of a self-adjoint projection onto the image of the summand. The official restriction takes both from
one map, a retraction whose projection is self-adjoint. Both give the same inner products.

## Main results

* `Published2.Links.BimoduleForm.ofRetract_eq_summand`: a restriction of the proofs is official.
* `Published2.Links.BimoduleForm.summand_eq_ofRetract`: the official restrictions occur there.
-/

open CategoryTheory TensorProduct Subfactor

universe u

namespace Published2.Links.BimoduleForm

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
  (ψ : BimodPairing Y) {i : X ⟶ Y}

/-- **The restrictions of the proofs are official**, for every direct summand and every self-adjoint
projection onto it: the retraction is followed by the projection. -/
theorem ofRetract_eq_summand {r : Y ⟶ X} (hir : i ≫ r = 𝟙 X) {p : Y ⟶ Y}
    (hp : ∀ y y' : Y, ψ (p.hom y) y' = ψ y (p.hom y')) (hep : p ≫ r ≫ i = p) (hpi : i ≫ p = i) :
    ∃ (h : i ≫ p ≫ r = 𝟙 X) (h' : BimoduleForm.adjoint ψ ψ ((p ≫ r) ≫ i) = (p ≫ r) ≫ i),
      ψ.ofRetract i r hir p hp hep hpi = BimoduleForm.summand ψ h h' := by
  refine ⟨by rw [← Category.assoc, hpi, hir], ?_, rfl⟩
  rw [Category.assoc, hep]
  exact (BimoduleForm.existsUnique_adjoint ψ ψ p).unique
    (BimoduleForm.existsUnique_adjoint ψ ψ p).choose_spec.1 hp

/-- **The official restrictions are restrictions of the proofs.** -/
theorem summand_eq_ofRetract {r : Y ⟶ X} (hir : i ≫ r = 𝟙 X)
    (hr : BimoduleForm.adjoint ψ ψ (r ≫ i) = r ≫ i) :
    ∃ hp hep hpi, BimoduleForm.summand ψ hir hr = ψ.ofRetract i r hir (r ≫ i) hp hep hpi := by
  refine ⟨fun y y' => ?_, ?_, ?_, rfl⟩
  · have h := (BimoduleForm.existsUnique_adjoint ψ ψ (r ≫ i)).choose_spec.1 y y'
    rwa [← BimoduleForm.adjoint, hr] at h
  · rw [Category.assoc, ← Category.assoc i, hir, Category.id_comp]
  · rw [← Category.assoc, hir, Category.id_comp]

end Published2.Links.BimoduleForm
