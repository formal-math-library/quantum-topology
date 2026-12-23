/-
Every ribbon structure on the representations of a finite-dimensional Hopf algebra comes from
exactly one universal R-matrix with a ribbon element.
-/
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Lemmas.Checks.Hopf.Braidings
import Canon.Lemmas.Hopf.TwistReconstruction

/-!
# Ribbon elements are ribbon structures

Let `A` be a finite-dimensional Hopf algebra. A braiding of the category of its
finite-dimensional representations together with a twist is a ribbon structure exactly when it
is the one that a universal R-matrix and a ribbon element give, and these are determined by it.

## Main results

* `Hopf.FDRep.existsUnique_ribbonCategory_eq`: every ribbon structure comes from exactly one
  ribbon Hopf algebra.
* `Hopf.FDRep.isRibbon_ribbonCategory_symm_iff`: the twist is the action of `v⁻¹`, and that of `v`
  is a twist only if `(R₂₁ R)² = 1`.
-/

universe u v

open CategoryTheory TensorProduct MonoidalCategory

namespace Hopf.FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- **Ribbon structures on the finite-dimensional representations** of a finite-dimensional Hopf
algebra `A`, that is pairs of a braiding and a twist with the laws of a ribbon category, are the
ribbon categories of the ribbon Hopf algebras `(A, R, v)`, each for exactly one `(R, v)`. -/
theorem existsUnique_ribbonCategory_eq
    (C : {c : BraidedCategory (FDRep k A) × (𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) //
      @TensorCat.IsRibbon (FDRep k A) _ _ c.1 _ c.2}) :
    ∃! p : (A ⊗[k] A) × A, ∃ hv : IsRibbonElement k p.1 p.2, ribbonCategory hv = C := by
  obtain ⟨⟨b, θ⟩, hθ⟩ := C
  obtain ⟨R, ⟨hR, hb⟩, hu⟩ := Checks.Braidings.existsUnique_braiding_val_eq b
  obtain rfl : b = braidedCategory hR := by
    have h : b.braiding = (braidedCategory hR).braiding :=
      funext₂ fun M N => Iso.ext (hom_ext (hb M N))
    cases b
    cases h
    rfl
  -- the two laws of the twist, read on the regular representation
  have h₁ := congrArg Subtype.val (hθ.1 (regular k A) (regular k A))
  have h₂ := congrArg Subtype.val (hθ.2 (regular k A))
  have hv : IsRibbonElement k R (Ring.inverse (natElem θ.hom)) :=
    hR.isRibbonElement_inverse_of_regular (isUnit_natElem_hom θ) (natElem_central θ.hom)
      ((app_val θ.hom _).symm.trans (h₁.trans (by rw [← app_val]; rfl)))
      ((app_val θ.hom _).symm.trans (h₂.symm.trans ((rightAdjointMate_val _).trans
        (by rw [← app_val]))))
  have hinv {w : A} (hw : IsUnit w) : Ring.inverse (Ring.inverse w) = w := by
    obtain ⟨w, rfl⟩ := hw
    rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  refine ⟨(R, _), ⟨hv, Subtype.ext (Prod.ext rfl (Iso.ext (NatTrans.ext (funext fun M =>
    hom_ext ((congrArg M.ρ (hinv (isUnit_natElem_hom θ))).trans (app_val θ.hom M).symm)))))⟩, ?_⟩
  rintro ⟨S, w⟩ ⟨hw, h⟩
  have h₃ (M N : FDRep k A) := congrArg (fun C => (C.1.1.braiding M N).hom.1) h
  obtain rfl : S = R := hu S ⟨hw.toIsUniversalRMatrix, fun M N => (h₃ M N).symm⟩
  have h₄ : regularEquiv k A (Ring.inverse w * 1) =
      (θ.hom.app (regular k A)).1 (regularEquiv k A 1) := (regular_ρ_apply _ _).symm.trans
    (congrArg (fun C => (C.1.2.hom.app (regular k A)).1 (regularEquiv k A 1)) h)
  rw [mul_one, ← regularEquiv_natElem] at h₄
  exact Prod.ext rfl ((hinv hw.isUnit_ribbon).symm.trans
    (congrArg Ring.inverse ((regularEquiv k A).injective h₄)))

/-- The inverse twist acts as the ribbon element `v` itself. It is a ribbon structure for the same
braiding only if the double braiding has square one. -/
theorem isRibbon_ribbonCategory_symm_iff {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    @TensorCat.IsRibbon (FDRep k A) _ _ (ribbonCategory hv).1.1 _ (ribbonCategory hv).1.2.symm ↔
      (TensorProduct.comm k A A R * R) ^ 2 = 1 := by
  have hu : IsUnit (v ⊗ₜ[k] v) := by
    refine ⟨⟨v ⊗ₜ v, Ring.inverse v ⊗ₜ Ring.inverse v, ?_, ?_⟩, rfl⟩
    · rw [Algebra.TensorProduct.tmul_mul_tmul, Ring.mul_inverse_cancel v hv.isUnit_ribbon]
      rfl
    · rw [Algebra.TensorProduct.tmul_mul_tmul, Ring.inverse_mul_cancel v hv.isUnit_ribbon]
      rfl
  have key : (TensorProduct.comm k A A R * R) ^ 2 = 1 ↔
      Coalgebra.comul (R := k) v = v ⊗ₜ v * (TensorProduct.comm k A A R * R) := by
    refine ⟨fun h => ?_, fun h => hu.mul_left_cancel ?_⟩
    · rw [← hv.comul_mul, mul_assoc, ← sq, h, mul_one]
    · rw [sq, ← mul_assoc, ← h, hv.comul_mul, mul_one]
  rw [key]
  refine ⟨fun h => comul_eq_of_tensorRep_regular (congrArg Subtype.val (h.1 _ _)),
    fun h => ⟨fun M N => hom_ext ?_, fun M => hom_ext ?_⟩⟩
  · change extTensorRep M.ρ N.ρ (Coalgebra.comul v) = TensorProduct.map (M.ρ v) (N.ρ v) ∘ₗ
      braidMap R N.ρ M.ρ ∘ₗ braidMap R M.ρ N.ρ
    rw [h, map_mul, braidMap_comp_braidMap]
    rfl
  · refine (rightAdjointMate_val _).trans (LinearMap.ext fun φ => ?_)
    change _ = φ ∘ₗ M.ρ (HopfAlgebra.antipode k v)
    rw [hv.antipode_eq]
    rfl

end Hopf.FDRep
