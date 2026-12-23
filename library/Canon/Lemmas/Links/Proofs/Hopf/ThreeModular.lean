import Canon.Lemmas.SharedLemmasB.Proofs.RibbonElement
import Canon.Lemmas.Hopf.ThreeModular
import Canon.Other.Proofs.HopfAlgebra.ThreeModular

/-!
# 3-modular Hopf algebras

A finite-dimensional quasitriangular Hopf algebra with Drinfeld element `u` is made a ribbon Hopf
algebra by a ribbon element `v` or by a pivotal element `κ` with `κ² = u S(u)⁻¹`. The two
correspond by `κ v = u`. `Canon.IsThreeModular` is a condition on `v`, in terms of an integral of
the algebra, and `Hopf.IsThreeModular` is a condition on `κ`, in terms of the category of modules.
Across the correspondence the two conditions are equivalent.

## Main results

* `Published.Links.ThreeModular.isThreeModular_iff`: the two notions agree.
* `Published.Links.ThreeModular.isThreeModularEquiv`: for every R-matrix, the ribbon elements of one
  notion correspond to the pivotal elements of the other.
-/

open scoped TensorProduct
open HopfAlgebra Hopf

namespace Published.Links.ThreeModular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The image of the Drinfeld map `Canon.drinfeldMap` is the subspace `Hopf.monodromySubspace`. -/
theorem range_drinfeldMap (R : A ⊗[k] A) :
    LinearMap.range (Canon.drinfeldMap R) = monodromySubspace k R :=
  congrArg LinearMap.range
    (LinearMap.ext fun f => lid_rTensor_comm_mul_eq_rid_lTensor_monodromy f R)

variable [FiniteDimensional k A]

/-- The inverse of a unit in the monodromy subspace lies in the monodromy subspace. -/
theorem inverse_mem_monodromySubspace {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) {x : A}
    (hx : IsUnit x) (h : x ∈ monodromySubspace k R) : Ring.inverse x ∈ monodromySubspace k R := by
  let m : monodromySubspace k R →ₗ[k] monodromySubspace k R :=
    (LinearMap.mulLeft k x).restrict fun _ hy => hR.monodromySubspace_mul_mem h hy
  have hm : Function.Injective m := fun y z hyz =>
    Subtype.ext (hx.mul_left_cancel (congrArg Subtype.val hyz))
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hm ⟨1, hR.one_mem_monodromySubspace⟩
  have hxy : x * y = 1 := congrArg Subtype.val hy
  have : Ring.inverse x = y := by
    rw [← mul_one (Ring.inverse x), ← hxy, ← mul_assoc, Ring.inverse_mul_cancel x hx, one_mul]
  exact this ▸ y.2

/-- **The two notions of a 3-modular Hopf algebra agree.** Let `R` be a two-tensor with Drinfeld
element `u`, and let `κ v = u`. Then `R` and `v` satisfy `Canon.IsThreeModular`, where `v` is the
ribbon element, exactly when `R` and `κ` satisfy `Hopf.IsThreeModular`, where `κ` is the pivotal
element. -/
theorem isThreeModular_iff {R : A ⊗[k] A} {v κ : A} (h : κ * v = drinfeldElement k R) :
    Canon.IsThreeModular R v ↔ Hopf.IsThreeModular k R κ := by
  have key (hR : IsUniversalRMatrix k R) (hκ : IsPivotalElem k κ) :
      v = drinfeldElement k R * antipode k κ := by
    rw [hR.drinfeldElement_mul_antipode_pivotal hκ, ← h, ← mul_assoc, hκ.antipode_mul_cancel,
      one_mul]
  rw [Hopf.isThreeModular_iff]
  constructor
  · rintro ⟨hv, hvR, σ, hσ, hne⟩
    replace hv := SharedLemmasB.isRibbonElement_iff.1 hv
    have hR := hv.toIsUniversalRMatrix
    have hκv : κ = balancingElement k R v := by
      rw [balancingElement, ← h, mul_assoc, Ring.mul_inverse_cancel v hv.isUnit_ribbon, mul_one]
    have hκ : IsPivotalElem k κ := hκv ▸ hv.isPivotalElem_balancingElement
    refine ⟨hR, hκ, hκv ▸ hv.balancingElement_mul_self_mul_antipode, ?_, σ, hσ.1, hσ.2, hne⟩
    rw [twistElement, hR.mul'_comm_mul_tmul_one hκ, ← key hR hκ]
    exact inverse_mem_monodromySubspace hR hv.isUnit_ribbon (range_drinfeldMap R ▸ hvR)
  · rintro ⟨hR, hκ, hsq, hν, σ, hσ, hσ', hne⟩
    have hv := hR.isRibbonElement_of_isPivotalElem hκ hsq
    rw [twistElement, hR.mul'_comm_mul_tmul_one hκ] at hν
    rw [← key hR hκ] at hv hν
    refine ⟨SharedLemmasB.isRibbonElement_iff.2 hv, ?_, σ, ⟨hσ, hσ'⟩, hne⟩
    rw [range_drinfeldMap, ← Ring.inverse_inverse hv.isUnit_ribbon]
    exact inverse_mem_monodromySubspace hR hv.isUnit_ribbon.ringInverse hν

/-- For every two-tensor `R` with Drinfeld element `u`, the ribbon elements `v` that satisfy
`Canon.IsThreeModular` correspond to the pivotal elements `κ` that satisfy `Hopf.IsThreeModular`, by
`κ = u v⁻¹` and `v = κ⁻¹ u`. -/
noncomputable def isThreeModularEquiv (R : A ⊗[k] A) :
    {v : A // Canon.IsThreeModular R v} ≃ {κ : A // Hopf.IsThreeModular k R κ} where
  toFun v := ⟨balancingElement k R v.1,
    (isThreeModular_iff (balancingElement_mul v.2.isRibbonElement.isUnit)).1 v.2⟩
  invFun κ := ⟨antipode k κ.1 * drinfeldElement k R, (isThreeModular_iff (by
    rw [← mul_assoc, κ.2.toIsPivotalElem.mul_antipode_cancel, one_mul])).2 κ.2⟩
  left_inv v := by
    have hv := SharedLemmasB.isRibbonElement_iff.1 v.2.isRibbonElement
    refine Subtype.ext ?_
    change antipode k (balancingElement k R v.1) * drinfeldElement k R = v.1
    rw [← balancingElement_mul (R := R) hv.isUnit_ribbon, ← mul_assoc,
      hv.isPivotalElem_balancingElement.antipode_mul_cancel, one_mul]
  right_inv κ := by
    have hR := κ.2.toIsUniversalRMatrix
    refine Subtype.ext ?_
    change balancingElement k R (antipode k κ.1 * drinfeldElement k R) = κ.1
    rw [← hR.drinfeldElement_mul_antipode_pivotal κ.2.toIsPivotalElem,
      hR.balancingElement_drinfeldElement_mul_antipode κ.2.toIsPivotalElem]

end Published.Links.ThreeModular
