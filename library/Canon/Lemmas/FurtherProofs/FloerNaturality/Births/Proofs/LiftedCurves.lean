/-
Circles of a capped surface come from circles before surgery.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedGroup

/-!
# Circles before surgery

A circle of a capped surface off the two new points comes from a circle before surgery, and circles
that are transverse on the capped surface were so before.

## Main results

* `FurtherProofs.FloerNaturality.exists_curve_invFun`: the circle before surgery;
* `FurtherProofs.FloerNaturality.isTransverse_of_toFun`: transversality.
-/

noncomputable section

open Set Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}

/-- A circle of the capped surface off the new points comes from one off the circle of the cut. -/
theorem exists_curve_invFun (c : γ.CutAndCap) (δ : SimpleClosedCurve (𝓡 2) c.surface.carrier)
    (hδ : Disjoint c.centres δ.range) :
    ∃ ε : SimpleClosedCurve (𝓡 2) S.carrier, Disjoint ε.range γ.range ∧
      ∀ t, δ t = c.toFun (ε t) := by
  have hoff : ∀ t, δ t ∉ c.centres := fun t h => Set.disjoint_left.1 hδ h ⟨t, rfl⟩
  refine ⟨⟨c.invFun ∘ δ.toFun,
    fun t => (CutAndCap.contMDiffAt_invFun (hoff t)).comp t δ.contMDiff_toFun.contMDiffAt,
    fun t => congrArg c.invFun (δ.periodic t),
    fun s t h => δ.injective_mod s t (c.rightInvOn.injOn (hoff s) (hoff t) h),
    fun t h => ?_⟩, ?_, fun t => (c.rightInvOn (hoff t)).symm⟩
  · have h1 := c.isLocalDiffeomorphAt_invFun (hoff t)
    rw [mfderiv_comp t (h1.mdifferentiableAt (by simp))
      (δ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
    exact δ.immersion t ((h1.mfderivToContinuousLinearEquiv (by simp)).injective
      (h.trans (map_zero _).symm))
  · rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact c.mapsTo_invFun (hoff t)

/-- Circles that are transverse on the capped surface were so before. -/
theorem isTransverse_of_toFun {δ ε : SimpleClosedCurve (𝓡 2) S.carrier} {c : γ.CutAndCap}
    {δ' ε' : SimpleClosedCurve (𝓡 2) c.surface.carrier} (ht : δ'.IsTransverse ε')
    (hδ : δ.range ⊆ γ.rangeᶜ) (hε : ε.range ⊆ γ.rangeᶜ) (h : ∀ t, δ' t = c.toFun (δ t))
    (h' : ∀ t, ε' t = c.toFun (ε t)) : δ.IsTransverse ε := by
  intro s t hst
  have h1 := ht s t (by rw [h, h', hst])
  rw [CutAndCap.velocity_toFun hδ h, CutAndCap.velocity_toFun hε h', ← hst] at h1
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) c.toFun (δ s) with hD
  have hb : Bijective D := CutAndCap.bijective_differential_toFun (c := c) (hδ ⟨s, rfl⟩)
  change Submodule.span ℝ {D (δ.velocity s), D (ε.velocity t)} = ⊤ at h1
  refine Submodule.map_injective_of_injective (f := D.toLinearMap) hb.1 ?_
  rw [Submodule.map_span, image_pair, Submodule.map_top, LinearMap.range_eq_top.2 hb.2]
  exact h1

end FurtherProofs.FloerNaturality

end
