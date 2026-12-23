/-
Reflections and half-turns of the round sphere.
-/
import Canon.DefectTQFT.FRS.SurfaceCut

/-!
# The maps of the round sphere by which surfaces are cut

The reflection `z ↦ -z` and the half-turn `(x, y, z) ↦ (-x, y, -z)` of the round sphere are smooth
involutions that change the sign of the height; the half-turn preserves orientation.

## Main results

* `FurtherTheory.FRSGluing.mirror_mirror`, `FurtherTheory.FRSGluing.halfTurn_halfTurn`.
* `FurtherTheory.FRSGluing.contMDiff_mirror`, `FurtherTheory.FRSGluing.isOrientedAt_halfTurn`.
-/

open BordismB Manifold Set
open DefectTQFT.FRS (flipZ pole side)
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint sqLength_spacePoint ofSpace_spacePoint contMDiff_spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSGluing

/-- The radial projection is inverse to the coordinates on the unit sphere. -/
theorem spacePoint_ofSpace_of_sqLength {p : ℝ × ℝ × ℝ} (hp : sqLength p = 1) :
    spacePoint (ofSpace p) = p :=
  toE3_injective ((DefectTQFT.RoundSheets.toE3_spacePoint _).trans (val_ofSpace_of_sqLength hp))

/-- The coordinates are injective. -/
theorem spacePoint_injective : Function.Injective spacePoint := fun u v h => by
  rw [← ofSpace_spacePoint u, h, ofSpace_spacePoint]

theorem spacePoint_mirror (u : S2) : spacePoint (mirror u) = flipZ (spacePoint u) :=
  spacePoint_ofSpace_of_sqLength (by
    have h := sqLength_spacePoint u
    simpa [sqLength, flipZ] using h)

theorem spacePoint_halfTurn (u : S2) : spacePoint (halfTurn u) =
    (-(spacePoint u).1, (spacePoint u).2.1, -(spacePoint u).2.2) :=
  spacePoint_ofSpace_of_sqLength (by
    have h := sqLength_spacePoint u
    simpa [sqLength] using h)

@[simp]
theorem height_mirror (u : S2) : height (mirror u) = -height u :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (spacePoint_mirror u)

@[simp]
theorem height_halfTurn (u : S2) : height (halfTurn u) = -height u :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (spacePoint_halfTurn u)

/-- The reflection is an involution. -/
@[simp]
theorem mirror_mirror (u : S2) : mirror (mirror u) = u :=
  spacePoint_injective (by simp [spacePoint_mirror, flipZ])

/-- The half-turn is an involution. -/
@[simp]
theorem halfTurn_halfTurn (u : S2) : halfTurn (halfTurn u) = u :=
  spacePoint_injective (by simp [spacePoint_halfTurn])

theorem mirror_injective : Function.Injective mirror :=
  Function.Involutive.injective mirror_mirror

theorem halfTurn_injective : Function.Injective halfTurn :=
  Function.Involutive.injective halfTurn_halfTurn

/-- The reflection keeps the equator pointwise. -/
theorem mirror_of_height_eq_zero {u : S2} (h : height u = 0) : mirror u = u :=
  spacePoint_injective (by
    rw [spacePoint_mirror]
    have h' : (spacePoint u).2.2 = 0 := h
    exact Prod.ext rfl (Prod.ext rfl (by simp [flipZ, h'])))

theorem contMDiff_height : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ height :=
  (contDiff_snd.snd.contMDiff).comp contMDiff_spacePoint

theorem continuous_height : Continuous height :=
  contMDiff_height.continuous

/-- The reflection is smooth. -/
theorem contMDiff_mirror : ContMDiff (𝓡 2) (𝓡 2) ∞ mirror := fun u => by
  have h : ContDiff ℝ ∞ flipZ := by unfold flipZ; fun_prop
  refine (contMDiffAt_ofSpace ?_).comp u (h.contMDiff.comp contMDiff_spacePoint u)
  have := sqLength_spacePoint u
  simp only [sqLength, flipZ] at this ⊢
  nlinarith

/-- The half-turn is smooth. -/
theorem contMDiff_halfTurn : ContMDiff (𝓡 2) (𝓡 2) ∞ halfTurn := fun u => by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((-p.1, p.2.1, -p.2.2) : ℝ × ℝ × ℝ) := by fun_prop
  refine (contMDiffAt_ofSpace ?_).comp u (h.contMDiff.comp contMDiff_spacePoint u)
  have := sqLength_spacePoint u
  simp only [sqLength] at this ⊢
  nlinarith

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The half-turn preserves the orientation of the sphere. -/
theorem preserves_halfTurn : (ClosedOrientedManifold.sphere 2).orientation.Preserves
    (ClosedOrientedManifold.sphere 2).orientation halfTurn := by
  let A := DefectTQFT.RoundSheets.spaceFlip.trans (LinearIsometryEquiv.neg ℝ)
  have hdet : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
    have h : (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (-1 : ℝ) • (DefectTQFT.RoundSheets.spaceFlip.toLinearEquiv :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      ext x i
      simp [A]
    rw [h, LinearMap.det_smul, DefectTQFT.RoundSheets.det_spaceFlip, finrank_euclideanSpace_fin]
    norm_num
  have h : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2)
      (Manifold.sphereEquiv A) := by
    rw [Manifold.preserves_sphereEquiv_iff, hdet]
    exact one_pos
  have he : (Manifold.sphereEquiv A : S2 → S2) = halfTurn := funext fun (u : S2) => by
    refine Subtype.ext (Eq.trans ?_ (DefectTQFT.RoundSheets.toE3_spacePoint (halfTurn u)))
    have hu : toE3 (spacePoint u) = u.1 := DefectTQFT.RoundSheets.toE3_spacePoint u
    change -(DefectTQFT.RoundSheets.spaceFlip u.1) = _
    rw [← hu, DefectTQFT.RoundSheets.spaceFlip_toE3, ← map_neg]
    refine congrArg toE3 (Eq.trans ?_ (spacePoint_halfTurn u).symm)
    exact Prod.ext rfl (Prod.ext (neg_neg _) rfl)
  rw [← he]
  exact h

theorem isOrientedAt_halfTurn (u : S2) : IsOrientedAt (M := ClosedOrientedManifold.sphere 2)
    (N := ClosedOrientedManifold.sphere 2) halfTurn u :=
  ⟨contMDiff_halfTurn u, Orientation.preserves_iff_forall_preservesAt.1 preserves_halfTurn u⟩

end FurtherTheory.FRSGluing

end
