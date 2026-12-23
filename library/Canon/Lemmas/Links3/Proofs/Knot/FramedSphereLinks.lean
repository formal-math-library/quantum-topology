/-
The framed link of the 3-sphere given by a framed link of `ℝ³`, in two forms.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Published3.Knot.FramedSphere

/-!
# Framed links of `ℝ³` in the 3-sphere

`Canon.SpatialFramedLink.toSphereLink` carries a framed link of `ℝ³` to the 3-sphere and keeps its
parametrisation.  The official `Published3.FramedLink.toSphere` keeps the directions and the framing
vectors of the same link, without parametrisation.

## Main results

* `Published3.Links.toSphere_ofPeriodOneFramed`: the two links have the same framing vectors and the
  same directions.
-/

open scoped Manifold
open Real

namespace Published3.Links

/-- The framed points of the parametrised form. -/
theorem toSphereLink_band (F : Canon.SpatialFramedLink) (i : Fin F.numComponents) (t : ℝ) :
    F.toSphereLink.band i t =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨F.curve i t, F.framing i t⟩ := by
  rw [← Knot.toSphereThree_eq_stereoInv]
  rfl

/-- The multiples of the velocity of the parametrised form. -/
theorem smul_curveVelocity_toSphereLink (F : Canon.SpatialFramedLink) (i : Fin F.numComponents)
    (t a : ℝ) :
    (⟨F.toSphereLink.curve i t, a • Canon.curveVelocity (𝓡 3) (F.toSphereLink.curve i) t⟩ :
        TangentBundle (𝓡 3) Canon.SphereThree) =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨F.curve i t, a • deriv (F.curve i) t⟩ := by
  have hc : F.toSphereLink.curve i = Knot.stereoInv ∘ F.curve i := by
    rw [← Knot.toSphereThree_eq_stereoInv]
    rfl
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv (F.curve i t) :=
    (Knot.contMDiff_stereoInv.mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (F.curve i) t :=
    ((F.smooth i).contMDiff.mdifferentiable (by simp)) _
  have h3 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F.curve i) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      deriv (F.curve i) t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (f := F.curve i)
  rw [hc, Canon.curveVelocity, mfderiv_comp t h1 h2, ← h3]
  exact congrArg (Bundle.TotalSpace.mk _)
    ((mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (F.curve i t)).map_smul a _).symm

/-- **Framed links in the 3-sphere.**  The official link of the 3-sphere given by a framed link of
`ℝ³` consists of the framing vectors of its parametrised form and of the positive multiples of the
velocities of this form. -/
theorem toSphere_ofPeriodOneFramed (F : Canon.SpatialFramedLink) :
    (FramedLink.toSphere (Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _))).framing =
        F.toSphereLink.support ∧
      (FramedLink.toSphere (Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _))).tangents =
        {w | ∃ i t, ∃ a : ℝ, 0 < a ∧ w = ⟨F.toSphereLink.curve i t,
          a • Canon.curveVelocity (𝓡 3) (F.toSphereLink.curve i) t⟩} := by
  have hp : 0 < 2 * π := by positivity
  have hd : ∀ (i : Fin F.numComponents) (t : ℝ),
      deriv ((Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _)).toFun i) t =
        (2 * π)⁻¹ • deriv (F.curve i) ((2 * π)⁻¹ * t) := fun i t =>
    Knot.Link.deriv_curve_comp_const_mul (F.curve i) (2 * π)⁻¹ t
  constructor
  · ext w
    simp only [Canon.FramedLink.support, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, (2 * π)⁻¹ * t, toSphereLink_band F i _⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, 2 * π * t, (toSphereLink_band F i t).trans (FramedLink.tangentMap_stereoInv_congr
        (congrArg (F.curve i) (inv_mul_cancel_left₀ hp.ne' t).symm)
        (congrArg (F.framing i) (inv_mul_cancel_left₀ hp.ne' t).symm))⟩
  · ext w
    constructor
    · rintro ⟨i, t, a, ha, rfl⟩
      refine ⟨i, (2 * π)⁻¹ * t, a * (2 * π)⁻¹, by positivity, ?_⟩
      exact (FramedLink.tangentMap_stereoInv_congr rfl (by rw [hd, smul_smul])).trans
        (smul_curveVelocity_toSphereLink F i _ _).symm
    · rintro ⟨(i : Fin F.numComponents), t, a, ha, rfl⟩
      refine ⟨i, 2 * π * t, a * (2 * π), by positivity,
        (smul_curveVelocity_toSphereLink F i t a).trans (FramedLink.tangentMap_stereoInv_congr
          (congrArg (F.curve i) (inv_mul_cancel_left₀ hp.ne' t).symm) ?_)⟩
      rw [hd, inv_mul_cancel_left₀ hp.ne', smul_smul, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

end Published3.Links
