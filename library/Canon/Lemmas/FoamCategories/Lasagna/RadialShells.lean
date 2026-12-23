/-
Products of links of space in the shell of the 4-ball.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.Standard
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.UnitBall.RadialProduct

/-!
# Products of links of space in the shell

The differential of `Lasagna.radialPoint`, the positive bases of a product at its outer
end, and the round circle in the sphere.

## Main results

* `FoamCat.RadialShells.upwards_velocity_mem_coneFrames`: (upwards, velocity) is positive.
* `FoamCat.RadialShells.exists_link_unknot`: the round circle as a link of the sphere.
-/

open scoped Manifold ContDiff
open Metric Knot Lasagna

noncomputable section

namespace FoamCat.RadialShells

/-- The differential of the map into the shell. -/
theorem fderiv_radialPoint (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    fderiv ℝ radialPoint (x, t) (u, s) =
      (s / 2) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) + ((1 + t) / 2) •
        fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u :=
  RadialProduct.fderiv_radial x t u s

/-- The vector of `ℝ⁴` of a multiple of the velocity of a link seen in the sphere. -/
theorem sphereVec_toSphere {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t a : ℝ) :
    sphereVec ⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩ =
      a • fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) (L i t)
        (deriv (L i) t) :=
  RadialProduct.sphereVec_toSphere L i t a

/-- The height parameter is half of the radial component and the rest is tangent to the sphere. -/
theorem eq_of_fderiv_radialPoint {x w u : EuclideanSpace ℝ (Fin 3)} {t s α β : ℝ}
    (h : fderiv ℝ radialPoint (x, t) (u, s) = α • (stereoInv x : EuclideanSpace ℝ (Fin 4)) +
      β • fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x w) :
    s = 2 * α ∧ ((1 + t) / 2) • u = β • w := by
  set D := fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x
  have ho : ∀ z, inner ℝ (stereoInv x : EuclideanSpace ℝ (Fin 4)) (D z) = (0 : ℝ) := fun z => by
    have hd := (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
    have e : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ)) _ x :=
      (hd.inner ℝ hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)
    have e' := DFunLike.congr_fun (e.unique (hasFDerivAt_const (1 : ℝ) x)) z
    simp [fderivInnerCLM_apply, real_inner_comm] at e'
    simpa [real_inner_comm] using e'
  rw [fderiv_radialPoint] at h
  have h' := congrArg (inner ℝ (stereoInv x : EuclideanSpace ℝ (Fin 4))) h
  simp [inner_add_right, inner_smul_right, ho, D] at h'
  refine ⟨by linarith, fderiv_coe_stereoInv_injective x ?_⟩
  rw [map_smul, map_smul]
  rw [h', add_right_inj] at h
  exact h

/-- The round circle seen in the sphere, with the field of its untwisted tube, is a link. -/
theorem exists_link_unknot :
    ∃ K : SphereLink, K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨Knot.unknot.toSphere i t,
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot.toSphere i) t (1 : ℝ)⟩} ∧
      K.framing = Set.range ((SphereTube.tube 0).parallelField 0 1 0) := by
  let T := SphereTube.tube 0
  have hg : Knot.unknot.toSphere 0 = SphereTube.greatCircle 0 := funext fun t => Subtype.ext <| by
    rw [SphereTube.coe_greatCircle]
    show (stereoInv (unknotCurve t) : EuclideanSpace ℝ (Fin 4)) = _
    have hn : ‖unknotCurve t‖ = 1 := by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_sq_eq_sum_three]
      simp [unknotCurve]
    rw [stereoInv_of_norm_eq_one hn]
    simp [unknotCurve]
  let K : SphereLink := ⟨{v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨SphereTube.greatCircle i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (SphereTube.greatCircle i) t (1 : ℝ)⟩},
    Set.range (T.parallelField 0 1 0), 1, SphereTube.greatCircle, T.coreField 1,
    T.contMDiff_coreField 1, T.periodic_coreField 1, T.proj_coreField 1,
    T.coreField_ne one_ne_zero, rfl, by
      ext v
      exact ⟨fun ⟨t, h⟩ => ⟨0, t, h.symm⟩, fun ⟨i, t, h⟩ =>
        ⟨t, by rw [h, Subsingleton.elim i 0]; rfl⟩⟩⟩
  refine ⟨K, ?_, rfl⟩
  have hg' : ∀ i : Fin 1, Knot.unknot.toSphere i = SphereTube.greatCircle i := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hg
  refine Eq.symm (Set.ext fun v => ?_)
  constructor
  · rintro ⟨i, t, a, ha, rfl⟩
    exact ⟨i, t, a, ha, by rw [hg' i]⟩
  · rintro ⟨i, t, a, ha, rfl⟩
    exact ⟨i, t, a, ha, by rw [hg' i]⟩

/-- At the outer end of the product of a link with `[r, 1]` the pair (upwards, velocity) is
positive, the reverse of the orientation of the product cobordism. -/
theorem upwards_velocity_mem_coneFrames {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {K : SphereLink}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v =
      ⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩})
    {r : ℝ} (hr : r ≤ 1) (i : Fin n) (t : ℝ) :
    ((⟨radialPoint (L i t, 1), fderiv ℝ radialPoint (L i t, 1) (0, 2)⟩,
      ⟨radialPoint (L i t, 1), fderiv ℝ radialPoint (L i t, 1) (deriv (L i) t, 0)⟩) :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ K.coneFrames r ∧
      Knot.wedge ((LinkCobordism.cylinder L).coframe (L i t, 1)) ((0 : EuclideanSpace ℝ (Fin 3)),
        (2 : ℝ)) (deriv (L i) t, 0) < 0 :=
  RadialProduct.upwards_velocity_mem_coneFrames L hK hr i t

end FoamCat.RadialShells

end
