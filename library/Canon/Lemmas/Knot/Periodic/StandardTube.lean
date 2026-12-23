/-
Zero-framed tubes of unknotted circles of the 3-sphere are standard.
-/
import Canon.Lemmas.DehnSurgery.ConjugateCorePair
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Knot.TubeSqueeze

/-!
# The standard tube of an unknotted circle

A diffeomorphism of the 3-sphere carries a zero-framed tube of an unknotted circle to the standard
tube of the great circle: one carries the circle to the great circle, a reflection makes the tube
preserve orientation, and two zero-framed tubes of one knot that preserve orientation correspond
under a diffeomorphism.

## Main results

* `Knot.Tube.IsZeroFramed.exists_diffeomorph_standard`
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Knot

/-- A reflection of the sphere conjugates the discs of the standard tube of the great circle. -/
theorem SphereTube.exists_diffeomorph_conj :
    ∃ F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, ∀ t w, F (tube 0 0 (t, (starRingEnd ℂ) w)) = tube 0 0 (t, w) := by
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  let A := (Submodule.span ℝ {e})ᗮ.reflection
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ∀ B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv B) := fun B =>
    (Manifold.contMDiff_sphereEquiv (n := 3) B).of_le le_top
  refine ⟨⟨Manifold.sphereEquiv A, hc _, hc A.symm⟩, fun t w => Subtype.ext (PiLp.ext fun i => ?_)⟩
  show A (tubeFun 0 (t, (starRingEnd ℂ) w)) i = tubeFun 0 (t, w) i
  rw [show A (tubeFun 0 (t, (starRingEnd ℂ) w)) =
      -((Submodule.span ℝ {e}).reflection (tubeFun 0 (t, (starRingEnd ℂ) w))) from
    Submodule.reflection_orthogonal_apply _ _, Submodule.reflection_singleton_apply]
  fin_cases i <;> simp [e, tubeFun, rho, twist, EuclideanSpace.inner_single_left, two_mul]

variable {K : Link (𝓡 3) S3 1}

/-- A zero-framed tube of an unknotted circle of the sphere is the standard tube of the great
circle, up to a diffeomorphism of the sphere. -/
theorem Tube.IsZeroFramed.exists_diffeomorph_standard {T : Tube K} (hT : T.IsZeroFramed)
    (hK : K.IsotopicB unknot.toSphere) :
    ∃ F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, ∀ t w, ‖w‖ ≤ 1 → F (T 0 (t, w)) = SphereTube.tube 0 0 (t, w) := by
  rw [← SphereTube.greatCircle_eq_unknot_toSphere] at hK
  obtain ⟨ψ, -, -, hψ⟩ := hK.exists_diffeomorph_family_sphere
  let T₁ : Tube SphereTube.greatCircle :=
    (T.mapDiffeo (ψ 1)).copy _ fun i t => (hψ i t).symm
  have hT₁ : T₁.IsZeroFramed :=
    (Tube.isZeroFramed_copy_iff _ _ _).2 ((T.isZeroFramed_mapDiffeo_iff (ψ 1)).2 hT)
  obtain ⟨c, hc⟩ := T₁.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨Ξ, -, hΞ⟩ := exists_diffeomorph_of_sphereLinkingNumber_eq (T₁.conjOn c)
    (SphereTube.tube 0) hc (SphereTube.preservesOrientation_tube 0) fun i => by
      rw [T₁.corePair_conjOn, (T₁.isZeroFramed_iff_corePair).1 hT₁ i,
        ((SphereTube.tube 0).isZeroFramed_iff_corePair).1
          ((SphereTube.tube_isZeroFramed_iff 0).2 rfl) i]
  have hc' : ∀ t w, T₁.conjOn c 0 (Tube.discConjIf (c 0) (t, w)) = ψ 1 (T 0 (t, w)) := fun t w =>
    congrArg (T₁ 0) (Tube.discConjIf_discConjIf (c 0) (t, w))
  cases hc0 : c 0
  · refine ⟨(ψ 1).trans Ξ, fun t w hw => ?_⟩
    rw [Diffeomorph.coe_trans, Function.comp_apply, ← hc', hc0]
    exact hΞ 0 t w hw
  · obtain ⟨G, hG⟩ := SphereTube.exists_diffeomorph_conj
    refine ⟨((ψ 1).trans Ξ).trans G, fun t w hw => ?_⟩
    rw [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_trans, Function.comp_apply,
      ← hc', hc0, ← hG]
    exact congrArg G (hΞ 0 t (starRingEnd ℂ w) (by rwa [RCLike.norm_conj]))

end Knot
