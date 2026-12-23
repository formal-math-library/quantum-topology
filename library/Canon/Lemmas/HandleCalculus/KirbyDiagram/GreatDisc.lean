/-
Discs spanned by great circles of the 3-sphere.
-/
import Canon.Lemmas.Kirby.FlatDisc
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Discs spanned by great circles of the 3-sphere

* `HandleCalculus.exists_disc_greatCircle`: a great circle of the 3-sphere bounds an embedded
  disc.
* `HandleCalculus.exists_disc_rotate_greatCircle`: so does its image under a linear isometry.
-/

open scoped Manifold ContDiff
open Metric

namespace HandleCalculus

/-- The great circle `{w = 0}` bounds an embedded smooth disc of the 3-sphere. -/
theorem exists_disc_greatCircle :
    ∃ d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
      Set.InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z)) ∧
      ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = Knot.SphereTube.greatCircle 0 t := by
  have hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Kirby.flatDisc 0) := Kirby.contMDiff_flatDisc _
  refine ⟨Knot.stereoInv ∘ Kirby.flatDisc 0, Knot.contMDiff_stereoInv.comp hd,
    Knot.stereoInv_injective.comp_injOn (Kirby.flatDisc_injective _).injOn, fun w _ => ?_,
    fun t => ?_⟩
  · rw [mfderiv_comp w (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))]
    exact (Knot.mfderiv_stereoInv_injective _).comp (Kirby.mfderiv_flatDisc_injective _ w)
  · rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    show Knot.stereoInv (Kirby.flatDisc 0 (Complex.exp (t * Complex.I))) = _
    rw [Kirby.flatDisc_exp, Knot.Link.toSphere_apply]
    exact congrArg Knot.stereoInv (congrFun Knot.unknotCurve_eq_xyCircle t).symm

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The image of the great circle under a linear isometry bounds an embedded smooth disc of the
3-sphere. -/
theorem exists_disc_rotate_greatCircle
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ∃ d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
      Set.InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z)) ∧
      ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = Knot.SphereTube.greatCircle.rotate A 0 t := by
  obtain ⟨d, h1, h2, h3, h4⟩ := exists_disc_greatCircle
  have hA : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv A) :=
    (Manifold.contMDiff_sphereEquiv A).of_le le_top
  refine ⟨Manifold.sphereEquiv A ∘ d, hA.comp h1, (Equiv.injective _).comp_injOn h2,
    fun w hw => ?_, fun t => congrArg (Manifold.sphereEquiv A) (h4 t)⟩
  rw [mfderiv_comp w (hA.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))]
  exact (Knot.Link.injective_mfderiv_sphereEquiv A _).comp (h3 w hw)

end HandleCalculus
