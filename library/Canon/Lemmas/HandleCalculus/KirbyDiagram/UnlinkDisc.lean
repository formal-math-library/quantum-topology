/-
Discs spanned by the circles of the standard unlink in the 3-sphere.
-/
import Canon.Lemmas.Kirby.FlatDisc
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TrivialLink

/-!
# Discs spanned by the circles of the standard unlink

* `HandleCalculus.exists_disc_unlink_toSphere`: in the 3-sphere each circle of the standard unlink
  bounds an embedded disc off the other circles.
-/

open scoped Manifold ContDiff
open Metric

namespace HandleCalculus

/-- In the 3-sphere each circle of the standard unlink bounds an embedded disc that the other
circles do not meet. -/
theorem exists_disc_unlink_toSphere (n : ℕ) (k : Fin n) :
    ∃ d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
      Set.InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z)) ∧
      (∀ t : ℝ, d (Complex.exp (t * Complex.I)) = (Knot.unlink n).toSphere k t) ∧
      ∀ j, j ≠ k → ∀ t, (Knot.unlink n).toSphere j t ∉ d '' closedBall 0 1 := by
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := Kirby.exists_disc_unlinkCurve n k
  refine ⟨Knot.stereoInv ∘ d, Knot.contMDiff_stereoInv.comp h1,
    Knot.stereoInv_injective.comp_injOn h2, fun w hw => ?_, fun t => ?_, ?_⟩
  · rw [mfderiv_comp w (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))]
    exact (Knot.mfderiv_stereoInv_injective _).comp (h3 w hw)
  · rw [Knot.Link.toSphere_apply]
    exact congrArg Knot.stereoInv ((h4 t).trans (Knot.unlink_apply_eq n k t).symm)
  · rintro j hj t ⟨w, hw, e⟩
    rw [Knot.Link.toSphere_apply, Knot.unlink_apply_eq] at e
    exact h5 j hj t ⟨w, hw, Knot.stereoInv_injective e⟩

end HandleCalculus
