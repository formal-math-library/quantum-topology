/-
Round circles with radial framings.
-/
import Canon.Lemmas.Diagram.BlackboardWitness

/-!
# Round circles with radial framings

The circles about the origin in the plane `z = 0` of `ℝ³`, framed by radial vectors, are the
simplest framed knots.  Pushed off along such a framing, a circle goes to another one.

## Main definition

* `Published2.Links.radialCircle c f`: the curve `t ↦ c (cos t, sin t, 0)` with the framing vectors
  `f (cos t, sin t, 0)`.
-/

open scoped Manifold ContDiff

namespace Published2.Links

/-- The framed knot `t ↦ c (cos t, sin t, 0)` with the framing vectors `f (cos t, sin t, 0)`, where
`c` and `f` are different from `0`. -/
noncomputable def radialCircle (c f : ℝ) (hc : c ≠ 0) (hf : f ≠ 0) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  have hd (t : ℝ) : deriv (fun t ↦ c • Knot.unknot 0 t) t = c • deriv (Knot.unknot 0) t :=
    ((Knot.unknot.contDiff 0).differentiable (by simp) t).hasDerivAt.const_smul c |>.deriv
  Knot.FramedLink.ofContDiff (fun _ t ↦ c • Knot.unknot 0 t) (fun _ t ↦ f • Knot.unknot 0 t)
    (fun _ ↦ (Knot.unknot.contDiff 0).const_smul c)
    (fun _ t ↦ congrArg (c • ·) (Knot.unknot.periodic 0 t))
    (fun _ t ↦ by
      rw [hd]
      exact smul_ne_zero hc (Knot.unknot.deriv_ne_zero 0 t))
    (fun _ _ _ _ h ↦ ⟨Subsingleton.elim _ _,
      (Knot.unknot.injective (i := 0) (j := 0) (smul_right_injective _ hc h)).2⟩)
    (fun _ ↦ (Knot.unknot.contDiff 0).const_smul f)
    (fun _ t ↦ congrArg (f • ·) (Knot.unknot.periodic 0 t))
    (fun _ t a h ↦ by
      rw [hd, smul_smul] at h
      refine Diagram.outwardUnknot.not_tangent 0 t (f⁻¹ * (a * c)) ?_
      rw [mul_smul]
      exact (eq_inv_smul_iff₀ hf).2 h)

/-- The points of the circle. -/
theorem radialCircle_apply {c f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) (i : Fin 1) (t : ℝ) :
    (radialCircle c f hc hf).toFun i t = c • Knot.unknot 0 t := rfl

/-- The vectors of the framing. -/
theorem radialCircle_framing {c f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) (i : Fin 1) (t : ℝ) :
    (radialCircle c f hc hf).framing i t = f • Knot.unknot 0 t := rfl

/-- The points of the unit circle have norm `1`. -/
theorem norm_unknot (t : ℝ) : ‖Knot.unknot 0 t‖ = 1 := by
  change ‖Knot.unknotCurve t‖ = 1
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Knot.unknotCurve, Fin.sum_univ_three]

end Published2.Links
