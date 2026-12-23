/-
The second derivative of a real function along a line.
-/
import Canon.Lemmas.Analysis.SecondDerivative
import Mathlib.Analysis.Convex.Deriv

/-!
# Second derivatives along lines

## Main results

* `SecondDerivative.iterate_deriv_line`: the second derivative of a function along a line.
* `SecondDerivative.apply_self_of_line`: its value for a function that is a polynomial on the line.
* `SecondDerivative.lt_chord`: strict convexity along a segment.
-/

open Set

namespace SecondDerivative

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → ℝ} {p w : G}

/-- The second derivative of `s ↦ f (p + s w)` is the second derivative of `f` at the pair
`(w, w)`. -/
theorem iterate_deriv_line {t : ℝ} (hf : ContDiffAt ℝ 2 f (p + t • w)) :
    deriv^[2] (fun s : ℝ => f (p + s • w)) t = fderiv ℝ (fderiv ℝ f) (p + t • w) w w := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add p
  have hc : ContinuousAt (fun s : ℝ => p + s • w) t := (hl t).continuousAt
  have h1 : deriv (fun s : ℝ => f (p + s • w)) =ᶠ[nhds t] fun s => fderiv ℝ f (p + s • w) w := by
    filter_upwards [hc.eventually (hf.eventually (by simp))] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hl s)).deriv
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) (p + t • w) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ f (p + s • w))
      (fderiv ℝ (fderiv ℝ f) (p + t • w) w) t := h2.hasFDerivAt.comp_hasDerivAt t (hl t)
  have h4 : HasDerivAt (fun s : ℝ => fderiv ℝ f (p + s • w) w)
      (fderiv ℝ (fderiv ℝ f) (p + t • w) w w) t :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t h3
  exact h1.deriv_eq.trans h4.deriv

/-- A function whose second derivative is positive at the pair `(w, w)`, at all points of the
segment from `p` to `p + w`, lies below its chord. -/
theorem lt_chord (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (p + t • w))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ (fderiv ℝ f) (p + t • w) w w) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) : f (p + b • w) < a * f p + b * f (p + w) := by
  have hc : ContinuousOn (fun s : ℝ => f (p + s • w)) (Icc 0 1) := fun t ht => by
    have h1 : ContinuousAt (fun s : ℝ => p + s • w) t := by fun_prop
    exact (ContinuousAt.comp (f := fun s : ℝ => p + s • w) (hf t ht).continuousAt
      h1).continuousWithinAt
  have hs := strictConvexOn_of_deriv2_pos' (convex_Icc (0 : ℝ) 1) hc fun t ht => by
    rw [iterate_deriv_line (hf t ht)]
    exact h t ht
  simpa using hs.2 (x := 0) (by simp) (y := 1) (by simp) zero_ne_one ha hb hab

/-- The second derivative at `(w, w)` of a function that is a polynomial of degree at most four,
without cubic term, on the line through `p` in the direction of `w`. -/
theorem apply_self_of_line (hf : ContDiffAt ℝ 2 f p) {a b c d : ℝ}
    (h : ∀ s : ℝ, f (p + s • w) = a + b * s + c * s ^ 2 + d * s ^ 4) :
    fderiv ℝ (fderiv ℝ f) p w w = 2 * c := by
  have h1 := iterate_deriv_line (f := f) (p := p) (w := w) (t := 0) (by simpa using hf)
  rw [zero_smul, add_zero] at h1
  have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2 + d * s ^ 4)
      (b + 2 * c * s + 4 * d * s ^ 3) s := fun s => by
    have := ((((hasDerivAt_id s).const_mul b).const_add a).add
      (((hasDerivAt_id s).pow 2).const_mul c)).add (((hasDerivAt_id s).pow 4).const_mul d)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have h3 : HasDerivAt (fun s : ℝ => b + 2 * c * s + 4 * d * s ^ 3) (2 * c) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).const_add b).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (4 * d))
    refine this.congr_deriv ?_
    simp
  rw [← h1, funext h, Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    funext fun s => (h2 s).deriv, h3.deriv]

end SecondDerivative
