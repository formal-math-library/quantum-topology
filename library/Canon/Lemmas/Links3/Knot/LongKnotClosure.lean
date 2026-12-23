/-
The closed curve in the 3-sphere that a long knot and the point at infinity form.
-/
import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The curve of a long knot in the 3-sphere

A long knot `J` in `ℝ³` is closed up by the point at infinity of the 3-sphere.  The closed curve is
run through by the angle `θ`, whose point is `J (tan (θ / 2))`, and the point at infinity for `θ =
π`. Near that angle `J` is the straight line, so the curve runs along the great circle `(sin θ, 0,
0, -cos θ)`.
-/

open scoped ContDiff
open Metric Filter Topology

noncomputable section

namespace Published3.LongKnot

open Knot

/-- The first coordinate axis is a smooth curve. -/
theorem contDiff_line : ContDiff ℝ ∞ Knot.LongKnot.line := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [contDiff_id, contDiff_const, contDiff_const]

/-- The straight line as a long knot. -/
def straight : Knot.LongKnot where
  toFun := Knot.LongKnot.line
  contDiff' := contDiff_line
  deriv_ne_zero' t h := by
    have hd := (contDiff_line.differentiable (by simp) t).hasDerivAt
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    rw [h, map_zero] at h2
    exact one_ne_zero ((hasDerivAt_id t).unique h2)
  injective' s t h := by simpa [Knot.LongKnot.line] using congrArg (fun v => v 0) h
  eq_line' := ⟨0, fun _ _ => rfl⟩

/-- The closed curve that the long knot `J` and the pole `(0, 0, 0, 1)` of the 3-sphere form: the
angle `θ` goes to the point `J (tan (θ / 2))` of `ℝ³`, seen in the sphere, and to the pole when `cos
(θ / 2) = 0`. -/
def closedCurve (J : Knot.LongKnot) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if Real.cos (θ / 2) = 0 then !₂[0, 0, 0, 1] else stereoInv (J (Real.tan (θ / 2)))

/-- The point of the sphere over the parameter `tan (θ / 2)` of the straight line is
`(sin θ, 0, 0, -cos θ)`. -/
theorem stereoInv_line_tan {θ : ℝ} (h : Real.cos (θ / 2) ≠ 0) :
    (stereoInv (Knot.LongKnot.line (Real.tan (θ / 2))) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.sin θ, 0, 0, -Real.cos θ] := by
  have hn : ‖Knot.LongKnot.line (Real.tan (θ / 2))‖ ^ 2 = Real.tan (θ / 2) ^ 2 := by
    simp [norm_sq_eq_sum_three, Knot.LongKnot.line]
  have hc : (Real.tan (θ / 2) ^ 2 + 1)⁻¹ = Real.cos (θ / 2) ^ 2 := by
    rw [add_comm, Real.inv_one_add_tan_sq h]
  have hs : Real.tan (θ / 2) * Real.cos (θ / 2) = Real.sin (θ / 2) := Real.tan_mul_cos h
  have e : θ = 2 * (θ / 2) := by ring
  rw [stereoInv_apply, hn]
  simp only [div_eq_mul_inv _ (Real.tan (θ / 2) ^ 2 + 1), hc]
  have e1 : Real.sin θ = 2 * Real.tan (θ / 2) * Real.cos (θ / 2) ^ 2 := by
    conv_lhs => rw [e, Real.sin_two_mul, ← hs]
    ring
  have e2 : -Real.cos θ = (Real.tan (θ / 2) ^ 2 - 1) * Real.cos (θ / 2) ^ 2 := by
    conv_lhs => rw [e, Real.cos_two_mul']
    rw [← hs]
    ring
  rw [e1, e2]
  simp [Knot.LongKnot.line]

/-- The angles near that of the point at infinity stand for large parameters. -/
theorem eventually_le_abs_tan (R : ℝ) {θ₀ : ℝ} (h : Real.cos (θ₀ / 2) = 0) :
    ∀ᶠ θ in 𝓝 θ₀, Real.cos (θ / 2) = 0 ∨ R ≤ |Real.tan (θ / 2)| := by
  have ht : Tendsto (fun θ : ℝ => |Real.tan (θ / 2)|) (𝓝[≠] θ₀) atTop := by
    refine (Real.tendsto_abs_tan_of_cos_eq_zero h).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_id.div_const 2).tendsto θ₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ h'
      exact hθ (by simpa using h')
  have h1 := ht.eventually (eventually_ge_atTop R)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with θ hθ
  by_cases he : θ = θ₀
  · exact Or.inl (he ▸ h)
  · exact Or.inr (hθ he)

/-- Where the long knot is the straight line, the closed curve runs along a great circle. -/
theorem closedCurve_eq_greatCircle (J : Knot.LongKnot) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → J t = Knot.LongKnot.line t) {θ : ℝ}
    (h : Real.cos (θ / 2) = 0 ∨ R ≤ |Real.tan (θ / 2)|) :
    closedCurve J θ = !₂[Real.sin θ, 0, 0, -Real.cos θ] := by
  by_cases hc : Real.cos (θ / 2) = 0
  · have hs : Real.sin θ = 0 := by
      rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, hc, mul_zero]
    have hc' : Real.cos θ = -1 := by
      rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, hc]
      norm_num
    simp [closedCurve, hc, hs, hc']
  · rw [closedCurve, if_neg hc, hR _ (h.resolve_left hc), stereoInv_line_tan hc]

/-- Near the point at infinity the closed curve runs along a great circle. -/
theorem closedCurve_eventuallyEq (J : Knot.LongKnot) {θ₀ : ℝ} (h : Real.cos (θ₀ / 2) = 0) :
    closedCurve J =ᶠ[𝓝 θ₀] fun θ => !₂[Real.sin θ, 0, 0, -Real.cos θ] := by
  obtain ⟨R, hR⟩ := J.eq_line'
  filter_upwards [eventually_le_abs_tan R h] with θ hθ using closedCurve_eq_greatCircle J hR hθ

/-- Away from the point at infinity the closed curve is that of the long knot. -/
theorem closedCurve_eventuallyEq_stereoInv (J : Knot.LongKnot) {θ₀ : ℝ}
    (h : Real.cos (θ₀ / 2) ≠ 0) :
    closedCurve J =ᶠ[𝓝 θ₀]
      fun θ => (stereoInv (J (Real.tan (θ / 2))) : EuclideanSpace ℝ (Fin 4)) := by
  have hc : Continuous fun θ : ℝ => Real.cos (θ / 2) := Real.continuous_cos.comp (by fun_prop)
  filter_upwards [hc.continuousAt.eventually_ne h] with θ hθ
  rw [closedCurve, if_neg hθ]

/-- The great circle `(sin θ, 0, 0, -cos θ)` is smooth. -/
theorem contDiff_greatCircle :
    ContDiff ℝ ∞ fun θ : ℝ => (!₂[Real.sin θ, 0, 0, -Real.cos θ] : EuclideanSpace ℝ (Fin 4)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_cos.neg

/-- The closed curves of a smooth family of long knots that are the straight line outside one ball
depend smoothly on the parameter of the family and on the angle. -/
theorem contDiff_closedCurve_family {F : ℝ → Knot.LongKnot}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {R : ℝ}
    (hR : ∀ u t, R ≤ |t| → F u t = Knot.LongKnot.line t) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => closedCurve (F p.1) p.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u₀, θ₀⟩
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (u₀, θ₀)) (𝓝 θ₀) := continuous_snd.tendsto _
  by_cases h : Real.cos (θ₀ / 2) = 0
  · refine (contDiff_greatCircle.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hsnd.eventually (eventually_le_abs_tan R h)] with p hp
    exact closedCurve_eq_greatCircle (F p.1) (hR p.1) hp
  · have hc : Continuous fun θ : ℝ => Real.cos (θ / 2) := Real.continuous_cos.comp (by fun_prop)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2 / 2) (u₀, θ₀) := by fun_prop
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.tan (p.2 / 2)) (u₀, θ₀) :=
      ContDiffAt.comp (u₀, θ₀) (g := Real.tan) (Real.contDiffAt_tan.2 h) h2
    refine ((contDiff_coe_stereoInv.comp hF).contDiffAt.comp (u₀, θ₀)
      (contDiffAt_fst.prodMk h3)).congr_of_eventuallyEq ?_
    filter_upwards [hsnd.eventually (hc.continuousAt.eventually_ne h)] with p hp
    rw [closedCurve, if_neg hp]
    rfl

/-- The closed curve of a long knot is smooth. -/
theorem contDiff_closedCurve (J : Knot.LongKnot) : ContDiff ℝ ∞ (closedCurve J) := by
  obtain ⟨R, hR⟩ := J.eq_line'
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => J p.2 := J.contDiff'.comp contDiff_snd
  have h := contDiff_closedCurve_family (F := fun _ => J) hF fun _ => hR
  have h0 : ContDiff ℝ ∞ fun θ : ℝ => ((0 : ℝ), θ) := contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using h.comp h0

/-- The velocity of the closed curve of a long knot vanishes nowhere. -/
theorem deriv_closedCurve_ne_zero (J : Knot.LongKnot) (θ₀ : ℝ) : deriv (closedCurve J) θ₀ ≠ 0 := by
  by_cases h : Real.cos (θ₀ / 2) = 0
  · rw [(closedCurve_eventuallyEq J h).deriv_eq]
    intro h0
    have hd := (contDiff_greatCircle.differentiable (by simp) θ₀).hasDerivAt
    rw [h0] at hd
    have h1 : Real.cos θ₀ = 0 := by
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt θ₀ hd
      rw [map_zero] at h2
      exact (Real.hasDerivAt_sin θ₀).unique h2
    rw [show θ₀ = 2 * (θ₀ / 2) by ring, Real.cos_two_mul, h] at h1
    norm_num at h1
  · rw [(closedCurve_eventuallyEq_stereoInv J h).deriv_eq]
    have ht : HasDerivAt (fun θ : ℝ => Real.tan (θ / 2)) (1 / Real.cos (θ₀ / 2) ^ 2 * (1 / 2)) θ₀ :=
      HasDerivAt.comp θ₀ (h₂ := Real.tan) (Real.hasDerivAt_tan h) ((hasDerivAt_id θ₀).div_const 2)
    have hJ : HasDerivAt J (deriv J (Real.tan (θ₀ / 2))) (Real.tan (θ₀ / 2)) :=
      (J.contDiff'.differentiable (by simp) _).hasDerivAt
    have hs := (contDiff_coe_stereoInv.differentiable (by simp) (J (Real.tan (θ₀ / 2)))).hasFDerivAt
    have hd := hs.comp_hasDerivAt θ₀ (hJ.scomp θ₀ ht)
    rw [HasDerivAt.deriv
      (f := fun θ => (stereoInv (J (Real.tan (θ / 2))) : EuclideanSpace ℝ (Fin 4))) hd]
    intro h0
    have h1 := fderiv_coe_stereoInv_injective _ (h0.trans (map_zero _).symm)
    rw [smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have : 1 / Real.cos (θ₀ / 2) ^ 2 * (1 / 2) ≠ 0 := by positivity
      exact this h1
    · exact J.deriv_ne_zero' _ h1

/-- The closed curve of a long knot lies on the unit sphere. -/
theorem closedCurve_mem_sphere (J : Knot.LongKnot) (θ : ℝ) :
    closedCurve J θ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [closedCurve]
  split_ifs
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp
  · exact (stereoInv _).2

/-- The closed curve of a long knot has period `2 π`. -/
theorem periodic_closedCurve (J : Knot.LongKnot) :
    Function.Periodic (closedCurve J) (2 * Real.pi) := by
  intro θ
  have e : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  simp only [closedCurve, e, Real.cos_add_pi, Real.tan_add_pi, neg_eq_zero]

/-- Two angles with the same point of the closed curve of a long knot differ by a multiple of the
period. -/
theorem closedCurve_injective (J : Knot.LongKnot) {s t : ℝ}
    (h : closedCurve J s = closedCurve J t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [closedCurve, closedCurve] at h
  have key : ∀ x : ℝ, (!₂[0, 0, 0, 1] : EuclideanSpace ℝ (Fin 4)) ≠ stereoInv (J x) := fun x h =>
    stereoInv_apply_three_ne_one (J x) (by rw [← h]; simp)
  split_ifs at h with h1 h2 h2
  · obtain ⟨a, ha⟩ := Real.cos_eq_zero_iff.1 h1
    obtain ⟨b, hb⟩ := Real.cos_eq_zero_iff.1 h2
    refine ⟨a - b, ?_⟩
    push_cast
    linarith
  · exact absurd h (key _)
  · exact absurd h.symm (key _)
  · have h3 := J.injective' (stereoInv_injective (Subtype.ext h))
    have h4 : Real.sin (s / 2 - t / 2) = 0 := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff h1 h2] at h3
      rw [Real.sin_sub]
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h4
    exact ⟨k, by linarith⟩

end Published3.LongKnot
