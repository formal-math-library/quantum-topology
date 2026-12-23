/-
A slide of the second string of the twist to the wall.
-/
import Canon.Lemmas.Knot.DiscStringLink.FromTop

/-!
# Sliding the twisting string to the wall

The second string of the twist is slid along the segment from `1 / 2` to `i`, rotating with the
string, and on the wall the turn is postponed to the top face.

## Main results

* `DiscStringLink.exists_twistSlide`: the slide; its last curve rises vertically over `i` during
  the first third of its time.
-/

open Set unitInterval LinkHomotopy.Plane

noncomputable section

namespace DiscStringLink

/-- The twisting string slides to a curve that first rises vertically over `i` and then turns in
the top face. -/
theorem exists_twistSlide :
    ∃ K : C(I × I, ℂ × ℝ), (∀ s : I, K (0, s) = twist.curve 1 s) ∧
      (∀ u : I, ∃ v : I, (v : ℝ) = 1 - u * (1 - ((0 : I) : ℝ)) ∧
        K (u, 0) = (straightArc Complex.I (centres twistPts 1) v, 0) ∧
        K (u, 1) = (straightArc Complex.I (centres twistPts 1) v, 1)) ∧
      (∀ u s : I, u ≠ 0 → K (u, s) ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 \
        ⋃ i, twist.curve i '' Icc 0 1) ∧
      ∀ s : I, (s : ℝ) ≤ 1 / 3 → K (1, s) = (Complex.I, 3 * (s : ℝ)) := by
  let a := straightArc Complex.I (centres twistPts 1)
  let m : ℝ → ℝ := fun u => max 0 (2 * u - 1)
  let φ : ℝ → ℝ := fun s => 2 * Real.pi * max 0 ((3 * s - 1) / 2)
  let θ : ℝ → ℝ → ℝ := fun u s => twistAngle s + m u * (φ s - twistAngle s)
  let h : ℝ → ℝ → ℝ := fun u s => s + m u * (min (3 * s) 1 - s)
  have hta : Continuous twistAngle := continuous_const.mul TorusStrand.contDiff_ramp.continuous
  have hθ : Continuous fun q : I × I => θ q.1 q.2 := by fun_prop
  have hv : ∀ u : I, straightArc Complex.I (centres twistPts 1) (σ u) =
      (((1 - (u : ℝ)) / 2 : ℝ) : ℂ) + ((u : ℝ) : ℂ) * Complex.I := fun u => by
    simp [straightArc_apply, centres, twistPts_one, coe_symm_eq]
    ring
  have hm0 : ∀ u : I, (u : ℝ) ≤ 1 / 2 → m u = 0 := fun u hu => max_eq_left (by linarith)
  have hm1 : ∀ u : I, m u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [u.2.2])⟩
  have hnz : ∀ u : I, straightArc Complex.I (centres twistPts 1) (σ u) ≠ 0 := fun u e => by
    rw [hv] at e
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp at h1 h2
    simp [h2] at h1
  refine ⟨⟨fun q => (a (σ q.1) * Circle.exp (θ q.1 q.2), h q.1 q.2), ?_⟩, fun s => ?_,
    fun u => ⟨σ u, by simp [coe_symm_eq], ?_, ?_⟩, fun u s hu => ⟨⟨?_, ?_⟩, fun e => ?_⟩,
    fun s hs => ?_⟩
  · exact ((a.continuous.comp (continuous_symm.comp continuous_fst)).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp hθ))).prodMk (by fun_prop)
  · simp [a, θ, h, show m 0 = 0 by simp [m], curve_twist_one, twistCurve, straightArc_apply, centres,
      twistPts_one]
  · simp [a, θ, h, φ, twistAngle, TorusStrand.ramp_of_le (t := 0) (by norm_num),
      show max (0 : ℝ) (-1 / 2) = 0 by norm_num]
  · simp [a, θ, h, φ, twistAngle, TorusStrand.ramp_of_ge (t := 1) (by norm_num)]
    norm_num
  · have : ‖straightArc Complex.I (centres twistPts 1) (σ u)‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hv]
      simp [abs_of_nonneg u.2.1, abs_of_nonneg (div_nonneg (sub_nonneg.2 u.2.2) zero_le_two)]
      linarith [u.2.2]
    simpa [a] using this
  · have h1 := hm1 u
    have h3 : min (3 * (s : ℝ)) 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (by linarith [s.2.1]) zero_le_one, min_le_right _ _⟩
    constructor <;> simp only [h, ContinuousMap.coe_mk] <;>
      nlinarith [h1.1, h1.2, h3.1, h3.2, s.2.1, s.2.2]
  · obtain ⟨i, r, -, e⟩ := mem_iUnion.1 e
    have e1 : (twist.curve i r).1 =
        straightArc Complex.I (centres twistPts 1) (σ u) * Circle.exp (θ u s) :=
      congrArg Prod.fst e
    have e2 : (twist.curve i r).2 = h u s := congrArg Prod.snd e
    fin_cases i
    · exact mul_ne_zero (hnz u) (by simp) e1.symm
    · replace e1 : twistCurve r = _ := e1
      have hn := congrArg (‖·‖) e1
      simp only [norm_twistCurve, norm_mul, Circle.norm_coe, mul_one] at hn
      rcases le_or_gt (u : ℝ) (1 / 2) with hu2 | hu2
      · obtain rfl : r = (s : ℝ) := e2.trans (by simp [h, hm0 u hu2])
        have e3 : (1 / 2 : ℂ) = straightArc Complex.I (centres twistPts 1) (σ u) :=
          mul_right_cancel₀ (Circle.coe_ne_zero (twistAngle (s : ℝ) |> Circle.exp))
            (by simpa [twistCurve, θ, hm0 u hu2] using e1)
        rw [hv] at e3
        have h4 := congrArg Complex.im e3
        simp at h4
        exact hu (Subtype.ext h4.symm)
      · have h5 := Complex.abs_im_le_norm (straightArc Complex.I (centres twistPts 1) (σ u))
        rw [← hn, hv] at h5
        simp [abs_of_nonneg u.2.1] at h5
        linarith
  · have h1 : max (0 : ℝ) ((3 * (s : ℝ) - 1) / 2) = 0 := max_eq_left (by linarith)
    have h2 : min (3 * (s : ℝ)) 1 = 3 * s := min_eq_left (by linarith)
    simp [a, θ, h, φ, m, h1, h2, straightArc_apply]
    norm_num [← Complex.exp_add]

end DiscStringLink

end
