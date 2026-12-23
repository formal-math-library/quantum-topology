/-
A fan near a singularity of index `-1`.
-/
import Canon.Lemmas.Kuperberg.FanNear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# A fan near a singularity of index `-1`

The base point of a circle of a framed Heegaard diagram is a singularity of index `-1` of the
combing, whose two outward-pointing vectors are tangent to the circle.  This file shows, for the
vertical lines beside a vertical half plane, that the condition
`Kuperberg.IsPresentedFraming.IsFanNear` at a base point asks for this position.

## Main definitions

* `Kuperberg.saddleFrame s`: a frame field of `ℝ³` with such a singularity at the origin.
* `Kuperberg.besidePlane`: the vertical lines beside a half plane.

## Main results

* `Kuperberg.isFanNear_saddleFrame_iff`: the condition holds exactly for one of the two positions.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Kuperberg

open IsPresentedFraming

/-- The basis `(-s x, s y, 1)`, `(1, 0, 0)`, `(0, 1, 0)` of `ℝ³`, for the point `(x, y, z)`. -/
def saddleBasis (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun a := !₂[a 1 - s * q 0 * a 0, a 2 + s * q 1 * a 0, a 0]
  invFun w := !₂[w 2, w 0 + s * q 0 * w 2, w 1 - s * q 1 * w 2]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring
  left_inv a := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

/-- The frame field of `ℝ³` with the bases `saddleBasis s q`.  If `s ≠ 0`, the projection of the
first vector `(-s x, s y, 1)` to the plane `z = 0` has at the origin a singularity of index `-1`.
The outward-pointing vectors are tangent to the second axis for `s > 0` and to the first for
`s < 0`. -/
def saddleFrame (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q :=
  saddleBasis s q

/-- The identity outside the plane `x = 0`, whose points are reflected in the origin.  The image of
the open upper half space contains the points beside the half plane `x = 0`, `z > 0`, and no point
of this half plane. -/
def besidePlane (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if v 0 = 0 then -v else v

variable {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)}

/-- Beside the half plane the lines are vertical. -/
theorem fanVelocity_besidePlane (hv : v 0 ≠ 0) :
    fanVelocity (saddleFrame s) besidePlane v = !₂[1, s * v 0, -(s * v 1)] := by
  have h : besidePlane =ᶠ[𝓝 v] id := by
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.eventually_ne
      hv] with w hw
    exact if_neg hw
  rw [fanVelocity, h.mfderiv_eq, h.self_of_nhds, mfderiv_id]
  change (saddleBasis s v).symm (EuclideanSpace.single 2 1) = _
  ext i
  fin_cases i <;> simp [saddleBasis]

/-- On the half plane there are no lines. -/
theorem fanVelocity_besidePlane_of_eq_zero (hv : v 0 = 0) (hv' : v 2 ≠ 0) :
    fanVelocity (saddleFrame s) besidePlane v = 0 := by
  have h : ¬MDifferentiableAt (𝓡 3) (𝓡 3) besidePlane v := fun h => by
    have h₁ : Continuous fun t : ℝ => v + t • EuclideanSpace.single 0 (1 : ℝ) := by fun_prop
    have h₂ : Tendsto (fun t : ℝ => besidePlane (v + t • EuclideanSpace.single 0 1) 2) (𝓝[≠] 0)
        (𝓝 (besidePlane v 2)) := by
      have h₃ : Tendsto (fun t : ℝ => v + t • EuclideanSpace.single 0 (1 : ℝ)) (𝓝[≠] 0) (𝓝 v) := by
        have h₄ := h₁.tendsto 0
        simp only [zero_smul, add_zero] at h₄
        exact h₄.mono_left nhdsWithin_le_nhds
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _).comp
        (h.continuousAt.tendsto.comp h₃)
    have h₃ : (fun t : ℝ => besidePlane (v + t • EuclideanSpace.single 0 1) 2) =ᶠ[𝓝[≠] 0]
        fun _ => v 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp [besidePlane, hv, ht']
    have h₄ := tendsto_nhds_unique (h₂.congr' h₃) tendsto_const_nhds
    simp [besidePlane, hv] at h₄
    exact hv' (by linarith)
  rw [fanVelocity, mfderiv_zero_of_not_mdifferentiableAt h]
  exact map_zero _

/-- The gradient of a function in the frame field. -/
theorem frameGradient_saddleFrame (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : frameGradient (saddleFrame s) f q =
      ![fderiv ℝ f q (EuclideanSpace.single 2 1) -
          s * q 0 * fderiv ℝ f q (EuclideanSpace.single 0 1) +
          s * q 1 * fderiv ℝ f q (EuclideanSpace.single 1 1),
        fderiv ℝ f q (EuclideanSpace.single 0 1), fderiv ℝ f q (EuclideanSpace.single 1 1)] := by
  have h : ∀ a : EuclideanSpace ℝ (Fin 3), saddleBasis s q a =
      (a 1 - s * q 0 * a 0) • EuclideanSpace.single 0 1 +
        (a 2 + s * q 1 * a 0) • EuclideanSpace.single 1 1 + a 0 • EuclideanSpace.single 2 1 :=
    fun a => by ext i; fin_cases i <;> simp [saddleBasis]
  funext i
  change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (saddleBasis s q (EuclideanSpace.single i 1)) = _
  rw [mfderiv_eq_fderiv, h]
  refine (map_add (fderiv ℝ f q) _ _).trans ?_
  rw [map_add, map_smul, map_smul, map_smul]
  fin_cases i <;> simp
  ring

/-- The partial derivatives at the origin of a function which vanishes on the half plane. -/
theorem fderiv_eq_zero_of_besidePlane {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (h : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), q 0 = 0 → 0 < q 2 → f q = 0) {i : Fin 3}
    (hi : i ≠ 0) : fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0 := by
  have hc : Tendsto (fun t : ℝ => t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (𝓝[>] 0)
      (𝓝 0) := by
    have h₁ : Continuous fun t : ℝ => t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by fun_prop
    have h₂ := h₁.tendsto 0
    rw [zero_smul] at h₂
    exact h₂.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun q => fderiv ℝ f q (EuclideanSpace.single i 1)) (𝓝 0)
      (𝓝 (fderiv ℝ f 0 (EuclideanSpace.single i 1))) :=
    ((hf.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).tendsto
  have hf' : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ f q :=
    ((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono fun q hq =>
      hq.differentiableAt (by simp)
  refine tendsto_nhds_unique (hd.comp hc) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hc.eventually h.eventually_nhds, hc.eventually hf', self_mem_nhdsWithin]
    with t ht hft ht0
  have ht0' : 0 < t := ht0
  have h₁ := HasFDerivAt.hasLineDerivAt hft.hasFDerivAt (EuclideanSpace.single i 1)
  refine (HasDerivAt.unique h₁ ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)).symm
  have h₂ : Tendsto (fun r : ℝ => t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      r • EuclideanSpace.single i 1) (𝓝 0) (𝓝 (t • EuclideanSpace.single 2 1)) := by
    have h₃ : Continuous fun r : ℝ => t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      r • EuclideanSpace.single i 1 := by fun_prop
    simpa using h₃.tendsto 0
  have h₃ : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < (t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      r • EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)) 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.tendsto.comp
      h₂).eventually_const_lt (by simpa using ht0')
  filter_upwards [h₂.eventually ht, h₃] with r hr hr'
  exact hr (by simp [hi.symm]) hr'

/-- Close to the origin, beside the half plane on which the function `f` vanishes, there are points
at which the horizontal part of the gradient of `f` is a multiple of `(x, -y)`. -/
theorem exists_besidePlane {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (h : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), q 0 = 0 → 0 < q 2 → f q = 0)
    (hc : fderiv ℝ f 0 (EuclideanSpace.single 0 1) ≠ 0) {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ᶠ q in 𝓝 0, P q) : ∃ q, P q ∧ 0 < q 0 ∧ 0 < q 2 ∧
      q 0 * fderiv ℝ f q (EuclideanSpace.single 1 1) +
        q 1 * fderiv ℝ f q (EuclideanSpace.single 0 1) = 0 ∧
      0 < f q * fderiv ℝ f q (EuclideanSpace.single 0 1) := by
  set c := fderiv ℝ f 0 (EuclideanSpace.single 0 1) with hc_def
  have hd : ∀ i : Fin 3, Tendsto (fun q => c * fderiv ℝ f q (EuclideanSpace.single i 1)) (𝓝 0)
      (𝓝 (c * fderiv ℝ f 0 (EuclideanSpace.single i 1))) := fun i =>
    ((hf.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).tendsto.const_mul c
  have h₁ : ∀ᶠ q in 𝓝 0, |c * fderiv ℝ f q (EuclideanSpace.single 1 1)| <
      c * fderiv ℝ f q (EuclideanSpace.single 0 1) := by
    refine (hd 1).abs.eventually_lt (hd 0) ?_
    rw [fderiv_eq_zero_of_besidePlane hf h one_ne_zero, mul_zero, abs_zero]
    exact mul_self_pos.2 hc
  have h₂ : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ 2 f q :=
    (hf.of_le (by norm_cast)).eventually (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and (h₂.and (h.and hP)))
  have hmem : ∀ x y : ℝ, |x| ≤ r / 2 → |y| ≤ r / 2 →
      (!₂[x, y, r / 2] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball 0 r := fun x y hx hy => by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' hr]
    have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    have := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    simp [abs_of_pos hr]
    nlinarith
  have hr' : 0 < r / 2 := half_pos hr
  have hr'' : |r / 2| ≤ r / 2 := (abs_of_pos hr').le
  let φ : ℝ → ℝ := fun y =>
    c * (r / 2 * fderiv ℝ f !₂[r / 2, y, r / 2] (EuclideanSpace.single 1 1) +
      y * fderiv ℝ f !₂[r / 2, y, r / 2] (EuclideanSpace.single 0 1))
  have hline : Continuous fun y : ℝ => (!₂[r / 2, y, r / 2] : EuclideanSpace ℝ (Fin 3)) := by
    fun_prop
  have hφ : ContinuousOn φ (Icc (-(r / 2)) (r / 2)) := fun y hy => by
    have h₃ : ∀ i : Fin 3, ContinuousAt (fun y => fderiv ℝ f !₂[r / 2, y, r / 2]
        (EuclideanSpace.single i 1)) y := fun i =>
      (ContinuousAt.comp (g := fderiv ℝ f) (f := fun y : ℝ => !₂[r / 2, y, r / 2])
        (((hball _ (hmem (r / 2) y hr'' (abs_le.2 hy))).2.1.fderiv_right (m := 0)
          (by norm_num)).continuousAt) hline.continuousAt).clm_apply continuousAt_const
    exact (((h₃ 1).const_mul (r / 2)).add (continuousAt_id.mul (h₃ 0))).const_mul
      c |>.continuousWithinAt
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (by linarith) hφ (show (0 : ℝ) ∈ Icc _ _ from by
    have h₃ := abs_lt.1 (hball _ (hmem (r / 2) (-(r / 2)) hr'' (by rwa [abs_neg]))).1
    have h₄ := abs_lt.1 (hball _ (hmem (r / 2) (r / 2) hr'' hr'')).1
    constructor <;> simp only [φ] <;> nlinarith)
  have hy' : |y| ≤ r / 2 := abs_le.2 hy
  obtain ⟨h₃, -, -, hPq⟩ := hball _ (hmem (r / 2) y hr'' hy')
  have hpos := (abs_nonneg _).trans_lt h₃
  have hmono : StrictMonoOn (fun x : ℝ => c * f !₂[x, y, r / 2]) (Icc 0 (r / 2)) := by
    have h₄ : ∀ x ∈ Icc 0 (r / 2), HasDerivAt (fun x : ℝ => c * f !₂[x, y, r / 2])
        (c * fderiv ℝ f !₂[x, y, r / 2] (EuclideanSpace.single 0 1)) x := fun x hx => by
      have h₅ := (hball _ (hmem x y (by rw [abs_of_nonneg hx.1]; exact hx.2) hy')).2.1
      have h₆ : HasDerivAt (fun x : ℝ => (!₂[x, y, r / 2] : EuclideanSpace ℝ (Fin 3)))
          (EuclideanSpace.single 0 1) x := by
        have h₇ : (fun x : ℝ => (!₂[x, y, r / 2] : EuclideanSpace ℝ (Fin 3))) =
            fun x => x • EuclideanSpace.single 0 1 + !₂[0, y, r / 2] := by
          funext x
          ext i
          fin_cases i <;> simp
        rw [h₇]
        simpa using ((hasDerivAt_id x).smul_const
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const !₂[0, y, r / 2]
      exact ((h₅.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x h₆).const_mul c
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (h₄ x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(h₄ x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact (abs_nonneg _).trans_lt
      (hball _ (hmem x y (by rw [abs_of_pos hx.1]; exact hx.2.le) hy')).1
  have h₄ := hmono (left_mem_Icc.2 hr'.le) (right_mem_Icc.2 hr'.le) hr'
  simp only at h₄
  rw [(hball _ (hmem 0 y (by simpa using hr'.le) hy')).2.2.1 rfl hr', mul_zero] at h₄
  refine ⟨_, hPq, hr', hr', (mul_eq_zero.1 hy0).resolve_left hc, ?_⟩
  have h₅ := mul_pos h₄ hpos
  have h₆ := sq_pos_of_ne_zero hc
  exact pos_of_mul_pos_right (by linarith) h₆.le

/-- **The position of a circle at its base point.**  Let the upper half space be cut along the half
plane `x = 0`, beside which the fan runs vertically down, and let the first vector of the frame
field be `(-s x, s y, 1)`.  The condition on a fan near the origin says that `s > 0`: the
outward-pointing vectors of the singularity are tangent to the line `x = z = 0` which bounds the
half plane. -/
theorem isFanNear_saddleFrame_iff : IsFanNear (saddleFrame s) {v | 0 ≤ v 2} {v | v 2 ≤ 0}
    1 besidePlane 0 ↔ 0 < s := by
  have himg : ∀ q : EuclideanSpace ℝ (Fin 3), 0 < q 2 →
      (q ∉ besidePlane '' {v | 0 < 1 * v 2} ↔ q 0 = 0) := fun q hq => by
    refine ⟨fun h => by_contra fun h0 => h ⟨q, by simpa using hq, if_neg h0⟩, ?_⟩
    rintro h ⟨v, hv, rfl⟩
    have hv' : 0 < v 2 := by simpa using hv
    by_cases h0 : v 0 = 0
    · simp [besidePlane, h0] at hq
      linarith
    · simp [besidePlane, h0] at h
  constructor
  · rintro ⟨f, hf, hf', hdisc, hfan⟩
    by_contra! hs
    rw [contMDiffAt_iff_contDiffAt] at hf
    rw [mfderiv_eq_fderiv] at hf'
    have h0 : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), q 0 = 0 → 0 < q 2 → f q = 0 := by
      filter_upwards [hdisc] with q hq h0 h2
      exact hq ⟨h2.le, not_le.2 h2⟩ ((himg q h2).2 h0)
    have hc : fderiv ℝ f 0 (EuclideanSpace.single 0 1) ≠ 0 := fun h => hf' <| by
      ext w
      have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
        ext i
        fin_cases i <;> simp [Fin.sum_univ_three]
      rw [hw]
      refine (map_sum (fderiv ℝ f 0) _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
      rw [map_smul]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [h, smul_zero]
      · rw [fderiv_eq_zero_of_besidePlane hf h0 hi, smul_zero]
    have hd : ∀ i : Fin 3, ContinuousAt (fun q => fderiv ℝ f q (EuclideanSpace.single i 1)) 0 :=
      fun i => (hf.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    have h1 : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
        |s * q 0 * fderiv ℝ f q (EuclideanSpace.single 2 1)| <
          |fderiv ℝ f q (EuclideanSpace.single 0 1)| := by
      have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) => s * q 0) 0 := by fun_prop
      refine (h2.mul (hd 2)).abs.eventually_lt (hd 0).abs ?_
      simpa using hc
    have h2 : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ f q :=
      ((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono fun q hq =>
        hq.differentiableAt (by simp)
    obtain ⟨q, ⟨hq, hq1, hq2⟩, hx, hz, hxy, hpos⟩ := exists_besidePlane hf h0 hc
      ((eventually_nhdsWithin_iff.1 (hfan 0 rfl (by simp [besidePlane]))).and (h1.and h2))
    have hΘ : besidePlane q = q := if_neg hx.ne'
    obtain ⟨-, hcone⟩ := hq (by simpa using hz)
    rw [hΘ, frameGradient_sq _ hq2.mdifferentiableAt, frameGradient_saddleFrame,
      fanVelocity_besidePlane hx.ne'] at hcone
    set X := fderiv ℝ f q (EuclideanSpace.single 0 1)
    set Y := fderiv ℝ f q (EuclideanSpace.single 1 1)
    set Z := fderiv ℝ f q (EuclideanSpace.single 2 1)
    have hX : X ≠ 0 := right_ne_zero_of_mul hpos.ne'
    have hf0 : f q ≠ 0 := left_ne_zero_of_mul hpos.ne'
    obtain ⟨d, hd⟩ : ∃ d, d = X + s ^ 2 * (q 0 ^ 2 + q 1 ^ 2) * X - s * q 0 * Z := ⟨_, rfl⟩
    have hdX : 0 < d * X := by
      have h3 : s * q 0 * Z * X < X * X := by
        refine (le_abs_self _).trans_lt ?_
        rw [abs_mul, ← abs_mul_abs_self X]
        exact mul_lt_mul_of_pos_right hq1 (abs_pos.2 hX)
      have h4 := mul_nonneg (mul_nonneg (sq_nonneg s) (add_nonneg (sq_nonneg (q 0))
        (sq_nonneg (q 1)))) (mul_self_nonneg X)
      rw [hd]
      linarith
    have hd0 : d ≠ 0 := left_ne_zero_of_mul hdX.ne'
    have hfd : 0 < f q * d := pos_of_mul_pos_right (a := X * X) (by nlinarith [mul_pos hpos hdX])
      (mul_self_nonneg X)
    have hXd : 0 < X / d := by
      have h3 := div_pos hdX (mul_self_pos.2 hd0)
      rwa [mul_div_mul_left _ _ hd0] at h3
    refine hcone (X / d) (-s * q 0 / (2 * (f q * d))) hXd.le
      (div_nonneg (mul_nonneg (neg_nonneg.2 hs) hx.le) (by positivity)) ?_
    ext i
    fin_cases i
    · simp
      field_simp
      rw [hd]
      linear_combination (-(s ^ 2) * q 1) * hxy
    · simp
      field_simp
      ring
    · simp
      field_simp
      linear_combination -s * hxy
  · intro hs
    have hd : ∀ q : EuclideanSpace ℝ (Fin 3), HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) q := fun q =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    refine ⟨fun q => q 0, contMDiffAt_iff_contDiffAt.2
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt, fun h => ?_,
      .of_forall fun q hq hqΘ => (himg q (not_le.1 hq.2)).1 hqΘ, fun x _ _ => ?_⟩
    · rw [mfderiv_eq_fderiv, (hd 0).fderiv] at h
      have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 = (0 : ℝ) :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
      simp at h1
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv' : v 2 ≠ 0 := by
        have : 0 < v 2 := by simpa using hv
        exact this.ne'
      rw [frameGradient_sq _ (hd _).differentiableAt.mdifferentiableAt, frameGradient_saddleFrame,
        (hd _).fderiv]
      by_cases h0 : v 0 = 0
      · rw [fanVelocity_besidePlane_of_eq_zero h0 hv']
        refine ⟨by simp, fun a b _ _ hab => ?_⟩
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hab
        simp [besidePlane, h0] at h1
      · rw [fanVelocity_besidePlane h0]
        refine ⟨?_, fun a b ha hb hab => ?_⟩
        · simp [PiLp.inner_apply, Fin.sum_univ_three, besidePlane, h0]
          exact (mul_comm _ _).le
        · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hab
          have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hab
          simp [besidePlane, h0] at h1 h2
          have h3 : a * s + 2 * b = 0 :=
            (mul_eq_zero.1 (by linear_combination h2)).resolve_left h0
          have h4 := mul_nonneg ha hs.le
          have h5 : b = 0 := by linarith
          have h6 : a = 0 := (mul_eq_zero.1 (show a * s = 0 by linarith)).resolve_right hs.ne'
          simp [h5, h6] at h1

end Kuperberg

end
