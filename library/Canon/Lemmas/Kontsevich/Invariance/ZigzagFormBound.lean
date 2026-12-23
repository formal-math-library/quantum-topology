/-
Bounds for the slopes of the branches of a zigzag profile and for the forms of its open picture.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagBranch
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds for the open zigzag picture

Near its maximum a zigzag profile `p` behaves like `1 - (x - xP) ^ 2`, and near its minimum like
`-1 + (x - xQ) ^ 2`.  So the slope of a branch of the inverse at the height `θ` is at most a
constant times the inverse square root of the distance of `θ` to `1` or to `-1`, and two
branches that meet at a critical point are at a distance at least a constant times the square
root of the distance of the height to the critical level.  This bounds the forms of the open
zigzag picture by integrable functions, except for the pair of branches that meet at an end,
where the form has a simple pole.

## Main results

* `ZigzagProfile.exists_deriv_branch_le`: the bound for the slopes of the branches.
* `ZigzagProfile.exists_form_picture_le`: the bound for the forms of the open zigzag picture.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A smooth function on the line is bounded, on a compact interval, by a constant times the
square of the distance to a critical point `a` in the interval, up to its value at `a`. -/
theorem exists_abs_sub_le_mul_sq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a l u : ℝ}
    (ha : a ∈ Icc l u) (h0 : deriv f a = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc l u, |f x - f a| ≤ A * (x - a) ^ 2 := by
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf1).2
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf2.continuous.continuousOn (s := Icc l u))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a ha)
  have h1 : ∀ y ∈ Icc l u, |deriv f y| ≤ B * |y - a| := by
    intro y hy
    have := (convex_Icc l u).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hf1.differentiable (by simp)).differentiableAt) hB ha hy
    rwa [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine ⟨B + 1, by linarith, fun x hx => ?_⟩
  have hsub : uIcc a x ⊆ Icc l u := uIcc_subset_Icc ha hx
  have h2 : ∀ y ∈ uIcc a x, ‖deriv f y‖ ≤ B * |x - a| := by
    intro y hy
    rw [Real.norm_eq_abs]
    exact (h1 y (hsub hy)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hB0)
  have h3 := (convex_uIcc a x).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (hf.differentiable (by simp)).differentiableAt) h2 left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3
  calc |f x - f a| ≤ B * |x - a| * |x - a| := h3
    _ = B * (x - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ (B + 1) * (x - a) ^ 2 := by nlinarith [sq_nonneg (x - a)]

/-- A continuous function on the line that vanishes at `a`, with a nonzero derivative there, and
has no other zero in a compact interval, is bounded from below on the interval by a positive
constant times the distance to `a`. -/
theorem exists_mul_abs_sub_le_abs {g : ℝ → ℝ} (hg : Continuous g) {a l u : ℝ}
    (hd : DifferentiableAt ℝ g a) (h0 : g a = 0) (h1 : deriv g a ≠ 0)
    (hne : ∀ x ∈ Icc l u, x ≠ a → g x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc l u, c * |x - a| ≤ |g x| := by
  rcases (Icc l u).eq_empty_or_nonempty with he | hn
  · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
  have hc : ContinuousOn (fun x => |dslope g a x|) (Icc l u) :=
    (((continuousOn_dslope univ_mem).mpr ⟨hg.continuousOn, hd⟩).mono
      (subset_univ _)).abs
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hn hc
  have hpos : ∀ x ∈ Icc l u, dslope g a x ≠ 0 := by
    intro x hx
    by_cases hxa : x = a
    · rw [hxa, dslope_same]
      exact h1
    · rw [dslope_of_ne _ hxa, slope_def_field, h0, sub_zero]
      exact div_ne_zero (hne x hx hxa) (sub_ne_zero.mpr hxa)
  refine ⟨|dslope g a x₀|, abs_pos.mpr (hpos x₀ hx₀), fun x hx => ?_⟩
  have h2 : g x = (x - a) * dslope g a x := by
    have := sub_smul_dslope g a x
    rw [h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  rw [h2, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hmin hx) (abs_nonneg _)

/-- The power `-1 / 2` of an absolute value is the inverse of its square root. -/
theorem abs_rpow_neg_half (t : ℝ) : |t| ^ (-(1 / 2) : ℝ) = (√|t|)⁻¹ := by
  rw [Real.rpow_neg (abs_nonneg t), Real.sqrt_eq_rpow]

/-- A quotient whose numerator is at most `2 K (r⁻¹ + t)` and whose denominator is at least
`2 r / A` is at most `K A (r⁻¹ + t) + K A / r ^ 2`, if `r⁻¹ t ≤ r⁻¹ + t`. -/
theorem div_le_add_div_sq {N D K A r t : ℝ} (hK : 0 ≤ K) (hA : 0 < A) (hr : 0 < r)
    (ht : 0 ≤ t) (hN : N ≤ 2 * K * (r⁻¹ + t)) (hD : 2 * r ≤ A * D) (hrt : r⁻¹ * t ≤ r⁻¹ + t) :
    N / D ≤ K * A * (r⁻¹ + t) + K * A / r ^ 2 := by
  have hD0 : 0 < D := by
    by_contra h
    nlinarith [not_lt.mp h]
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  have h1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have h2 : K * A / r ^ 2 = K * A * (r⁻¹ * r⁻¹) := by
    rw [div_eq_mul_inv, sq, mul_inv]
  rw [div_le_iff₀ hD0, h2]
  have h3 : K * (r⁻¹ + t) * (r⁻¹ * (2 * r)) ≤ K * (r⁻¹ + t) * (r⁻¹ * (A * D)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hri.le)
      (mul_nonneg hK (by positivity))
  have h4 : K * (r⁻¹ + t) * (r⁻¹ * (2 * r)) = 2 * K * (r⁻¹ + t) := by
    rw [← mul_assoc r⁻¹, mul_comm r⁻¹ 2, mul_assoc 2, h1]
    ring
  have h5 : K * (r⁻¹ + t) * (r⁻¹ * (A * D)) =
      K * A * D * (r⁻¹ * r⁻¹ + r⁻¹ * t) := by ring
  have h6 : K * A * D * (r⁻¹ * r⁻¹ + r⁻¹ * t) ≤ K * A * D * (r⁻¹ * r⁻¹ + (r⁻¹ + t)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc N ≤ 2 * K * (r⁻¹ + t) := hN
    _ = K * (r⁻¹ + t) * (r⁻¹ * (2 * r)) := h4.symm
    _ ≤ K * (r⁻¹ + t) * (r⁻¹ * (A * D)) := h3
    _ = K * A * D * (r⁻¹ * r⁻¹ + r⁻¹ * t) := h5
    _ ≤ K * A * D * (r⁻¹ * r⁻¹ + (r⁻¹ + t)) := h6
    _ = (K * A * (r⁻¹ + t) + K * A * (r⁻¹ * r⁻¹)) * D := by ring

/-- A quotient whose numerator is at most `2 K w` and whose denominator is at least `g` is at
most `2 K / g * w`. -/
theorem div_le_div_mul {N D K w g : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (hg : 0 < g)
    (hN : N ≤ 2 * K * w) (hD : g ≤ D) : N / D ≤ 2 * K / g * w := by
  have hD0 : 0 < D := hg.trans_le hD
  rw [div_le_iff₀ hD0]
  have h1 : 2 * K / g * w * g ≤ 2 * K / g * w * D :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have h2 : 2 * K / g * w * g = 2 * K * w := by field_simp
  linarith

/-- A bound for a symmetric function of two of three indices from bounds for the three pairs,
written with the conditions on the pair. -/
theorem le_add_ite_of_fin_three {Q : Fin 3 → Fin 3 → ℝ} (hQ : ∀ i i', Q i i' = Q i' i)
    {W P₁ P₂ : ℝ} (h01 : Q 0 1 ≤ W + P₁) (h12 : Q 1 2 ≤ W + P₂) (h02 : Q 0 2 ≤ W)
    {j j' : Fin 3} (hjj' : j ≠ j') :
    Q j j' ≤ W + (if (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) then P₁ else 0) +
      (if (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1) then P₂ else 0) := by
  match j, j', hjj' with
  | 0, 0, hne => exact absurd rfl hne
  | 1, 1, hne => exact absurd rfl hne
  | 2, 2, hne => exact absurd rfl hne
  | 0, 1, _ => simpa using h01
  | 1, 0, _ =>
    rw [hQ]
    simpa using h01
  | 1, 2, _ => simpa using h12
  | 2, 1, _ =>
    rw [hQ]
    simpa using h12
  | 0, 2, _ => simpa using h02
  | 2, 0, _ =>
    rw [hQ]
    simpa using h02

namespace ZigzagProfile

variable (Z : ZigzagProfile)

/-- A height between `-1` and `1` is a height of each of the three branches. -/
theorem mem_heights_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) (j : Fin 3) :
    θ ∈ ZigzagProfile.heights j := by
  fin_cases j
  · exact hθ.2
  · exact hθ
  · exact hθ.1

/-- At a height between `-1` and `1` the branches lie between `-1` and `1`. -/
theorem branch_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) (j : Fin 3) :
    Z.branch j θ ∈ Ioo (-1 : ℝ) 1 := by
  have hx := Z.apply_branch (mem_heights_of_mem_Ioo hθ j)
  constructor
  · by_contra h
    rw [Z.eq_self _ (by rw [abs_of_nonpos (by linarith)]; linarith)] at hx
    linarith [hθ.1]
  · by_contra h
    rw [Z.eq_self _ (by rw [abs_of_nonneg (by linarith)]; linarith)] at hx
    linarith [hθ.2]

/-- The square roots of the distances of the value of a profile to `1` and to `-1` are at most a
constant times the distances of the point to the maximum and to the minimum. -/
theorem exists_sqrt_le : ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
    √|Z.toFun x - 1| ≤ A * |x - Z.xP| ∧ √|Z.toFun x + 1| ≤ A * |x - Z.xQ| := by
  obtain ⟨A₁, hA₁, h₁⟩ := exists_abs_sub_le_mul_sq Z.smooth
    (a := Z.xP) (l := -1) (u := 1) ⟨Z.neg_one_lt_xP.le, (Z.xP_lt_xQ.trans Z.xQ_lt_one).le⟩
    Z.deriv_xP
  obtain ⟨A₂, hA₂, h₂⟩ := exists_abs_sub_le_mul_sq Z.smooth
    (a := Z.xQ) (l := -1) (u := 1) ⟨(Z.neg_one_lt_xP.trans Z.xP_lt_xQ).le, Z.xQ_lt_one.le⟩
    Z.deriv_xQ
  refine ⟨√A₁ + √A₂, by positivity, fun x hx => ⟨?_, ?_⟩⟩
  · have h := h₁ x hx
    rw [Z.apply_xP] at h
    calc √|Z.toFun x - 1| ≤ √(A₁ * (x - Z.xP) ^ 2) := Real.sqrt_le_sqrt h
      _ = √A₁ * |x - Z.xP| := by rw [Real.sqrt_mul hA₁.le, Real.sqrt_sq_eq_abs]
      _ ≤ (√A₁ + √A₂) * |x - Z.xP| :=
        mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg A₂]) (abs_nonneg _)
  · have h := h₂ x hx
    rw [Z.apply_xQ, sub_neg_eq_add] at h
    calc √|Z.toFun x + 1| ≤ √(A₂ * (x - Z.xQ) ^ 2) := Real.sqrt_le_sqrt h
      _ = √A₂ * |x - Z.xQ| := by rw [Real.sqrt_mul hA₂.le, Real.sqrt_sq_eq_abs]
      _ ≤ (√A₁ + √A₂) * |x - Z.xQ| :=
        mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg A₁]) (abs_nonneg _)

/-- The derivative of a profile is bounded from below by a positive constant times the distance
to the maximum, up to the middle between the two critical points, and by the constant times the
distance to the minimum from the middle on. -/
theorem exists_le_abs_deriv : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
    (x ≤ (Z.xP + Z.xQ) / 2 → c * |x - Z.xP| ≤ |deriv Z.toFun x|) ∧
      ((Z.xP + Z.xQ) / 2 ≤ x → c * |x - Z.xQ| ≤ |deriv Z.toFun x|) := by
  have hf1 : ContDiff ℝ ∞ (deriv Z.toFun) := (contDiff_infty_iff_deriv.mp Z.smooth).2
  have hd : ∀ x, DifferentiableAt ℝ (deriv Z.toFun) x := fun x =>
    (hf1.differentiable (by simp)).differentiableAt
  have hPQ := Z.xP_lt_xQ
  obtain ⟨c₁, hc₁, h₁⟩ := exists_mul_abs_sub_le_abs hf1.continuous (hd Z.xP) Z.deriv_xP
    Z.deriv_deriv_xP.ne (l := -1) (u := (Z.xP + Z.xQ) / 2) (by
      intro x hx hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (Z.deriv_pos_of_lt x h).ne'
      · exact (Z.deriv_neg x h (by linarith [hx.2])).ne)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_mul_abs_sub_le_abs hf1.continuous (hd Z.xQ) Z.deriv_xQ
    Z.deriv_deriv_xQ.ne' (l := (Z.xP + Z.xQ) / 2) (u := 1) (by
      intro x hx hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (Z.deriv_neg x (by linarith [hx.1]) h).ne
      · exact (Z.deriv_pos_of_gt x h).ne')
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (h₁ x ⟨hx.1, h⟩)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (h₂ x ⟨h, hx.2⟩)

/-- The inverse of the derivative of a profile at a point between `-1` and `1` whose value is
between `-1` and `1` is at most a constant times the sum of the inverse square roots of the
distances of the value to `1` and to `-1`. -/
theorem exists_abs_inv_deriv_le : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
    Z.toFun x ∈ Ioo (-1 : ℝ) 1 →
      |(deriv Z.toFun x)⁻¹| ≤ C * ((√|Z.toFun x - 1|)⁻¹ + (√|Z.toFun x + 1|)⁻¹) := by
  obtain ⟨A, hA, hA'⟩ := Z.exists_sqrt_le
  obtain ⟨c, hc, hc'⟩ := Z.exists_le_abs_deriv
  refine ⟨A / c, div_pos hA hc, fun x hx hθ => ?_⟩
  have key : ∀ (a s : ℝ), 0 < s → s ≤ A * |x - a| → c * |x - a| ≤ |deriv Z.toFun x| →
      |(deriv Z.toFun x)⁻¹| ≤ A / c * s⁻¹ := by
    intro a s hs h1 h2
    have h3 : 0 < |x - a| := by
      by_contra h
      have : |x - a| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
      rw [this, mul_zero] at h1
      linarith
    have h4 : c * s ≤ A * |deriv Z.toFun x| := by nlinarith
    have h5 : 0 < |deriv Z.toFun x| := lt_of_lt_of_le (mul_pos hc h3) h2
    rw [abs_inv, show A / c * s⁻¹ = (c * s / A)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) ((div_le_iff₀ hA).mpr (by linarith))
  have hs₁ : 0 < √|Z.toFun x - 1| := Real.sqrt_pos.mpr (abs_pos.mpr (by linarith [hθ.2]))
  have hs₂ : 0 < √|Z.toFun x + 1| := Real.sqrt_pos.mpr (abs_pos.mpr (by linarith [hθ.1]))
  rcases le_total x ((Z.xP + Z.xQ) / 2) with h | h
  · refine (key Z.xP _ hs₁ (hA' x hx).1 ((hc' x hx).1 h)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hs₂]) (div_pos hA hc).le
  · refine (key Z.xQ _ hs₂ (hA' x hx).2 ((hc' x hx).2 h)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hs₁]) (div_pos hA hc).le

/-- The slope of a branch is bounded by the inverse square roots of the distances to the two
ends of the zigzag. -/
theorem exists_deriv_branch_le : ∃ C : ℝ, 0 < C ∧ ∀ (j : Fin 3), ∀ θ ∈ Ioo (-1 : ℝ) 1,
    |deriv (Z.branch j) θ| ≤ C * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := Z.exists_abs_inv_deriv_le
  refine ⟨C, hC, fun j θ hθ => ?_⟩
  have hθj := mem_heights_of_mem_Ioo hθ j
  have hx := Z.branch_mem_Ioo hθ j
  have h1 := h _ ⟨hx.1.le, hx.2.le⟩ (by rw [Z.apply_branch hθj]; exact hθ)
  rw [Z.apply_branch hθj] at h1
  rw [(Z.hasDerivAt_branch hθj).deriv, abs_rpow_neg_half, abs_rpow_neg_half]
  exact h1

/-- The quotients of the differences of the slopes of two branches by their distance: for the
two branches that meet at the maximum, for the two that meet at the minimum, and for the two
outer branches. -/
theorem exists_slope_quotient_le : ∃ C : ℝ, 0 < C ∧ ∀ φ ∈ Ioo (-1 : ℝ) 1,
    |(deriv Z.toFun (Z.branch 0 φ))⁻¹ - (deriv Z.toFun (Z.branch 1 φ))⁻¹| /
        |Z.branch 0 φ - Z.branch 1 φ| ≤
      C * ((√|φ - 1|)⁻¹ + (√|φ + 1|)⁻¹) + C / |φ - 1| ∧
    |(deriv Z.toFun (Z.branch 1 φ))⁻¹ - (deriv Z.toFun (Z.branch 2 φ))⁻¹| /
        |Z.branch 1 φ - Z.branch 2 φ| ≤
      C * ((√|φ - 1|)⁻¹ + (√|φ + 1|)⁻¹) + C / |φ + 1| ∧
    |(deriv Z.toFun (Z.branch 0 φ))⁻¹ - (deriv Z.toFun (Z.branch 2 φ))⁻¹| /
        |Z.branch 0 φ - Z.branch 2 φ| ≤
      C * ((√|φ - 1|)⁻¹ + (√|φ + 1|)⁻¹) := by
  obtain ⟨K, hK, hK'⟩ := Z.exists_abs_inv_deriv_le
  obtain ⟨A, hA, hA'⟩ := Z.exists_sqrt_le
  have hPQ : 0 < Z.xQ - Z.xP := sub_pos.mpr Z.xP_lt_xQ
  have hC₁ : K * A ≤ 2 * K / (Z.xQ - Z.xP) + K * A := by
    have : 0 < 2 * K / (Z.xQ - Z.xP) := by positivity
    linarith
  have hC₂ : 2 * K / (Z.xQ - Z.xP) ≤ 2 * K / (Z.xQ - Z.xP) + K * A := by
    have : 0 < K * A := by positivity
    linarith
  refine ⟨2 * K / (Z.xQ - Z.xP) + K * A, by positivity, fun φ hφ => ?_⟩
  have hr₁ : 0 < √|φ - 1| := Real.sqrt_pos.mpr (abs_pos.mpr (by linarith [hφ.2]))
  have hr₂ : 0 < √|φ + 1| := Real.sqrt_pos.mpr (abs_pos.mpr (by linarith [hφ.1]))
  have hs₁ : 0 < (√|φ - 1|)⁻¹ := inv_pos.mpr hr₁
  have hs₂ : 0 < (√|φ + 1|)⁻¹ := inv_pos.mpr hr₂
  have hmem : ∀ j, Z.branch j φ ∈ Icc (-1 : ℝ) 1 := fun j =>
    ⟨(Z.branch_mem_Ioo hφ j).1.le, (Z.branch_mem_Ioo hφ j).2.le⟩
  have happ : ∀ j, Z.toFun (Z.branch j φ) = φ := fun j =>
    Z.apply_branch (mem_heights_of_mem_Ioo hφ j)
  have hd : ∀ j, |(deriv Z.toFun (Z.branch j φ))⁻¹| ≤ K * ((√|φ - 1|)⁻¹ + (√|φ + 1|)⁻¹) := by
    intro j
    have := hK' _ (hmem j) (by rw [happ j]; exact hφ)
    rwa [happ j] at this
  have hnum : ∀ j j', |(deriv Z.toFun (Z.branch j φ))⁻¹ - (deriv Z.toFun (Z.branch j' φ))⁻¹| ≤
      2 * K * ((√|φ - 1|)⁻¹ + (√|φ + 1|)⁻¹) := fun j j' =>
    (abs_sub _ _).trans (by linarith [hd j, hd j'])
  have h0 : Z.branch 0 φ < Z.xP := Z.branch_mem (mem_heights_of_mem_Ioo hφ 0)
  have h1 : Z.branch 1 φ ∈ Ioo Z.xP Z.xQ := Z.branch_mem (mem_heights_of_mem_Ioo hφ 1)
  have h2 : Z.xQ < Z.branch 2 φ := Z.branch_mem (mem_heights_of_mem_Ioo hφ 2)
  have e0 := (hA' _ (hmem 0)).1
  have e1 := (hA' _ (hmem 1)).1
  have e1' := (hA' _ (hmem 1)).2
  have e2 := (hA' _ (hmem 2)).2
  rw [happ, abs_of_neg (show Z.branch 0 φ - Z.xP < 0 by linarith)] at e0
  rw [happ, abs_of_pos (show 0 < Z.branch 1 φ - Z.xP by linarith [h1.1])] at e1
  rw [happ, abs_of_neg (show Z.branch 1 φ - Z.xQ < 0 by linarith [h1.2])] at e1'
  rw [happ, abs_of_pos (show 0 < Z.branch 2 φ - Z.xQ by linarith)] at e2
  have hcross : (√|φ - 1|)⁻¹ * (√|φ + 1|)⁻¹ ≤ (√|φ - 1|)⁻¹ + (√|φ + 1|)⁻¹ := by
    rcases le_total φ 0 with h | h
    · have : (√|φ - 1|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by
        rw [abs_of_neg (show φ - 1 < 0 by linarith)]; linarith))
      nlinarith
    · have : (√|φ + 1|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by
        rw [abs_of_pos (show 0 < φ + 1 by linarith)]; linarith))
      nlinarith
  have hW : 0 ≤ (√|φ - 1|)⁻¹ + (√|φ + 1|)⁻¹ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hD : 2 * √|φ - 1| ≤ A * |Z.branch 0 φ - Z.branch 1 φ| := by
      rw [abs_of_neg (show Z.branch 0 φ - Z.branch 1 φ < 0 by linarith [h1.1])]
      nlinarith
    have h := div_le_add_div_sq hK.le hA hr₁ hs₂.le (hnum 0 1) hD hcross
    rw [Real.sq_sqrt (abs_nonneg _)] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hC₁ hW)
      (div_le_div_of_nonneg_right hC₁ (abs_nonneg _)))
  · have hD : 2 * √|φ + 1| ≤ A * |Z.branch 1 φ - Z.branch 2 φ| := by
      rw [abs_of_neg (show Z.branch 1 φ - Z.branch 2 φ < 0 by linarith [h1.2])]
      nlinarith
    have hN : |(deriv Z.toFun (Z.branch 1 φ))⁻¹ - (deriv Z.toFun (Z.branch 2 φ))⁻¹| ≤
        2 * K * ((√|φ + 1|)⁻¹ + (√|φ - 1|)⁻¹) := by
      rw [add_comm (√|φ + 1|)⁻¹ (√|φ - 1|)⁻¹]
      exact hnum 1 2
    have hrt : (√|φ + 1|)⁻¹ * (√|φ - 1|)⁻¹ ≤ (√|φ + 1|)⁻¹ + (√|φ - 1|)⁻¹ := by
      rw [mul_comm, add_comm (√|φ + 1|)⁻¹ (√|φ - 1|)⁻¹]
      exact hcross
    have h := div_le_add_div_sq hK.le hA hr₂ hs₁.le hN hD hrt
    rw [Real.sq_sqrt (abs_nonneg _), add_comm (√|φ + 1|)⁻¹ (√|φ - 1|)⁻¹] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hC₁ hW)
      (div_le_div_of_nonneg_right hC₁ (abs_nonneg _)))
  · have hD : Z.xQ - Z.xP ≤ |Z.branch 0 φ - Z.branch 2 φ| := by
      rw [abs_of_neg (show Z.branch 0 φ - Z.branch 2 φ < 0 by linarith [h1.1, h1.2])]
      linarith
    exact (div_le_div_mul hK.le hW hPQ (hnum 0 2) hD).trans
      (mul_le_mul_of_nonneg_right hC₂ hW)

/-- The positions of the edges of the open zigzag picture are differentiable at the heights
between `-1` and `1`; the velocity is the slope of the branch, up to the sign of the direction
in which the graph is read. -/
theorem hasDerivAt_pos_picture (b : Bool) (j : Fin 3) {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt ((Z.picture b).pos j)
      (((if b then 1 else -1 : ℝ) *
        (deriv Z.toFun (Z.branch j (if b then θ else -θ)))⁻¹ : ℝ) : ℂ) θ := by
  cases b
  · have hφ : -θ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h1 := (Z.hasDerivAt_branch (mem_heights_of_mem_Ioo hφ j)).comp θ (hasDerivAt_neg' θ)
    have h2 := h1.ofReal_comp
    convert h2 using 1
    · funext t
      simp [picture]
    · simp
  · have h2 := (Z.hasDerivAt_branch (mem_heights_of_mem_Ioo hθ j)).ofReal_comp
    convert h2 using 1
    · funext t
      simp [picture]
    · simp

/-- The norm of a form of the open zigzag picture at a height between `-1` and `1`: the
difference of the slopes of the two branches divided by their distance. -/
theorem norm_form_picture (b : Bool) (j j' : Fin 3) {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) :
    ‖(Z.picture b).form (j, j') θ‖ =
      |(deriv Z.toFun (Z.branch j (if b then θ else -θ)))⁻¹ -
          (deriv Z.toFun (Z.branch j' (if b then θ else -θ)))⁻¹| /
        |Z.branch j (if b then θ else -θ) - Z.branch j' (if b then θ else -θ)| := by
  have hpos : ∀ i : Fin 3,
      (Z.picture b).pos i θ = (Z.branch i (if b then θ else -θ) : ℂ) := fun i => rfl
  show ‖(deriv ((Z.picture b).pos j) θ - deriv ((Z.picture b).pos j') θ) /
    ((Z.picture b).pos j θ - (Z.picture b).pos j' θ)‖ = _
  rw [(Z.hasDerivAt_pos_picture b j hθ).deriv, (Z.hasDerivAt_pos_picture b j' hθ).deriv, hpos,
    hpos, ← Complex.ofReal_sub, ← Complex.ofReal_sub, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
  cases b <;> simp

/-- The forms of the open zigzag picture are bounded by the inverse square roots of the
distances to the two ends, plus the inverse distance to the end at which the two edges meet. -/
theorem exists_form_picture_le (b : Bool) : ∃ C : ℝ, 0 < C ∧ ∀ j j' : Fin 3, j ≠ j' →
    ∀ θ ∈ Ioo (-1 : ℝ) 1,
      ‖(Z.picture b).form (j, j') θ‖ ≤
        C * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) +
          (if (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) then C / |θ - (if b then 1 else -1)| else 0) +
          (if (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1) then C / |θ - (if b then -1 else 1)| else 0) := by
  obtain ⟨C, hC, h⟩ := Z.exists_slope_quotient_le
  refine ⟨C, hC, fun j j' hjj' θ hθ => ?_⟩
  rw [Z.norm_form_picture b j j' hθ, abs_rpow_neg_half, abs_rpow_neg_half]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = if b then θ else -θ := ⟨_, rfl⟩
  rw [← hφ]
  have hφI : φ ∈ Ioo (-1 : ℝ) 1 := by
    rw [hφ]
    cases b
    · exact ⟨by simp only [Bool.false_eq_true, if_false]; linarith [hθ.2],
        by simp only [Bool.false_eq_true, if_false]; linarith [hθ.1]⟩
    · exact hθ
  have e1 : |φ - 1| = |θ - (if b then 1 else -1)| := by
    rw [hφ]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [← abs_neg]
      ring_nf
    · simp
  have e2 : |φ + 1| = |θ - (if b then -1 else 1)| := by
    rw [hφ]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [← abs_neg]
      ring_nf
    · simp
  have eW : (√|φ - 1|)⁻¹ + (√|φ + 1|)⁻¹ = (√|θ - 1|)⁻¹ + (√|θ + 1|)⁻¹ := by
    rw [e1, e2]
    cases b
    · simp only [Bool.false_eq_true, if_false, sub_neg_eq_add]
      exact add_comm _ _
    · simp
  obtain ⟨h01, h12, h02⟩ := h φ hφI
  rw [eW] at h01 h12 h02
  rw [e1] at h01
  rw [e2] at h12
  exact le_add_ite_of_fin_three
    (Q := fun i i' => |(deriv Z.toFun (Z.branch i φ))⁻¹ - (deriv Z.toFun (Z.branch i' φ))⁻¹| /
      |Z.branch i φ - Z.branch i' φ|)
    (fun i i' => by
      show |_ - _| / |_ - _| = |_ - _| / |_ - _|
      rw [abs_sub_comm, abs_sub_comm (Z.branch i φ)]) h01 h12 h02 hjj'

end ZigzagProfile

end Invariance

end Kontsevich

end
