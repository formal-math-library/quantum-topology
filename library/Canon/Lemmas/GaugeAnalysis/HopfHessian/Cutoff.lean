/-
Cut-off functions of small energy on the complement of the Hopf link with its arc.
-/
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Calculus
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Metric
import Canon.Lemmas.InstantonFloer.Divergence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cut-off functions of small energy

The link and the arc lie in the zero sets on the sphere of `s = |z₁ z₂|²` and of
`σ = x₁² + x₃²`.  Both have sublevel sets of volume linear in the level, so the average of
`n + 1` cut-offs at levels in geometric progression has gradient of squared norm `O(1 / n)` in
the mean.  The direction `e₁`, in which the inverse cone metric times its volume grows, is
tangent to the levels of `s`.

## Main results

* `GaugeAnalysis.HopfHessian.sphereIntegral_energy_cutoff_le`: the energies of the cut-offs tend to
  zero.
* `GaugeAnalysis.HopfHessian.eventually_cutoff_eq_one`: where one cut-off is non-zero the later ones
  are eventually one.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology Pointwise
open Metric MeasureTheory SingularInstanton Filter

noncomputable section

namespace GaugeAnalysis.HopfHessian

/-! ### Profiles -/

/-- The levels `4^(-(j + n))`. -/
def level (n j : ℕ) : ℝ := ((4 : ℝ) ^ (j + n))⁻¹

/-- The average of the steps at the levels `level n j`, `j ≤ n`. -/
def profile (n : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), Real.smoothTransition (r / level n j - 1)

/-- The bound for the squared gradient of the average. -/
def weight (n : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ ^ 2 *
    ∑ j ∈ Finset.range (n + 1), if r < 2 * level n j then 2 / level n j else 0

/-- The levels are positive. -/
theorem level_pos (n j : ℕ) : 0 < level n j := by unfold level; positivity

/-- A smaller index gives a level at least four times as large. -/
theorem four_mul_level_le (n : ℕ) {i j : ℕ} (h : i < j) : 4 * level n j ≤ level n i := by
  have h1 : (4 : ℝ) ^ (i + n) * 4 ≤ 4 ^ (j + n) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold level
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The weight is non-negative. -/
theorem weight_nonneg (n : ℕ) (r : ℝ) : 0 ≤ weight n r :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by
    split_ifs <;> [exact div_nonneg zero_le_two (level_pos n j).le; exact le_rfl])

/-- The average is smooth. -/
theorem contDiff_profile (n : ℕ) : ContDiff ℝ ∞ (profile n) :=
  contDiff_const.mul (ContDiff.sum fun _ _ =>
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const))

/-- The average lies between zero and one. -/
theorem profile_mem_Icc (n : ℕ) (r : ℝ) : profile n r ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    Real.smoothTransition.nonneg _), ?_⟩
  rw [profile, inv_mul_le_iff₀ (by positivity), mul_one]
  refine (Finset.sum_le_sum fun j _ => Real.smoothTransition.le_one _).trans ?_
  simp

/-- The average vanishes below the lowest level. -/
theorem profile_eq_zero {n : ℕ} {r : ℝ} (h : r ≤ level n n) : profile n r = 0 := by
  have h0 : ∀ j ∈ Finset.range (n + 1), Real.smoothTransition (r / level n j - 1) = 0 := by
    intro j hj
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one (level_pos n j)).2 ?_))
    rcases (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).eq_or_lt with rfl | hlt
    · exact h
    · linarith [four_mul_level_le n hlt, level_pos n n]
  rw [profile, Finset.sum_eq_zero h0, mul_zero]

/-- The average is one above twice the highest level. -/
theorem profile_eq_one {n : ℕ} {r : ℝ} (h : 2 * level n 0 ≤ r) : profile n r = 1 := by
  have h1 : ∀ j ∈ Finset.range (n + 1), Real.smoothTransition (r / level n j - 1) = 1 := by
    intro j _
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ (level_pos n j)]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · linarith
    · linarith [four_mul_level_le n hj, level_pos n j]
  rw [profile, Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- The squared derivative of the averages, times the variable, is bounded by the weight. -/
theorem exists_deriv_profile_le :
    ∃ M, ∀ (n : ℕ) {r : ℝ}, 0 ≤ r → deriv (profile n) r ^ 2 * r ≤ M ^ 2 * weight n r := by
  set T := Real.smoothTransition
  have hout : ∀ y, y ∉ Set.Ioo (0 : ℝ) 1 → deriv T y = 0 := fun y hy => by
    rcases not_and_or.1 hy with h | h
    · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => by
        show Real.smoothTransition y ≤ Real.smoothTransition z
        rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 h)]
        exact Real.smoothTransition.nonneg z)
    · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z => by
        show Real.smoothTransition z ≤ Real.smoothTransition y
        rw [Real.smoothTransition.one_of_one_le (not_lt.1 h)]
        exact Real.smoothTransition.le_one z)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hb : ∀ y, |deriv T y| ≤ M := fun y => by
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · exact hM y (Set.Ioo_subset_Icc_self hy)
    · rw [hout y hy, abs_zero]; exact hM0
  refine ⟨M, fun n r hr => ?_⟩
  set d : ℕ → ℝ := fun j => deriv T (r / level n j - 1) / level n j
  have hd : deriv (profile n) r = ((n : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), d j := by
    refine ((HasDerivAt.fun_sum fun j _ => ?_).const_mul _).deriv
    have h1 := ((hasDerivAt_id' r).div_const (level n j)).sub_const 1
    have h2 := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero)
      (r / level n j - 1)).hasDerivAt.comp r h1
    exact h2.congr_deriv (by simp [d, T, div_eq_mul_inv])
  have hint : ∀ j, d j ≠ 0 → level n j < r ∧ r < 2 * level n j := fun j hj => by
    have hmem : r / level n j - 1 ∈ Set.Ioo (0 : ℝ) 1 := by
      by_contra h
      exact hj (by simp [d, hout _ h])
    have hl := level_pos n j
    obtain ⟨h1, h2⟩ := hmem
    rw [sub_pos, one_lt_div hl] at h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hl] at h2
    exact ⟨h1, by linarith⟩
  have hone : ∀ i j, d i ≠ 0 → d j ≠ 0 → i = j := fun i j hi hj => by
    obtain ⟨a1, a2⟩ := hint i hi
    obtain ⟨b1, b2⟩ := hint j hj
    rcases lt_trichotomy i j with h | h | h
    · linarith [four_mul_level_le n h, level_pos n j]
    · exact h
    · linarith [four_mul_level_le n h, level_pos n i]
  rw [hd, weight, mul_pow, ← mul_assoc, mul_comm (M ^ 2)]
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnn : ∀ j, 0 ≤ if r < 2 * level n j then 2 / level n j else 0 := fun j => by
    split_ifs <;> [exact div_nonneg zero_le_two (level_pos n j).le; exact le_rfl]
  by_cases hz : ∃ i ∈ Finset.range (n + 1), d i ≠ 0
  · obtain ⟨i, hi, hdi⟩ := hz
    rw [Finset.sum_eq_single i (fun j _ hji => by_contra fun h => hji (hone j i h hdi))
      (fun h => absurd hi h)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hnn j) hi) (sq_nonneg M))
    obtain ⟨h1, h2⟩ := hint i hdi
    have hl := level_pos n i
    rw [if_pos h2]
    have hdM : d i ^ 2 ≤ M ^ 2 / level n i ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (sq_le_sq' (neg_le_of_abs_le (hb _))
        (le_of_abs_le (hb _))) (sq_nonneg _)
    calc d i ^ 2 * r ≤ M ^ 2 / level n i ^ 2 * (2 * level n i) :=
          mul_le_mul hdM h2.le hr (by positivity)
      _ = M ^ 2 * (2 / level n i) := by field_simp
  · push Not at hz
    rw [Finset.sum_eq_zero hz]
    simpa using mul_nonneg (sq_nonneg M) (Finset.sum_nonneg fun j _ => hnn j)

/-! ### The functions on the sphere -/

/-- The square of `|z₁ z₂|`. -/
def linkSq (x : ℍ[ℝ]) : ℝ := ⟪hopfFn x, hopfFn x⟫

/-- The square of the distance from the plane of the arc. -/
def planeSq (x : ℍ[ℝ]) : ℝ := ⟪imUnit 0, x⟫ ^ 2 + ⟪imUnit 2, x⟫ ^ 2

/-- The index of the second profile. -/
def planeIndex (n : ℕ) : ℕ := (n + 1) * 4 ^ n

/-- The cut-off functions. -/
def cutoff (n : ℕ) (x : ℍ[ℝ]) : ℝ :=
  profile n (linkSq x) * profile (planeIndex n) (planeSq x)

/-- The second index is at least the first. -/
theorem le_planeIndex (n : ℕ) : n ≤ planeIndex n :=
  (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- The function `σ` is smooth. -/
theorem contDiff_planeSq : ContDiff ℝ ∞ planeSq :=
  ((contDiff_const.inner ℝ contDiff_id).pow 2).add ((contDiff_const.inner ℝ contDiff_id).pow 2)

/-- The function `σ` is continuous. -/
theorem continuous_planeSq : Continuous planeSq := contDiff_planeSq.continuous

/-- The cut-offs are smooth. -/
theorem contDiff_cutoff (n : ℕ) : ContDiff ℝ ∞ (cutoff n) := by
  have h : ContDiff ℝ ∞ hopfFn := contDiff_hopfFn
  exact ((contDiff_profile n).comp (h.inner ℝ h)).mul ((contDiff_profile _).comp contDiff_planeSq)

/-- The part of the sphere outside which a cut-off vanishes. -/
def cutoffSupport (n : ℕ) : Set ℍ[ℝ] :=
  {x | ‖x‖ = 1 ∧ level n n ≤ linkSq x ∧ level (planeIndex n) (planeIndex n) ≤ planeSq x}

/-- The support is closed. -/
theorem isClosed_cutoffSupport (n : ℕ) : IsClosed (cutoffSupport n) := by
  have h : Continuous hopfFn := contDiff_hopfFn.continuous (𝕜 := ℝ) (n := ∞)
  exact (isClosed_eq continuous_norm continuous_const).inter
    (IsClosed.inter (s₁ := {x | level n n ≤ linkSq x})
      (s₂ := {x | level (planeIndex n) (planeIndex n) ≤ planeSq x})
      (isClosed_le continuous_const (h.inner h)) (isClosed_le continuous_const continuous_planeSq))

/-- Points with both functions positive lie in the complement. -/
theorem mem_complement_of_pos {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hs : 0 < linkSq x)
    (hp : 0 < planeSq x) : x ∈ greatHopf.complement := by
  have h : hopfFn x ≠ 0 := fun e => by simp [linkSq, e] at hs
  rw [hopfFn, mul_ne_zero_iff] at h
  refine mem_complement_greatHopf_iff.2 ⟨hx, ?_⟩
  simp only [twoCone, coordPair_apply, Set.mem_ofPred_eq]
  refine ⟨h.1, h.2, ?_⟩
  by_contra hc
  push Not at hc
  simp [planeSq, coordOne_apply, coordTwo_apply, inner_eq_components, re_imUnit,
    imUnit_coords] at hc hp
  simp [hc.1, hc.2.2.1] at hp

/-- The support lies in the complement. -/
theorem cutoffSupport_subset (n : ℕ) : cutoffSupport n ⊆ greatHopf.complement := fun _ hx =>
  mem_complement_of_pos hx.1 ((level_pos _ _).trans_le hx.2.1) ((level_pos _ _).trans_le hx.2.2)

/-- The cut-off vanishes on the sphere outside the support. -/
theorem cutoff_eq_zero {n : ℕ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : x ∉ cutoffSupport n) :
    cutoff n x = 0 := by
  simp only [cutoffSupport, Set.mem_ofPred_eq, hx, true_and, not_and_or, not_le] at h
  rcases h with h | h <;> simp [cutoff, profile_eq_zero h.le]

/-- Levels tend to zero. -/
theorem eventually_level_le {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, 2 * level n 0 ≤ r := by
  have h : Tendsto (fun n : ℕ => 2 * level n 0) atTop (𝓝 (2 * 0)) := by
    simp only [level, zero_add]
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).inv_tendsto_atTop
      ).const_mul 2
  rw [mul_zero] at h
  exact (h.eventually (ge_mem_nhds hr))

/-- For a point with both functions positive the cut-offs are eventually one there. -/
theorem eventually_cutoff_eq_one_of_pos {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    ∀ᶠ n in atTop, ∀ x, r ≤ linkSq x → r' ≤ planeSq x → cutoff n x = 1 := by
  filter_upwards [eventually_level_le hr,
    (tendsto_atTop_mono le_planeIndex tendsto_id).eventually (eventually_level_le hr')]
    with n h h' x hs hp
  rw [cutoff, profile_eq_one (h.trans hs), profile_eq_one (h'.trans hp), mul_one]

/-- Where one cut-off is non-zero the later ones are eventually one. -/
theorem eventually_cutoff_eq_one (m : ℕ) :
    ∀ᶠ n in atTop, ∀ x ∈ cutoffSupport m, cutoff n x = 1 :=
  (eventually_cutoff_eq_one_of_pos (level_pos m m)
    (level_pos (planeIndex m) (planeIndex m))).mono fun _ h x hx => h x hx.2.1 hx.2.2

/-- The absolute value of a cut-off is at most one. -/
theorem abs_cutoff_le (n : ℕ) (x : ℍ[ℝ]) : |cutoff n x| ≤ 1 := by
  have h1 := profile_mem_Icc n (linkSq x)
  have h2 := profile_mem_Icc (planeIndex n) (planeSq x)
  rw [cutoff, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact mul_le_one₀ h1.2 h2.1 h2.2

/-- The cut-off has no derivative on the sphere outside its support. -/
theorem frameDeriv_cutoff_eq_zero {n : ℕ} (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h : x ∉ cutoffSupport n) : frameDeriv a (cutoff n) x = 0 := by
  have hc : Tendsto (fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)) (𝓝 0)
      (𝓝 x) := by
    have h1 := (hasDerivAt_frameCurve x (imUnit a)).continuousAt
    rwa [ContinuousAt, frameCurve_zero] at h1
  refine (EventuallyEq.deriv_eq ?_).trans (deriv_const 0 (0 : ℝ))
  filter_upwards [hc.eventually ((isClosed_cutoffSupport n).isOpen_compl.mem_nhds h)] with s hs
  exact cutoff_eq_zero ((norm_frameCurve a x s).trans hx) hs

/-- The derivatives of `s` along the frame are at most `2 √s`, and zero along `e₁`. -/
theorem frameDeriv_linkSq {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (a : Fin 3) :
    frameDeriv a linkSq x = 2 * ⟪hopfFn x, frameDeriv a hopfFn x⟫ ∧
      frameDeriv a linkSq x ^ 2 ≤ 4 * linkSq x := by
  have h := hasDerivAt_comp_frameCurve a
    ((contDiff_hopfFn.differentiable (by simp)) x).hasFDerivAt
  have hd := h.deriv
  rw [← frameDeriv] at hd
  have h2 := (h.inner ℝ h).deriv
  simp only [frameCurve_zero, ← hd] at h2
  have e : frameDeriv a linkSq x = 2 * ⟪hopfFn x, frameDeriv a hopfFn x⟫ := by
    rw [two_mul]
    nth_rewrite 2 [real_inner_comm]
    exact h2
  refine ⟨e, ?_⟩
  have hle : ‖frameDeriv a hopfFn x‖ ≤ 1 := by
    have hsq := coord_sq_add hx
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [frameDeriv_hopfFn_zero, norm_zero]
      norm_num
    · rw [frameDeriv_hopfFn_one]
      exact (norm_sub_le _ _).trans (by rw [norm_pow, norm_pow, hsq])
    · rw [frameDeriv_hopfFn_two, norm_mul, Complex.norm_I, one_mul]
      exact (norm_add_le _ _).trans (by rw [norm_pow, norm_pow, hsq])
  have hi : ⟪hopfFn x, frameDeriv a hopfFn x⟫ ^ 2 ≤ linkSq x := by
    rw [linkSq, real_inner_self_eq_norm_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hle)) 2
  rw [e, mul_pow]
  linarith

/-- The derivatives of `σ` along the frame are at most `4 √σ`. -/
theorem frameDeriv_planeSq_le {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (a : Fin 3) :
    frameDeriv a planeSq x ^ 2 ≤ 16 * planeSq x := by
  have h : ∀ b, HasDerivAt (fun s : ℝ =>
      ⟪imUnit b, x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)⟫)
      ⟪imUnit b, x * imUnit a⟫ 0 := fun b =>
    hasDerivAt_comp_frameCurve a (innerSL ℝ (imUnit b)).hasFDerivAt
  have h2 := (((h 0).pow 2).add ((h 2).pow 2)).deriv
  simp only [frameCurve_zero] at h2
  rw [show frameDeriv a planeSq x = _ from h2]
  have hb : ∀ b, ⟪imUnit b, x * imUnit a⟫ ^ 2 ≤ 1 := fun b => by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (by simp [norm_imUnit, hx]))
  have h0 := hb 0
  have h1 := hb 2
  simp only [planeSq]
  push_cast
  simp only [pow_one]
  nlinarith [sq_nonneg (⟪imUnit 0, x⟫ * ⟪imUnit 2, x * imUnit a⟫ -
    ⟪imUnit 2, x⟫ * ⟪imUnit 0, x * imUnit a⟫)]

/-- The bound on the energy of a cut-off. -/
theorem exists_energy_cutoff_le : ∃ M, ∀ (n : ℕ) (x : ℍ[ℝ]), ‖x‖ = 1 →
    energy (fun a => frameDeriv a (cutoff n) x) x ≤
      M * (weight n (linkSq x) + 4 ^ n * weight (planeIndex n) (planeSq x)) := by
  obtain ⟨M, hM⟩ := exists_deriv_profile_le
  refine ⟨600 * M ^ 2, fun n x hx => ?_⟩
  have hw := weight_nonneg n (linkSq x)
  have hw' := weight_nonneg (planeIndex n) (planeSq x)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  by_cases hmem : x ∈ cutoffSupport n
  swap
  · simp only [frameDeriv_cutoff_eq_zero _ hx hmem, energy, dotProduct, zero_mul,
      Finset.sum_const_zero, mul_zero]
    positivity
  set N := planeIndex n
  set u := deriv (profile n) (linkSq x)
  set v := deriv (profile N) (planeSq x)
  set c : Fin 3 → ℝ := fun a => frameDeriv a (cutoff n) x
  have hfn : ContDiff ℝ ∞ hopfFn := contDiff_hopfFn
  have hs0 : ContDiff ℝ ∞ linkSq := hfn.inner ℝ hfn
  have hp0 : ContDiff ℝ ∞ planeSq := contDiff_planeSq
  have hcurve : ∀ {f : ℍ[ℝ] → ℝ}, ContDiff ℝ ∞ f → ∀ a, HasDerivAt
      (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)))
      (frameDeriv a f x) 0 := fun {f} hf a =>
    (hasDerivAt_comp_frameCurve a
      ((hf.differentiable (by simp)) x).hasFDerivAt).differentiableAt.hasDerivAt
  have hc : ∀ a, c a = u * frameDeriv a linkSq x * profile N (planeSq x) +
      profile n (linkSq x) * (v * frameDeriv a planeSq x) := fun a => by
    have h1 := ((contDiff_profile n).differentiable (by simp) (linkSq x)).hasDerivAt
    have h2 := ((contDiff_profile N).differentiable (by simp) (planeSq x)).hasDerivAt
    have h3 := (h1.comp_of_eq 0 (hcurve hs0 a) (by rw [frameCurve_zero])).mul
      (h2.comp_of_eq 0 (hcurve hp0 a) (by rw [frameCurve_zero]))
    have h4 := h3.deriv
    simp only [Function.comp_apply, frameCurve_zero] at h4
    exact h4
  obtain ⟨p0, p1⟩ := profile_mem_Icc n (linkSq x)
  obtain ⟨q0, q1⟩ := profile_mem_Icc N (planeSq x)
  have hp2 : profile n (linkSq x) ^ 2 ≤ 1 := pow_le_one₀ p0 p1
  have hq2 : profile N (planeSq x) ^ 2 ≤ 1 := pow_le_one₀ q0 q1
  have hsn : 0 ≤ linkSq x := (level_pos n n).le.trans hmem.2.1
  have hpn : 0 ≤ planeSq x := (level_pos N N).le.trans hmem.2.2
  have hu : ∀ a, (u * frameDeriv a linkSq x) ^ 2 ≤ 4 * M ^ 2 * weight n (linkSq x) := fun a => by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (frameDeriv_linkSq hx a).2 (sq_nonneg u)).trans
      (by nlinarith [hM n hsn])
  have hv : ∀ a, (v * frameDeriv a planeSq x) ^ 2 ≤ 16 * M ^ 2 * weight N (planeSq x) :=
    fun a => by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (frameDeriv_planeSq_le hx a) (sq_nonneg v)).trans
        (by nlinarith [hM N hpn])
  have hall : ∀ a, c a ^ 2 ≤ 8 * M ^ 2 * weight n (linkSq x) +
      32 * M ^ 2 * weight N (planeSq x) := fun a => by
    rw [hc a]
    refine add_sq_le.trans ?_
    have e1 := mul_le_of_le_one_right (sq_nonneg (u * frameDeriv a linkSq x)) hq2
    have e2 := mul_le_of_le_one_left (sq_nonneg (v * frameDeriv a planeSq x)) hp2
    have e3 := hu a
    have e4 := hv a
    rw [mul_pow _ (profile N (planeSq x)), mul_pow (profile n (linkSq x))]
    linarith
  have hzero : c 0 ^ 2 ≤ 16 * M ^ 2 * weight N (planeSq x) := by
    have e : frameDeriv 0 linkSq x = 0 := by
      rw [(frameDeriv_linkSq hx 0).1, frameDeriv_hopfFn_zero, inner_zero_right, mul_zero]
    rw [hc 0, e, mul_zero, zero_mul, zero_add, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hp2).trans (hv 0)
  have hk : 4 * ((4 : ℝ) ^ n)⁻¹ ≤ hopfK x := by
    have h := hmem.2.1
    rw [linkSq, real_inner_self_eq_norm_sq, level, ← two_mul, mul_comm 2 n, pow_mul,
      ← inv_pow] at h
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h) (by norm_num)
  have hdiv : c 0 ^ 2 / hopfK x ≤ 4 * 4 ^ n * (M ^ 2 * weight N (planeSq x)) := by
    refine (div_le_div₀ (by positivity) hzero (by positivity) hk).trans (le_of_eq ?_)
    field_simp
    ring
  refine (energy_le (cutoffSupport_subset n hmem) c).trans ?_
  rw [Fin.sum_univ_three]
  have := mul_nonneg (sq_nonneg M) hw'
  nlinarith [hall 0, hall 1, hall 2, hdiv, mul_nonneg (sq_nonneg M) hw]

/-! ### Integrals -/

/-- The measure of the round sphere. -/
abbrev roundMeasure : Measure (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere

/-- The measure of the points of the sphere whose cone to the centre lies in a box. -/
theorem toSphere_le_of_box (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i)
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hS : MeasurableSet S)
    (h : ∀ p ∈ S, ∀ i, |(p : EuclideanSpace ℝ (Fin 4)) i| ≤ d i) :
    roundMeasure.real S ≤ 64 * ∏ i, d i := by
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' S : Set (EuclideanSpace ℝ (Fin 4))) ⊆
      WithLp.ofLp ⁻¹' Set.Icc (fun i => -d i) d := by
    rintro - ⟨r, hr, -, ⟨p, hp, rfl⟩, rfl⟩
    refine Set.mem_preimage.2 (Set.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩) <;>
      have e : |r * (p : EuclideanSpace ℝ (Fin 4)) i| ≤ d i := by
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans (h p hp i)
    · exact (abs_le.1 e).1
    · exact (abs_le.1 e).2
  have hle : roundMeasure S ≤ 4 * ∏ i, ENNReal.ofReal (2 * d i) := by
    rw [Measure.toSphere_apply' _ hS, finrank_euclideanSpace_fin]
    push_cast
    refine mul_le_mul_of_nonneg_left ((measure_mono hsub).trans ?_) (by norm_num)
    rw [(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, ← two_mul, le_refl]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg zero_le_two (hd i),
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)] at hle
  refine (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => mul_nonneg zero_le_two (hd i)))
    hle).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The sublevel sets of `s` on the sphere have volume linear in the level. -/
theorem measure_linkSq_lt {t : ℝ} (ht : 0 < t) :
    roundMeasure.real {p | linkSq (toQuaternion p) < t} ≤ 256 * t := by
  set S₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {p | ∀ i, |(p : EuclideanSpace ℝ (Fin 4)) i| ≤ ![√(2 * t), √(2 * t), 1, 1] i}
  set S₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {p | ∀ i, |(p : EuclideanSpace ℝ (Fin 4)) i| ≤ ![1, 1, √(2 * t), √(2 * t)] i}
  have hm : ∀ d : Fin 4 → ℝ, MeasurableSet
      {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∀ i, |(p : EuclideanSpace ℝ (Fin 4)) i| ≤ d i} := fun d => by
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).measurableSet
  have hsub : {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | linkSq (toQuaternion p) < t} ⊆
      S₁ ∪ S₂ := by
    intro p hp
    set x := toQuaternion (p : EuclideanSpace ℝ (Fin 4))
    have hx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)
    have h1 : Complex.normSq (coordOne x) * Complex.normSq (coordTwo x) < t := by
      rw [← Complex.normSq_mul, Complex.normSq_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hp
    have h2 := coord_sq_add hx
    rw [Complex.sq_norm, Complex.sq_norm] at h2
    have e1 : Complex.normSq (coordOne x) = (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
      rw [coordOne_apply, Complex.normSq_mk]
      simp only [x, toQuaternion]
      ring
    have e2 : Complex.normSq (coordTwo x) = (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
      rw [coordTwo_apply, Complex.normSq_mk]
      simp only [x, toQuaternion]
      ring
    rcases le_or_gt (Complex.normSq (coordOne x)) (1 / 2) with h | h
    · left
      intro i
      have hz : Complex.normSq (coordOne x) ≤ 2 * t := by
        nlinarith [Complex.normSq_nonneg (coordOne x)]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        first
        | exact Real.abs_le_sqrt (by nlinarith)
        | exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one
    · right
      intro i
      have hz : Complex.normSq (coordTwo x) ≤ 2 * t := by
        nlinarith [Complex.normSq_nonneg (coordTwo x)]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        first
        | exact Real.abs_le_sqrt (by nlinarith)
        | exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one
  refine (measureReal_mono hsub).trans ((measureReal_union_le S₁ S₂).trans ?_)
  have hs : √(2 * t) * √(2 * t) = 2 * t := Real.mul_self_sqrt (by linarith)
  refine (add_le_add
    (toSphere_le_of_box _ (fun i => by fin_cases i <;> simp) (hm _) fun p hp => hp)
    (toSphere_le_of_box _ (fun i => by fin_cases i <;> simp) (hm _) fun p hp => hp)).trans ?_
  simp only [Fin.prod_univ_four, Matrix.cons_val, mul_one, one_mul]
  linarith

/-- The sublevel sets of `σ` on the sphere have volume linear in the level. -/
theorem measure_planeSq_lt {t : ℝ} (ht : 0 < t) :
    roundMeasure.real {p | planeSq (toQuaternion p) < t} ≤ 64 * t := by
  refine (toSphere_le_of_box ![1, √t, 1, √t] (fun i => by fin_cases i <;> simp) ?_ ?_).trans ?_
  · exact (isOpen_lt (continuous_planeSq.comp
      (continuous_toQuaternion.comp continuous_subtype_val)) continuous_const).measurableSet
  · intro p hp i
    have h1 : (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 < t := by
      have e : planeSq (toQuaternion p) =
          (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
        rw [planeSq, inner_eq_components, inner_eq_components]
        simp only [re_imUnit, imUnit_coords, toQuaternion]
        ring
      exact e ▸ hp
    have hone : ∀ j, |(p : EuclideanSpace ℝ (Fin 4)) j| ≤ 1 := fun j => by
      exact (PiLp.norm_apply_le (p : EuclideanSpace ℝ (Fin 4)) j).trans_eq
        (mem_sphere_zero_iff_norm.1 p.2)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      first
      | exact hone _
      | exact Real.abs_le_sqrt (by nlinarith)
  · simp only [Fin.prod_univ_four, Matrix.cons_val, mul_one, one_mul,
      Real.mul_self_sqrt ht.le, le_refl]

/-- The weight of a function with linear sublevel volumes has integral `O(1 / n)`. -/
theorem integral_weight_le {ρ : ℍ[ℝ] → ℝ} (hρ : Continuous ρ) {K : ℝ}
    (h : ∀ t, 0 < t → roundMeasure.real {p | ρ (toQuaternion p) < t} ≤ K * t) (n : ℕ) :
    Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => weight n (ρ (toQuaternion p)))
        roundMeasure ∧
      ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, weight n (ρ (toQuaternion p)) ∂roundMeasure ≤
        4 * K / ((n : ℝ) + 1) := by
  classical
  set S : ℕ → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    fun j => {p | ρ (toQuaternion p) < 2 * level n j}
  have hS : ∀ j, MeasurableSet (S j) := fun j => (isOpen_lt
    (hρ.comp (continuous_toQuaternion.comp continuous_subtype_val)) continuous_const).measurableSet
  have e : (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => weight n (ρ (toQuaternion p))) =
      fun p => ((n : ℝ) + 1)⁻¹ ^ 2 *
        ∑ j ∈ Finset.range (n + 1), (S j).indicator (fun _ => 2 / level n j) p := by
    funext p
    simp [weight, S, Set.indicator_apply]
  have hi : ∀ j ∈ Finset.range (n + 1), Integrable
      ((S j).indicator fun _ => 2 / level n j) roundMeasure := fun j _ =>
    (integrable_const _).indicator (hS j)
  refine ⟨e ▸ (integrable_finsetSum _ hi).const_mul _, ?_⟩
  rw [e, integral_const_mul, integral_finsetSum _ hi]
  have hb : ∀ j ∈ Finset.range (n + 1),
      ∫ p, (S j).indicator (fun _ => 2 / level n j) p ∂roundMeasure ≤ 4 * K := fun j _ => by
    have hl := level_pos n j
    rw [integral_indicator_const _ (hS j), smul_eq_mul]
    calc roundMeasure.real (S j) * (2 / level n j) ≤ K * (2 * level n j) * (2 / level n j) :=
          mul_le_mul_of_nonneg_right (h _ (by positivity)) (by positivity)
      _ = 4 * K := by field_simp; norm_num
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (by positivity)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- **The cut-offs have small energy.** -/
theorem sphereIntegral_energy_cutoff_le : ∃ C, ∀ n : ℕ,
    sphereIntegral (fun x => energy (fun a => frameDeriv a (cutoff n) x) x) ≤
      C / ((n : ℝ) + 1) := by
  obtain ⟨M, hM⟩ := exists_energy_cutoff_le
  refine ⟨|M| * (4 * 256 + 4 * 64), fun n => ?_⟩
  have hf : Continuous hopfFn := contDiff_hopfFn.continuous (𝕜 := ℝ) (n := ∞)
  obtain ⟨i1, j1⟩ := integral_weight_le (ρ := linkSq) (hf.inner hf)
    (fun t ht => measure_linkSq_lt ht) n
  obtain ⟨i2, j2⟩ := integral_weight_le (ρ := planeSq) continuous_planeSq
    (fun t ht => measure_planeSq_lt ht) (planeIndex n)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun p => energy_nonneg _ _)
    ((i1.add (i2.const_mul ((4 : ℝ) ^ n))).const_mul |M|) (Eventually.of_forall fun p =>
      (hM n _ (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p))).trans
        (mul_le_mul_of_nonneg_right (le_abs_self M)
          (add_nonneg (weight_nonneg _ _)
            (mul_nonneg (by positivity) (weight_nonneg _ _)))))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 (i2.const_mul _), integral_const_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg M)
  rw [add_div]
  refine add_le_add j1 ((mul_le_mul_of_nonneg_left j2 (by positivity)).trans ?_)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((planeIndex n : ℕ) : ℝ) = ((n : ℝ) + 1) * 4 ^ n := by simp [planeIndex]
  rw [this]
  nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) n, n.cast_nonneg (α := ℝ)]

end GaugeAnalysis.HopfHessian
