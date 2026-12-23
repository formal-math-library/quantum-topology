/-
Solutions of linear systems of partial differential equations with smooth coefficients.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear systems of partial differential equations

A function on an open set of a finite-dimensional space whose derivative along each line is a
linear function of its value, with coefficients that are smooth in the point, is smooth.

## Main results

* `LaszloRoute.contDiffOn_of_linear_partials`: in coordinates.
* `LaszloRoute.contDiffOn_of_linear_lineDeriv`: on a finite-dimensional space.
-/

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace LaszloRoute

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : (Fin n → ℝ) → E}
  {D : Fin n → (Fin n → ℝ) → E} {x₀ x x' z : Fin n → ℝ} {r : ℝ}

/-- Changing one coordinate inside a ball. -/
theorem update_mem_ball {j : Fin n} {t : ℝ} (hz : z ∈ Metric.ball x₀ r)
    (ht : t ∈ Metric.ball (x₀ j) r) : update z j t ∈ Metric.ball x₀ r := by
  have hr : 0 < r := Metric.pos_of_mem_ball hz
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at hz ⊢
  intro i
  rcases eq_or_ne i j with rfl | h
  · simpa using ht
  · simpa [h] using hz i

/-- Replacing coordinates does not leave a ball. -/
theorem piecewise_mem_ball (hx : x ∈ Metric.ball x₀ r) (hx' : x' ∈ Metric.ball x₀ r)
    (s : Finset (Fin n)) : s.piecewise x x' ∈ Metric.ball x₀ r := by
  have hr : 0 < r := Metric.pos_of_mem_ball hx
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx hx' ⊢
  intro i
  by_cases h : i ∈ s
  · simpa [h] using hx i
  · simpa [h] using hx' i

/-- A partial derivative as the derivative in one coordinate. -/
theorem hasDerivAt_update {j : Fin n} {t : ℝ} {a : E}
    (h : HasLineDerivAt ℝ y a (update z j t) (Pi.single j 1)) :
    HasDerivAt (fun τ => y (update z j τ)) a t := by
  have h1 : (fun τ : ℝ => y (update z j t + τ • Pi.single j 1)) = fun τ => y (update z j (t + τ)) :=
    funext fun τ => congrArg y <| by
      ext i
      rcases eq_or_ne i j with rfl | hi
      · simp
      · simp [hi]
  rw [HasLineDerivAt, h1, ← sub_self t] at h
  simpa using h.comp_sub_const t t

/-- **A first order estimate**: on a ball where the partial derivatives are near the vectors `L`. -/
theorem norm_piecewise_sub_le {L : Fin n → E} {ε : ℝ}
    (hD : ∀ j, ∀ z ∈ Metric.ball x₀ r, HasLineDerivAt ℝ y (D j z) z (Pi.single j 1))
    (hL : ∀ j, ∀ z ∈ Metric.ball x₀ r, ‖D j z - L j‖ ≤ ε) (hx : x ∈ Metric.ball x₀ r)
    (hx' : x' ∈ Metric.ball x₀ r) (s : Finset (Fin n)) :
    ‖y (s.piecewise x x') - y x' - ∑ j ∈ s, (x j - x' j) • L j‖ ≤ ε * ∑ j ∈ s, |x j - x' j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    set z := s.piecewise x x'
    have hz : z ∈ Metric.ball x₀ r := piecewise_mem_ball hx hx' s
    have hzj : z j = x' j := Finset.piecewise_eq_of_notMem _ _ _ hj
    have hr : 0 < r := Metric.pos_of_mem_ball hx
    have h1 : ∀ t ∈ Metric.ball (x₀ j) r, HasDerivWithinAt
        (fun τ => y (update z j τ) - τ • L j) (D j (update z j t) - L j) (Metric.ball (x₀ j) r) t :=
      fun t ht => by
        have h2 := (hasDerivAt_update (hD j _ (update_mem_ball hz ht))).fun_sub
          ((hasDerivAt_id t).smul_const (L j))
        simpa using h2.hasDerivWithinAt
    have h3 := (convex_ball (x₀ j) r).norm_image_sub_le_of_norm_hasDerivWithin_le h1
      (fun t ht => hL j _ (update_mem_ball hz ht)) ((dist_pi_lt_iff hr).1 hx' j)
      ((dist_pi_lt_iff hr).1 hx j)
    rw [← hzj, update_eq_self, hzj] at h3
    rw [Finset.piecewise_insert, Finset.sum_insert hj, Finset.sum_insert hj, mul_add]
    refine le_trans ?_ (add_le_add h3 ih)
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    rw [sub_smul]
    abel

/-- **A solution of a linear system is bounded** next to each point. -/
theorem norm_piecewise_le {C : ℝ}
    (hD : ∀ j, ∀ z ∈ Metric.ball x₀ r, HasLineDerivAt ℝ y (D j z) z (Pi.single j 1))
    (hC : ∀ j, ∀ z ∈ Metric.ball x₀ r, ‖D j z‖ ≤ C * ‖y z‖)
    (hx : x ∈ Metric.ball x₀ r) (hx' : x' ∈ Metric.ball x₀ r) (s : Finset (Fin n)) :
    ‖y (s.piecewise x x')‖ ≤ ‖y x'‖ * Real.exp (2 * r * C) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    set z := s.piecewise x x'
    have hz : z ∈ Metric.ball x₀ r := piecewise_mem_ball hx hx' s
    have hzj : z j = x' j := Finset.piecewise_eq_of_notMem _ _ _ hj
    have hr : 0 < r := Metric.pos_of_mem_ball hx
    have hxj := (dist_pi_lt_iff hr).1 hx j
    have hxj' := (dist_pi_lt_iff hr).1 hx' j
    have hd : |x j - x' j| ≤ 2 * r := by
      rw [← Real.dist_eq]
      linarith [dist_triangle_right (x j) (x' j) (x₀ j)]
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x' j + t * (x j - x' j) ∈ Metric.ball (x₀ j) r :=
      fun t ht => (convex_ball (x₀ j) r).add_smul_sub_mem hxj' hxj ht
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => y (update z j (x' j + τ * (x j - x' j))))
        ((x j - x' j) • D j (update z j (x' j + t * (x j - x' j)))) t := fun t ht => by
      have h2 := (hasDerivAt_update (hD j _ (update_mem_ball hz (hmem t ht)))).scomp t
        (((hasDerivAt_id t).mul_const (x j - x' j)).const_add (x' j))
      simpa [Function.comp_def] using h2
    have h3 := norm_le_gronwallBound_of_norm_deriv_right_le (K := 2 * r * C) (ε := 0) (a := 0)
      (b := 1) (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) le_rfl (fun t ht => by
        rw [norm_smul, Real.norm_eq_abs, add_zero, mul_assoc]
        exact mul_le_mul hd (hC j _ (update_mem_ball hz (hmem t (Ico_subset_Icc_self ht))))
          (norm_nonneg _) (by positivity)) 1 (right_mem_Icc.2 zero_le_one)
    rw [gronwallBound_ε0, zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, mul_one, ← hzj,
      update_eq_self] at h3
    rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hj, pow_succ, ← mul_assoc]
    exact h3.trans (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _))

/-- Continuous partial derivatives give the derivative. -/
theorem hasFDerivAt_of_partials {J : Set (Fin n → ℝ)} (hJ : IsOpen J)
    (hD : ∀ j, ∀ z ∈ J, HasLineDerivAt ℝ y (D j z) z (Pi.single j 1))
    (hc : ∀ j, ContinuousOn (D j) J) (hz : z ∈ J) :
    HasFDerivAt y (∑ j, (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (D j z))
      z := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ x in 𝓝 z, x ∈ J ∧ ∀ j, ‖D j x - D j z‖ ≤ ε / (n + 1) := by
    refine Eventually.and (hJ.mem_nhds hz) (eventually_all.2 fun j => ?_)
    exact (tendsto_iff_norm_sub_tendsto_zero.1
      ((hc j).continuousAt (hJ.mem_nhds hz))).eventually_le_const (by positivity)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx
  have h2 := norm_piecewise_sub_le (fun j x hx => hD j x (h x hx).1) (fun j x hx => (h x hx).2 j) hx
    (Metric.mem_ball_self hr) Finset.univ
  rw [Finset.piecewise_univ] at h2
  have h3 : ∑ j, |x j - z j| ≤ (n + 1) * ‖x - z‖ := by
    refine (Finset.sum_le_card_nsmul _ _ ‖x - z‖ fun j _ => ?_).trans ?_
    · exact norm_le_pi_norm (x - z) j
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
      linarith
  refine le_trans (le_of_eq (congrArg norm ?_)) (h2.trans ?_)
  · simp
  · calc ε / (n + 1) * ∑ j, |x j - z j| ≤ ε / (n + 1) * ((n + 1) * ‖x - z‖) := by gcongr
      _ = ε * ‖x - z‖ := by field_simp

/-- **Solutions of linear systems are smooth.** -/
theorem contDiffOn_of_linear_partials {J : Set (Fin n → ℝ)} (hJ : IsOpen J)
    {A : Fin n → (Fin n → ℝ) → E →L[ℝ] E} (hA : ∀ j, ContDiffOn ℝ ∞ (A j) J)
    (hy : ∀ j, ∀ z ∈ J, HasLineDerivAt ℝ y (A j z (y z)) z (Pi.single j 1)) :
    ContDiffOn ℝ ∞ y J := by
  have hcont : ContinuousOn y J := fun z hz => by
    have h1 : ∀ᶠ x in 𝓝 z, x ∈ J ∧ ∀ j, ‖A j x‖ ≤ ∑ j, ‖A j z‖ + 1 := by
      refine Eventually.and (hJ.mem_nhds hz) (eventually_all.2 fun j => ?_)
      have h2 := ((hA j).continuousOn.continuousAt (hJ.mem_nhds hz)).norm
      refine h2.eventually_le_const ?_
      linarith [Finset.single_le_sum (fun j _ => norm_nonneg (A j z)) (Finset.mem_univ j)]
    set C := ∑ j, ‖A j z‖ + 1
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have hz' := Metric.mem_ball_self (x := z) hr
    have hy' : ∀ j, ∀ x ∈ Metric.ball z r, HasLineDerivAt ℝ y (A j x (y x)) x (Pi.single j 1) :=
      fun j x hx => hy j x (h x hx).1
    have hAy : ∀ j, ∀ x ∈ Metric.ball z r, ‖A j x (y x)‖ ≤ C * ‖y x‖ := fun j x hx =>
      (A j x).le_of_opNorm_le ((h x hx).2 j) _
    have hb : ∀ x ∈ Metric.ball z r, ‖y x‖ ≤ ‖y z‖ * Real.exp (2 * r * C) ^ n := fun x hx => by
      simpa using norm_piecewise_le hy' hAy hx hz' Finset.univ
    set B := ‖y z‖ * Real.exp (2 * r * C) ^ n
    refine ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) (g := fun x =>
      C * B * ∑ j, |x j - z j|) ?_ ?_
    · filter_upwards [Metric.ball_mem_nhds z hr] with x hx
      simpa using norm_piecewise_sub_le (L := 0) hy' (fun j x hx => by
        rw [Pi.zero_apply, sub_zero]
        exact (hAy j x hx).trans (mul_le_mul_of_nonneg_left (hb x hx) (by positivity))) hx hz'
          Finset.univ
    · have h2 : Continuous fun x : Fin n → ℝ => C * B * ∑ j, |x j - z j| := by fun_prop
      exact h2.tendsto' _ _ (by simp)
  have hd : ∀ z ∈ J, HasFDerivAt y (∑ j, (ContinuousLinearMap.proj j :
      (Fin n → ℝ) →L[ℝ] ℝ).smulRight (A j z (y z))) z := fun z hz =>
    hasFDerivAt_of_partials hJ hy (fun j => (hA j).continuousOn.clm_apply hcont) hz
  refine contDiffOn_infty.2 fun m => ?_
  induction m with
  | zero => exact contDiffOn_zero.2 hcont
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hJ]
    refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    refine ContDiffOn.congr (ContDiffOn.sum fun j _ => ?_) fun z hz => (hd z hz).fderiv
    exact contDiffOn_const.smulRight (((hA j).of_le (by exact_mod_cast le_top)).clm_apply ih)

/-- **Solutions of linear systems are smooth**, on a finite-dimensional space. -/
theorem contDiffOn_of_linear_lineDeriv {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {J : Set T} (hJ : IsOpen J) {A : T → T → E →L[ℝ] E}
    (hA : ∀ v, ContDiffOn ℝ ∞ (A v) J) {y : T → E}
    (hy : ∀ v, ∀ t ∈ J, HasLineDerivAt ℝ y (A v t (y t)) t v) : ContDiffOn ℝ ∞ y J := by
  let e : T ≃L[ℝ] (Fin (Module.finrank ℝ T) → ℝ) := (Module.finBasis ℝ T).equivFunL
  have h1 : ContDiffOn ℝ ∞ (fun z => y (e.symm z)) (e.symm ⁻¹' J) :=
    contDiffOn_of_linear_partials (hJ.preimage e.symm.continuous)
      (A := fun j z => A (e.symm (Pi.single j 1)) (e.symm z))
      (fun j => (hA _).comp e.symm.contDiff.contDiffOn fun z hz => hz) fun j z hz => by
        have h2 := hy (e.symm (Pi.single j 1)) _ hz
        simpa only [HasLineDerivAt, map_add, map_smul] using h2
  simpa [Function.comp_def] using h1.comp e.contDiff.contDiffOn fun t ht => by simpa using ht

end LaszloRoute

end
