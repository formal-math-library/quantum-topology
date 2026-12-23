/-
Gradients of functions which vanish to the fourth order.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Derivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Functions which vanish to the fourth order

A function of pairs that is bounded by the square of a smooth function without negative values
vanishes to the fourth order at the zeros of the latter.  Its gradient vanishes there to the second
order.

## Main results

* `FurtherProofs.MonopoleKnot.eq_zero_of_isGradientOf`: the gradient and its derivative are zero.
* `FurtherProofs.MonopoleKnot.fieldDerivative_eq_zero_of_isGradientOf`: so is the second one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Line

variable {f f' φ : ℝ → ℝ} {b C M : ℝ}

/-- A function with a zero of order two is bounded by a parabola. -/
private theorem eventually_le_sq (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0) (h1 : f' 0 = 0)
    (h2 : HasDerivAt f' b 0) (hb : b < 2 * M) : ∀ᶠ t in 𝓝 0, f t ≤ M * t ^ 2 := by
  have h3 : ∀ t, HasDerivAt (fun t => M * t ^ 2 - f t) (M * (2 * t) - f' t) t := fun t => by
    simpa using ((hasDerivAt_pow 2 t).const_mul M).fun_sub (hf t)
  have h4 : deriv (fun t => M * t ^ 2 - f t) = fun t => M * (2 * t) - f' t :=
    funext fun t => (h3 t).deriv
  have h5 : HasDerivAt (fun t => M * (2 * t) - f' t) (M * 2 - b) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul M).fun_sub h2
  have h6 : IsLocalMin (fun t => M * t ^ 2 - f t) 0 := by
    refine isLocalMin_of_deriv_deriv_pos ?_ ?_ (h3 0).continuousAt
    · rw [h4, h5.deriv]
      linarith
    · simp [h4, h1]
  filter_upwards [h6] with t ht
  rw [h0] at ht
  linarith

/-- A function which vanishes to the fourth order has no positive second derivative. -/
private theorem nonpos_of_abs_le (hf : ∀ t, HasDerivAt f (f' t) t) (h2 : HasDerivAt f' b 0)
    (h : ∀ᶠ t in 𝓝 0, |f t| ≤ C * t ^ 4) : f' 0 = 0 ∧ b ≤ 0 := by
  have h0 : f 0 = 0 := by simpa using h.self_of_nhds
  have h1 : f' 0 = 0 := by
    have h3 : HasDerivAt (fun t => C * t ^ 4 - f t) (-f' 0) 0 := by
      simpa using ((hasDerivAt_pow 4 (0 : ℝ)).const_mul C).fun_sub (hf 0)
    refine neg_eq_zero.1 (IsLocalMin.hasDerivAt_eq_zero ?_ h3)
    filter_upwards [h] with t ht
    simpa [h0] using (le_abs_self _).trans ht
  refine ⟨h1, le_of_not_gt fun hb => ?_⟩
  have h3 := eventually_le_sq (f := fun t => -f t) (f' := fun t => -f' t) (b := -b) (M := -(b / 4))
    (fun t => (hf t).neg) (by simpa using h0) (by simpa using h1) h2.neg (by linarith)
  have h4 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), b / 4 ≤ C * t ^ 2 := by
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds, h.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h3 h h5
    have h6 : 0 < t ^ 2 := sq_pos_of_ne_zero h5
    have h7 := (le_abs_self _).trans h
    refine le_of_mul_le_mul_right ?_ h6
    nlinarith
  have h5 : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[≠] 0) (𝓝 (C * 0 ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h6 := ge_of_tendsto h5 h4
  simp at h6
  linarith

/-- The third derivative of a function which vanishes to the fourth order. -/
private theorem eq_zero_of_hasDerivAt {f'' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t) (h3 : HasDerivAt f'' b 0) (h1 : f' 0 = 0) (h2 : f'' 0 = 0)
    (h : ∀ᶠ t in 𝓝 0, |f t| ≤ C * t ^ 4) : b = 0 := by
  have key {f f' : ℝ → ℝ} {n : ℕ} (hf : ∀ t, HasDerivAt f (f' t) t)
      (hf' : f' =o[𝓝 0] fun t => t ^ n) (h0 : f 0 = 0) : f =o[𝓝 0] fun t => t ^ (n + 1) := by
    simpa [h0] using Convex.isLittleO_pow_succ_real convex_univ (mem_univ (0 : ℝ)) (n := n)
      (fun t _ => (hf t).hasDerivWithinAt) (by simpa using hf')
  have h0 : f 0 = 0 := by simpa using h.self_of_nhds
  have h4 : (fun t => f'' t - b * t) =o[𝓝 0] fun t => t ^ 1 := by
    simpa [h2, mul_comm] using h3.isLittleO
  have h5 := key (f := fun t => f' t - b * (t ^ 2 / 2)) (fun t =>
    ((hf' t).sub (((hasDerivAt_pow 2 t).div_const 2).const_mul b)).congr_deriv (by simp)) h4
      (by simp [h1])
  have h6 := key (f := fun t => f t - b * (t ^ 3 / 6)) (fun t =>
    ((hf t).sub (((hasDerivAt_pow 3 t).div_const 6).const_mul b)).congr_deriv (by
      push_cast
      ring)) h5 (by simp [h0])
  have h7 : f =o[𝓝 0] fun t => t ^ 3 :=
    (Asymptotics.IsBigO.of_bound C (g := fun t => t ^ 4) (by
      simpa [Even.pow_abs (by decide : Even 4)] using h)).trans_isLittleO
        (Asymptotics.isLittleO_pow_pow (by norm_num))
  have h8 := h7.sub h6
  simp only [sub_sub_cancel] at h8
  by_contra hb
  have h9 : (fun t : ℝ => t ^ 3) =o[𝓝 0] fun t => t ^ 3 :=
    ((h8.const_mul_left (6 / b)).congr_left fun t => by field_simp)
  obtain ⟨t, ht, ht0⟩ := (((h9.def (c := 1 / 2) (by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have h10 : 0 < ‖t ^ 3‖ := norm_pos_iff.2 (pow_ne_zero 3 ht0)
  linarith

/-- A function bounded by the square of one without negative values. -/
private theorem eventually_abs_le (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ φ t) (hφ0 : φ 0 = 0)
    (hC : ∀ t, |f t| ≤ C * φ t ^ 2) : ∃ M, ∀ᶠ t in 𝓝 0, |f t| ≤ M * t ^ 4 := by
  have hφ1 : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφ.differentiable (by simp) t).hasDerivAt
  have hφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
    ((contDiff_infty_iff_deriv.1 hφ).2.differentiable (by simp) 0).hasDerivAt
  have h3 := eventually_le_sq hφ1 hφ0 (IsLocalMin.hasDerivAt_eq_zero
    (.of_forall fun t => hφ0.trans_le (h0 t)) (hφ1 0)) hφ2
      (show _ < 2 * ((deriv (deriv φ) 0 + 1) / 2) by linarith)
  refine ⟨|C| * ((deriv (deriv φ) 0 + 1) / 2) ^ 2, ?_⟩
  filter_upwards [h3] with t ht
  refine (hC t).trans ((mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (h0 t) ht 2)
    (sq_nonneg _) (abs_nonneg C)).trans_eq (by ring))

/-- A function bounded by the square of one without negative values has no derivatives of order one
and two. -/
private theorem eq_zero_of_abs_le (hf : ∀ t, HasDerivAt f (f' t) t) (h2 : HasDerivAt f' b 0)
    (h : ∀ᶠ t in 𝓝 0, |f t| ≤ C * t ^ 4) : f' 0 = 0 ∧ b = 0 := by
  obtain ⟨h5, h6⟩ := nonpos_of_abs_le hf h2 h
  have h7 := (nonpos_of_abs_le (f := fun t => -f t) (f' := fun t => -f' t) (b := -b)
    (fun t => (hf t).neg) h2.neg (by simpa using h)).2
  exact ⟨h5, le_antisymm h6 (by linarith)⟩

end Line

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

section Gradient

variable {F H : MonopoleFloer.Field Y → ℝ} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsSmoothMap q) (hF : IsGradientOf e F q)
  (hH : ∀ z : ℝ × ℝ → MonopoleFloer.Field Y, IsSmoothFamily z → ContDiff ℝ ∞ fun p => H (z p))
  (h0 : ∀ x, IsSmoothField x → 0 ≤ H x)
  (hC : ∃ C : ℝ, ∀ x, IsSmoothField x → |F x| ≤ C * H x ^ 2) {x : MonopoleFloer.Field Y}
  (hx : IsSmoothField x) (hx0 : H x = 0)

include hH h0 hC hx hx0 in
omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] he in
/-- Such a function vanishes to the fourth order along each line. -/
private theorem eventually_abs_line_le {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝 0, |F (x + t • h)| ≤ M * t ^ 4 := by
  obtain ⟨C, hC⟩ := hC
  have h1 : ContDiff ℝ ∞ fun t : ℝ => H (x + t • h) :=
    (hH _ (isSmoothFamily_comp (isSmoothFamily_add_smul hx hh) contDiff_fst)).comp
      (f := fun t : ℝ => (t, (0 : ℝ))) (contDiff_id.prodMk contDiff_const)
  exact eventually_abs_le h1 (fun t => h0 _ (isSmoothField_add_smul hx hh t)) (by simpa using hx0)
    fun t => hC _ (isSmoothField_add_smul hx hh t)

include hq hF hH h0 hC hx hx0

/-- **Gradients of functions which vanish to the fourth order** vanish to the second order. -/
theorem eq_zero_of_isGradientOf :
    q x = 0 ∧ ∀ h, IsSmoothField h → fieldDerivative q ![h] x = 0 := by
  have hqx : IsSmoothField (q x) :=
    isSmoothField_of_family (P := ℝ) (hq.isSmoothFamily (isSmoothFamily_const hx))
  have key : ∀ h, IsSmoothField h → fieldInner e (q x) h = 0 ∧
      fieldInner e (fieldDerivative q ![h] x) h = 0 := fun h hh => by
    obtain ⟨M, hM⟩ := eventually_abs_line_le hH h0 hC hx hx0 hh
    simpa using eq_zero_of_abs_le (fun t => hF.hasDerivAt_line hx hh t)
      (hasDerivAt_fieldInner he hq hx hh hh) hM
  refine ⟨eq_zero_of_fieldInner_self he hqx (key _ hqx).1, fun h hh => ?_⟩
  have hD := isSmoothField_fieldDerivative hq hx hh
  set k := fieldDerivative q ![h] x with hk
  have hDk := isSmoothField_fieldDerivative hq hx hD
  have hhk : IsSmoothField (h + k) := ⟨hh.1.add hD.1, hh.2.add hD.2⟩
  have h1 := (key _ hhk).2
  rw [hq.fieldDerivative_add hx hh hD, fieldInner_add_left he hD hDk hhk, fieldInner_comm,
    fieldInner_comm _ (h + k), fieldInner_add_left he hh hD hD, fieldInner_add_left he hh hD hDk,
    fieldInner_comm h k, fieldInner_comm h, fieldInner_comm k (fieldDerivative q ![k] x),
    (key h hh).2, (key k hD).2, ← hF.fieldInner_fieldDerivative he hq hx hh hD] at h1
  exact eq_zero_of_fieldInner_self he hD (by linarith)

/-- **The second derivatives of the gradient** of a function which vanishes to the fourth order. -/
theorem fieldDerivative_eq_zero_of_isGradientOf {m : ℕ} (hm : m ≤ 2)
    {hs : Fin m → MonopoleFloer.Field Y} (hhs : ∀ i, IsSmoothField (hs i)) :
    fieldDerivative q hs x = 0 := by
  obtain ⟨hq0, hq1⟩ := eq_zero_of_isGradientOf he hq hF hH h0 hC hx hx0
  -- the third derivative of the function
  let S (h k l : MonopoleFloer.Field Y) : ℝ := fieldInner e (fieldDerivative q ![h, k] x) l
  have hadd {h k : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hk : IsSmoothField k) :
      IsSmoothField (h + k) := ⟨hh.1.add hk.1, hh.2.add hk.2⟩
  have hq' {k : MonopoleFloer.Field Y} (hk : IsSmoothField k) :
      IsSmoothMap fun x => fieldDerivative q ![k] x :=
    hq.fieldDerivative fun i => by simpa using hk
  have hS1 {h k l : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hk : IsSmoothField k)
      (hl : IsSmoothField l) : S h k l = S l k h :=
    hF.fieldInner_fieldDerivative_cons he hq (h := ![k]) (fun i => by simpa using hk) hx hh hl
  have hS2 {h k l : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hk : IsSmoothField k) :
      S h k l = S k h l := congrArg (fieldInner e · l) (hq.fieldDerivative_comm hx hk hh)
  have hS3 {h h' k l : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hh' : IsSmoothField h')
      (hk : IsSmoothField k) (hl : IsSmoothField l) : S (h + h') k l = S h k l + S h' k l :=
    (congrArg (fieldInner e · l) ((hq' hk).fieldDerivative_add hx hh hh')).trans
      (fieldInner_add_left he (isSmoothField_fieldDerivative (hq' hk) hx hh)
        (isSmoothField_fieldDerivative (hq' hk) hx hh') hl)
  have hS4 {h k k' l : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hk : IsSmoothField k)
      (hk' : IsSmoothField k') (hl : IsSmoothField l) : S h (k + k') l = S h k l + S h k' l := by
    rw [hS2 hh (hadd hk hk'), hS3 hk hk' hh hl, hS2 hk hh, hS2 hk' hh]
  have hS5 {h k l l' : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hk : IsSmoothField k)
      (hl : IsSmoothField l) (hl' : IsSmoothField l') : S h k (l + l') = S h k l + S h k l' := by
    rw [hS1 hh hk (hadd hl hl'), hS3 hl hl' hk hh, hS1 hl hk hh, hS1 hl' hk hh]
  have h3 {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) : S h h h = 0 := by
    obtain ⟨M, hM⟩ := eventually_abs_line_le hH h0 hC hx hx0 hh
    refine eq_zero_of_hasDerivAt (fun t => hF.hasDerivAt_line hx hh t)
      (f'' := fun t => fieldInner e (fieldDerivative q ![h] (x + t • h)) h) (fun t => ?_)
      (hasDerivAt_fieldInner he (hq' hh) hx hh hh) ?_ ?_ hM
    · have h4 := hasDerivAt_fieldInner he hq (isSmoothField_add_smul hx hh t) hh hh
      rw [← sub_self t] at h4
      refine (h4.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [add_assoc, ← add_smul]
    · simp [hq0, fieldInner]
    · simp [hq1 h hh, fieldInner]
  have h4 {h k : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hk : IsSmoothField k) :
      S h h k + S h k k = 0 := by
    have h5 := h3 (hadd hh hk)
    rw [hS3 hh hk (hadd hh hk) (hadd hh hk), hS4 hh hh hk (hadd hh hk), hS4 hk hh hk (hadd hh hk),
      hS5 hh hh hh hk, hS5 hh hk hh hk, hS5 hk hh hh hk, hS5 hk hk hh hk, h3 hh, h3 hk] at h5
    linarith [hS1 hk hh hh, hS2 (l := h) hh hk, hS1 hk hk hh, hS2 (l := k) hk hh]
  have h5 {h k l : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hk : IsSmoothField k)
      (hl : IsSmoothField l) : S h k l = 0 := by
    have h6 := h4 hh (hadd hk hl)
    rw [hS5 hh hh hk hl, hS4 hh hk hl (hadd hk hl), hS5 hh hk hk hl, hS5 hh hl hk hl] at h6
    have h7 : S h l k = S h k l := by rw [hS2 hh hl, hS1 hl hh hk, hS2 hk hh]
    linarith [h4 hh hk, h4 hh hl]
  have h6 {h k : MonopoleFloer.Field Y} (hh : IsSmoothField h) (hk : IsSmoothField k) :
      fieldDerivative q ![h, k] x = 0 :=
    eq_zero_of_fieldInner_self he (isSmoothField_fieldDerivative (hq' hk) hx hh)
      (h5 hh hk (isSmoothField_fieldDerivative (hq' hk) hx hh))
  interval_cases m
  · exact hq0
  · exact (congrArg (fieldDerivative q · x) (List.ofFn_inj.1 rfl)).trans (hq1 (hs 0) (hhs 0))
  · exact (congrArg (fieldDerivative q · x) (List.ofFn_inj.1 rfl)).trans (h6 (hhs 0) (hhs 1))

end Gradient

end FurtherProofs.MonopoleKnot
