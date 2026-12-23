/-
Weak solutions with a term of order zero are smooth where the right hand side is.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.Interpolation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local regularity of weak solutions

Let `T` be a solvable operator and `K` a path of operators of order zero.  A continuous weak
solution of `x' - T x + K x = f` is a smooth path of vectors if `f` is one.  No bounds in time are
needed: in the eigenbasis of `T`, a solution which is cut off in time gains an order in the mean.

## Main results

* `FurtherProofs.InstantonKnot.IsOrderZero.exists_norm_embed_le`: terms of order zero are bounded
  in every order.
* `FurtherProofs.InstantonKnot.IsOrderZero.exists_lift_norm_le`: weak solutions have every order.
* `FurtherProofs.InstantonKnot.IsOrderZero.exists_contDiff`: weak solutions are smooth.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction ENNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- A solution of a scalar equation that vanishes at two times is bounded by the right hand side. -/
private theorem sq_le_of_hasDerivAt {m a b : ℝ} (hab : a ≤ b) {y g : ℝ → ℝ} (hg : Continuous g)
    (hy : ∀ t, HasDerivAt y (m * y t + g t) t) (ha : y a = 0) (hb : y b = 0) :
    m ^ 2 * ∫ t in a..b, y t ^ 2 ≤ ∫ t in a..b, g t ^ 2 ∧
      ∀ t ∈ Icc a b, |m| * y t ^ 2 ≤ ∫ t in a..b, g t ^ 2 := by
  have hc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hi {f : ℝ → ℝ} (hf : Continuous f) (r s : ℝ) : IntervalIntegrable f volume r s :=
    hf.intervalIntegrable r s
  have h1 (r s : ℝ) : ∫ t in r..s, 2 * m * y t * (m * y t + g t) = m * y s ^ 2 - m * y r ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => m * y t ^ 2) (fun t _ =>
      (((hy t).pow 2).const_mul m).congr_deriv (by ring)) (hi (by fun_prop) r s)
  -- the derivative of `m y ^ 2` is bounded below
  have h2 {r s : ℝ} (h : r ≤ s) : (m ^ 2 * ∫ t in r..s, y t ^ 2) - ∫ t in r..s, g t ^ 2 ≤
      m * y s ^ 2 - m * y r ^ 2 := by
    rw [← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hi (by fun_prop) r s) (hi (by fun_prop) r s)]
    refine intervalIntegral.integral_mono_on h (hi (by fun_prop) r s) (hi (by fun_prop) r s)
      fun t _ => ?_
    nlinarith [sq_nonneg (m * y t + g t)]
  have h0 {r s : ℝ} (h : r ≤ s) : 0 ≤ m ^ 2 * ∫ t in r..s, y t ^ 2 :=
    mul_nonneg (sq_nonneg m) (intervalIntegral.integral_nonneg h fun t _ => sq_nonneg _)
  refine ⟨by simpa [ha, hb] using h2 hab, fun t ht => ?_⟩
  have h3 {r s : ℝ} (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) :
      ∫ t in r..s, g t ^ 2 ≤ ∫ t in a..b, g t ^ 2 :=
    intervalIntegral.integral_mono_interval hr hrs hs (ae_of_all _ fun t => sq_nonneg _)
      (hi (by fun_prop) a b)
  have h4 := h2 ht.1
  have h5 := h2 ht.2
  rw [ha] at h4
  rw [hb] at h5
  rcases abs_choice m with hm | hm <;> rw [hm]
  · linarith [h0 ht.2, h3 ht.1 ht.2 le_rfl]
  · linarith [h0 ht.1, h3 le_rfl ht.1 ht.2]

section Order

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {m : ι → ℝ}

/-- The square of the size of order `n` in the coefficients of a basis. -/
private def orderSq (b : HilbertBasis ι ℝ H) (m : ι → ℝ) (n : ℕ) (v : H) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal ((m k ^ n * ⟪b k, v⟫) ^ 2)

private theorem orderSq_smul (n : ℕ) (c : ℝ) (v : H) :
    orderSq b m n (c • v) = ENNReal.ofReal (c ^ 2) * orderSq b m n v := by
  rw [orderSq, orderSq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c), inner_smul_right]
  ring_nf

private theorem orderSq_add_le (n : ℕ) (v w : H) :
    orderSq b m n (v + w) ≤ 2 * (orderSq b m n v + orderSq b m n w) := by
  rw [orderSq, orderSq, orderSq, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), inner_add_right]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (m k ^ n * ⟪b k, v⟫ - m k ^ n * ⟪b k, w⟫)]

/-- The order zero. -/
private theorem orderSq_zero (v : H) : orderSq b m 0 v = ENNReal.ofReal (‖v‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => ?_) h.summable]
  · exact tsum_congr fun k => by rw [pow_zero, one_mul, real_inner_comm, sq]
  · rw [real_inner_comm]
    exact mul_self_nonneg _

/-- Vectors of finite size are lifted to the order. -/
private theorem exists_lift_of_orderSq_ne_top [CompleteSpace H] (n : ℕ) {v : H}
    (hv : orderSq b m n v ≠ ⊤) : ∃ u : H, ∀ k, ⟪b k, u⟫ = m k ^ n * ⟪b k, v⟫ := by
  have h1 : Memℓp (fun k => m k ^ n * ⟪b k, v⟫) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
    exact (ENNReal.summable_toReal hv).congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨b.repr.symm ⟨_, h1⟩, fun k => ?_⟩
  rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem measurable_orderSq [Countable ι] (n : ℕ) {y : ℝ → H} (hy : Continuous y) :
    Measurable fun t => orderSq b m n (y t) := by
  exact Measurable.tsum fun k => (Continuous.measurable (by fun_prop)).ennreal_ofReal

private theorem lintegral_orderSq_add_lt [Countable ι] {n : ℕ} {r s : ℝ} {y z : ℝ → H}
    (hy : Continuous y) (h : ∫⁻ t in Icc r s, orderSq b m n (y t) < ⊤)
    (h' : ∫⁻ t in Icc r s, orderSq b m n (z t) < ⊤) :
    ∫⁻ t in Icc r s, orderSq b m n (y t + z t) < ⊤ := by
  refine (lintegral_mono fun t => orderSq_add_le n (y t) (z t)).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left (measurable_orderSq n hy)]
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨h, h'⟩)

private theorem lintegral_orderSq_smul_lt {n : ℕ} {r s : ℝ} {y : ℝ → H} {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (h : ∫⁻ t in Icc r s, orderSq b m n (y t) < ⊤) :
    ∫⁻ t in Icc r s, orderSq b m n (ρ t • y t) < ⊤ := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hρ.continuousOn (s := Icc r s))
  refine (setLIntegral_mono' (g := fun t => ENNReal.ofReal (D ^ 2) * orderSq b m n (y t))
    measurableSet_Icc fun t ht => ?_).trans_lt ?_
  · rw [orderSq_smul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sq_le_sq' (neg_le_of_abs_le (hD t ht))
      (le_of_abs_le (hD t ht)))) _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- **Gain of orders.**  A solution that vanishes at two times has one order more than the right
hand side in the mean, and the same order at each time. -/
private theorem lintegral_orderSq_le [Countable ι] (n : ℕ) {r s C : ℝ} (hrs : r ≤ s)
    (hm : ∀ k, 1 ≤ C * |m k|) {y g : ℝ → H} (hy : Continuous y) (hg : Continuous g)
    (h : ∀ k t, HasDerivAt (fun t => ⟪b k, y t⟫) (m k * ⟪b k, y t⟫ + ⟪b k, g t⟫) t)
    (hr : y r = 0) (hs : y s = 0) :
    ∫⁻ t in Icc r s, orderSq b m (n + 1) (y t) ≤ ∫⁻ t in Icc r s, orderSq b m n (g t) ∧
      ∀ t ∈ Icc r s, orderSq b m n (y t) ≤
        ENNReal.ofReal C * ∫⁻ t in Icc r s, orderSq b m n (g t) := by
  have hmeas {f : ℝ → ℝ} (hf : Continuous f) :
      AEMeasurable (fun t => ENNReal.ofReal (f t)) (volume.restrict (Icc r s)) :=
    hf.measurable.ennreal_ofReal.aemeasurable
  have hint {f : ℝ → ℝ} (hf : Continuous f) :
      ∫⁻ t in Icc r s, ENNReal.ofReal (f t ^ 2) = ENNReal.ofReal (∫ t in r..s, f t ^ 2) := by
    rw [intervalIntegral.integral_of_le hrs, ← integral_Icc_eq_integral_Ioc]
    have h2 : Continuous fun t => f t ^ 2 := by fun_prop
    exact (ofReal_integral_eq_lintegral_ofReal h2.integrableOn_Icc
      (ae_of_all _ fun t => sq_nonneg _)).symm
  have h1 (k : ι) := sq_le_of_hasDerivAt (m := m k) hrs (y := fun t => m k ^ n * ⟪b k, y t⟫)
    (g := fun t => m k ^ n * ⟪b k, g t⟫) (by fun_prop)
    (fun t => ((h k t).const_mul (m k ^ n)).congr_deriv (by ring)) (by simp [hr]) (by simp [hs])
  constructor
  · simp only [orderSq]
    rw [lintegral_tsum fun k => hmeas (by fun_prop), lintegral_tsum fun k => hmeas (by fun_prop)]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [hint (by fun_prop), hint (by fun_prop)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (h1 k).1)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  · intro t ht
    simp only [orderSq]
    rw [lintegral_tsum fun k => hmeas (by fun_prop), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    have hC : 0 ≤ C := by
      by_contra hC
      nlinarith [hm k, abs_nonneg (m k)]
    rw [hint (by fun_prop), ← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left (sq_nonneg _) (hm k)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h1 k).2 t ht) hC

end Order

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {K : ℝ → End ℝ S} {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}

/-- The order `n` lies in the middle between the orders `0` and `2 n`. -/
theorem norm_embed_sq_le (n : ℕ) (u : S) :
    ‖hT.embed n u‖ ^ 2 ≤ ‖u‖ * ‖hT.embed (2 * n) u‖ := by
  rw [hT.norm_embed, hT.norm_embed, ← real_inner_self_eq_norm_sq, hT.inner_shiftEquiv_pow,
    ← LinearEquiv.mul_apply, ← pow_add, ← two_mul]
  exact real_inner_le_norm _ _

namespace IsOrderZero

/-- The lifts on vectors. -/
private theorem exists_lifts_embed (hK : IsOrderZero hT K B) :
    ∃ (k : ℕ) (L : ℕ → ℝ → Completion S →L[ℝ] Completion S),
      (∀ n, k ≤ n → ∃ C, ∀ t, ‖L n t‖ ≤ C) ∧
        (∀ n, k ≤ n → ∀ j, IsBddSmooth j fun t => L n t ∘L hT.inclusion ^ (j + 1)) ∧
        ∀ n, k ≤ n → ∀ t u, L n t (hT.embed n u) = hT.embed n (K t u) := by
  obtain ⟨k, L, hC, hL, hB⟩ := hK.exists_lifts
  refine ⟨k, L, hC, hL, fun n hn t u => hT.injective_inclusion_pow n ?_⟩
  rw [hB n hn, inclusion_pow_embed_self, inclusion_pow_embed_self, hK.apply_coe]

/-- **A term of order zero is bounded in every order**, uniformly in the time. -/
theorem exists_norm_embed_le (hK : IsOrderZero hT K B) (n : ℕ) :
    ∃ C > 0, ∀ t u, ‖hT.embed n (K t u)‖ ≤ C * ‖hT.embed n u‖ := by
  obtain ⟨k, L, hC, -, hL⟩ := hK.exists_lifts_embed
  obtain ⟨C, hC⟩ := hC (max n k) (le_max_right n k)
  have hle {c : ℝ} (hc : c ≤ max C ‖B‖ + 1) {r : ℝ} (hr : 0 ≤ r) : c * r ≤ (max C ‖B‖ + 1) * r :=
    mul_le_mul_of_nonneg_right hc hr
  refine ⟨max C ‖B‖ + 1, by positivity, fun t => norm_embed_le_of_le hT (le_max_left n k)
    (fun u => ?_) fun u => ?_⟩
  · rw [← Completion.norm_coe, ← Completion.norm_coe u, ← hK.apply_coe]
    exact (((B t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm t)
      (norm_nonneg _))).trans (hle (by linarith [le_max_right C ‖B‖]) (norm_nonneg _))
  · rw [← hL _ (le_max_right n k)]
    exact ((L _ t).le_of_opNorm_le (hC t) _).trans (hle (by linarith [le_max_left C ‖B‖])
      (norm_nonneg _))

section Basis

variable {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {m : ι → ℝ}

/-- The coefficients of a lifted point. -/
private theorem inner_inclusion_pow' (hρ : ∀ k x, ⟪b k, hT.inclusion x⟫ = (m k)⁻¹ * ⟪b k, x⟫)
    (n : ℕ) (k : ι) (u : Completion S) :
    ⟪b k, (hT.inclusion ^ n) u⟫ = (m k)⁻¹ ^ n * ⟪b k, u⟫ := by
  induction n generalizing u with
  | zero => simp
  | succ n ih => rw [pow_succ' hT.inclusion, mul_apply_eq_comp, hρ, ih, pow_succ', mul_assoc]

/-- The size of a lifted point. -/
private theorem orderSq_inclusion_pow (hm : ∀ k, m k ≠ 0)
    (hρ : ∀ k x, ⟪b k, hT.inclusion x⟫ = (m k)⁻¹ * ⟪b k, x⟫) (n : ℕ) (u : Completion S) :
    orderSq b m n ((hT.inclusion ^ n) u) = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [← orderSq_zero (b := b) (m := m)]
  refine tsum_congr fun k => ?_
  rw [inner_inclusion_pow' hρ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hm k), one_pow, pow_zero]

/-- Points of finite size are lifted. -/
private theorem exists_inclusion_pow_eq (hm : ∀ k, m k ≠ 0)
    (hρ : ∀ k x, ⟪b k, hT.inclusion x⟫ = (m k)⁻¹ * ⟪b k, x⟫) (n : ℕ) {v : Completion S}
    (hv : orderSq b m n v ≠ ⊤) : ∃ u, (hT.inclusion ^ n) u = v := by
  obtain ⟨u, hu⟩ := exists_lift_of_orderSq_ne_top n hv
  refine ⟨u, ext_inner (b := b) fun k => ?_⟩
  rw [inner_inclusion_pow' hρ, hu, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (hm k), one_pow, one_mul]

/-- The term in an order. -/
private theorem orderSq_apply_le (hK : IsOrderZero hT K B) (hm : ∀ k, m k ≠ 0)
    (hρ : ∀ k x, ⟪b k, hT.inclusion x⟫ = (m k)⁻¹ * ⟪b k, x⟫) {n : ℕ} {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ t u, ‖hT.embed n (K t u)‖ ≤ C * ‖hT.embed n u‖) (t : ℝ) (v : Completion S) :
    orderSq b m n (B t v) ≤ ENNReal.ofReal (C ^ 2) * orderSq b m n v := by
  by_cases hv : orderSq b m n v = ⊤
  · rw [hv, ENNReal.mul_top (by simpa using hC0.ne')]
    exact le_top
  obtain ⟨u, rfl⟩ := exists_inclusion_pow_eq hm hρ n hv
  -- the lift of the term at the time `t`
  have hP : hT.IsScaleBounded n n (K t) := ⟨C, fun u => by simpa only [hT.norm_embed] using hC t u⟩
  set L := SolvableOperator.scaleMap hP
  have hL (u : S) : L (hT.embed n u) = hT.embed n (K t u) := SolvableOperator.scaleMap_embed hP u
  have h1 : (hT.inclusion ^ n) ∘L L = B t ∘L (hT.inclusion ^ n) :=
    SolvableOperator.ext_embed (hT := hT) (m := n) fun u => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL,
        inclusion_pow_embed_self, inclusion_pow_embed_self, hK.apply_coe]
  have h2 : ‖L u‖ ≤ C * ‖u‖ :=
    (hT.denseRange_embed n).induction_on u (isClosed_le (by fun_prop) (by fun_prop)) fun u => by
      rw [hL]
      exact hC t u
  have h3 : B t ((hT.inclusion ^ n) u) = (hT.inclusion ^ n) (L u) := (DFunLike.congr_fun h1 u).symm
  rw [h3, orderSq_inclusion_pow hm hρ, orderSq_inclusion_pow hm hρ, ← ENNReal.ofReal_mul
    (sq_nonneg C), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h2 2)

end Basis

/-- **Weak solutions have every order**, locally bounded in the time. -/
theorem exists_lift_norm_le (hK : IsOrderZero hT K B) {f : ℝ → S}
    (hf : ∀ n, Continuous fun t => hT.embed n (f t)) {x : ℝ → Completion S} (hx : Continuous x)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (f t : Completion S)) x) (n : ℕ)
    {r s : ℝ} (hrs : r ≤ s) :
    ∃ C : ℝ, ∀ t ∈ Icc r s, ∃ u, (hT.inclusion ^ n) u = x t ∧ ‖u‖ ≤ C := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, hρ⟩ := exists_scaleBasis hT
  set m : ι → ℝ := fun k => lam k - hT.shiftConst
  have hι : Countable ι := by
    choose F hF using fun N : ℕ => hfin (N + 1)
    refine countable_univ_iff.1
      ((countable_iUnion fun N => (F N).countable_toSet).mono fun k _ => ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |lam k|
    exact mem_iUnion.2 ⟨N, by_contra fun h => by linarith [hF N k h]⟩
  have hb1 (k : ι) : ⟪b k, b k⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
  have hm (k : ι) : m k ≠ 0 := fun h0 => by
    have h1 : hT.inclusion (b k) = 0 := ext_inner (b := b) fun j => by
      rw [hρ, inner_zero_right]
      obtain rfl | hj := eq_or_ne j k
      · rw [show lam j - hT.shiftConst = 0 from h0, inv_zero, zero_mul]
      · rw [b.orthonormal.2 hj, mul_zero]
    have h2 := hT.injective_inclusion_pow 1 (a₁ := b k) (a₂ := 0) (by simpa using h1)
    exact b.orthonormal.ne_zero k h2
  have hm1 (k : ι) : 1 ≤ ‖hT.inclusion‖ * |m k| := by
    have h1 := (abs_real_inner_le_norm (b k) (hT.inclusion (b k))).trans
      (mul_le_mul_of_nonneg_left (hT.inclusion.le_opNorm _) (norm_nonneg _))
    rw [hρ, hb1, mul_one, b.orthonormal.norm_eq_one, one_mul, mul_one, abs_inv] at h1
    rwa [← div_le_iff₀ (abs_pos.2 (hm k)), one_div]
  -- the equation in coordinates
  set G : ℝ → Completion S := fun t => f t + ((-1 : ℝ) • B t (x t) + hT.shiftConst • x t)
  have hf0 : Continuous fun t => (f t : Completion S) := hf 0
  have hBx : Continuous fun t => B t (x t) := B.continuous.clm_apply hx
  have hG : Continuous G := hf0.add ((hBx.const_smul (-1 : ℝ)).add (hx.const_smul hT.shiftConst))
  have hxk (k : ι) (t : ℝ) :
      HasDerivAt (fun t => ⟪b k, x t⟫) (m k * ⟪b k, x t⟫ + ⟪b k, G t⟫) t := by
    have h := hw (ev k) t
    simp only [toCompletion_apply, hb, LinearMap.neg_apply, LinearMap.comp_apply, heig,
      Completion.coe_smul, inner_neg_right, inner_smul_right, real_inner_comm (b k)] at h
    refine h.congr_deriv ?_
    simp only [G, m, inner_add_right, inner_smul_right]
    ring
  -- the cut-off by a polynomial
  set ρ : ℝ → ℝ → ℝ → ℝ := fun r s t => (t - (r - 1)) * (s + 1 - t)
  set ρ' : ℝ → ℝ → ℝ → ℝ := fun r s t => (s + 1 - t) - (t - (r - 1))
  have hρc (r s : ℝ) : Continuous (ρ r s) := by fun_prop
  have hρc' (r s : ℝ) : Continuous (ρ' r s) := by fun_prop
  have hρd (r s t : ℝ) : HasDerivAt (ρ r s) (ρ' r s t) t :=
    (((hasDerivAt_id t).sub_const (r - 1)).mul ((hasDerivAt_id t).const_sub (s + 1))).congr_deriv
      (by simp only [ρ', id_eq]; ring)
  have hcut {n : ℕ} {r s : ℝ} (hrs : r ≤ s)
      (h : ∫⁻ t in Icc (r - 1) (s + 1), orderSq b m n (x t) < ⊤) :
      ∫⁻ t in Icc r s, orderSq b m (n + 1) (x t) < ⊤ ∧
        ∃ M < ⊤, ∀ t ∈ Icc r s, orderSq b m n (x t) ≤ M := by
    have hfn : ∫⁻ t in Icc (r - 1) (s + 1), orderSq b m n (f t) < ⊤ := by
      have h1 (t : ℝ) : orderSq b m n (f t) = ENNReal.ofReal (‖hT.embed n (f t)‖ ^ 2) := by
        rw [← orderSq_inclusion_pow hm hρ, inclusion_pow_embed_self]
      simp only [h1]
      exact ((hf n).norm.pow 2).integrableOn_Icc.lintegral_lt_top
    have hBn : ∫⁻ t in Icc (r - 1) (s + 1), orderSq b m n (B t (x t)) < ⊤ := by
      obtain ⟨C, hC0, hC⟩ := hK.exists_norm_embed_le n
      refine (lintegral_mono fun t => orderSq_apply_le hK hm hρ hC0 hC t (x t)).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
    have hg : ∫⁻ t in Icc (r - 1) (s + 1), orderSq b m n (ρ' r s t • x t + ρ r s t • G t) < ⊤ :=
      lintegral_orderSq_add_lt ((hρc' r s).smul hx) (lintegral_orderSq_smul_lt (hρc' r s) h)
        (lintegral_orderSq_smul_lt (hρc r s) (lintegral_orderSq_add_lt hf0 hfn
          (lintegral_orderSq_add_lt (hBx.const_smul (-1 : ℝ))
            (lintegral_orderSq_smul_lt continuous_const hBn)
              (lintegral_orderSq_smul_lt continuous_const h))))
    obtain ⟨h1, h2⟩ := lintegral_orderSq_le (b := b) (m := m) n (show r - 1 ≤ s + 1 by linarith) hm1
      (y := fun t => ρ r s t • x t) (g := fun t => ρ' r s t • x t + ρ r s t • G t)
      ((hρc r s).smul hx) (((hρc' r s).smul hx).add ((hρc r s).smul hG)) (fun k t => by
        simp only [inner_add_right, inner_smul_right]
        exact ((hρd r s t).mul (hxk k t)).congr_deriv (by ring)) (by simp [ρ]) (by simp [ρ])
    have h3 {j : ℕ} {t : ℝ} (ht : t ∈ Icc r s) :
        orderSq b m j (x t) ≤ orderSq b m j (ρ r s t • x t) := by
      rw [orderSq_smul]
      refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_))
      nlinarith [ht.1, ht.2]
    have hsub : Icc r s ⊆ Icc (r - 1) (s + 1) := Icc_subset_Icc (by linarith) (by linarith)
    refine ⟨((setLIntegral_mono' measurableSet_Icc fun t ht => h3 ht).trans
      ((lintegral_mono_set hsub).trans h1)).trans_lt hg, _, ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top hg, fun t ht => (h3 ht).trans (h2 t (hsub ht))⟩
  have hP (n : ℕ) : ∀ r s, r ≤ s → ∫⁻ t in Icc r s, orderSq b m n (x t) < ⊤ := by
    induction n with
    | zero =>
      intro r s _
      simp only [orderSq_zero]
      exact (hx.norm.pow 2).integrableOn_Icc.lintegral_lt_top
    | succ n ih => exact fun r s hrs => (hcut hrs (ih _ _ (by linarith))).1
  obtain ⟨M, hM, hxM⟩ := (hcut hrs (hP n _ _ (by linarith))).2
  refine ⟨√M.toReal, fun t ht => ?_⟩
  obtain ⟨u, hu⟩ := exists_inclusion_pow_eq hm hρ n ((hxM t ht).trans_lt hM).ne
  refine ⟨u, hu, Real.le_sqrt_of_sq_le ?_⟩
  have h1 := hxM t ht
  rwa [← hu, orderSq_inclusion_pow hm hρ, ENNReal.ofReal_le_iff_le_toReal hM.ne] at h1

/-- A path with the derivative `v` has one derivative more. -/
private theorem contDiff_succ_of_hasDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : ℕ} {u v : ℝ → X} (hu : ∀ t, HasDerivAt u (v t) t) (hv : ContDiff ℝ j v) :
    ContDiff ℝ (j + 1 : ℕ) u := by
  rw [Nat.cast_succ, contDiff_succ_iff_deriv, show deriv u = v from funext fun t => (hu t).deriv]
  exact ⟨fun t => (hu t).differentiableAt, fun h => absurd h (by simp), hv⟩

private theorem contDiff_of_isBddSmooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : ℕ} {u : ℝ → X} (h : IsBddSmooth j u) : ContDiff ℝ j u := by
  induction j generalizing u with
  | zero => exact contDiff_zero.2 h.1
  | succ j ih =>
    obtain ⟨-, v, hu, hv⟩ := h
    exact contDiff_succ_of_hasDerivAt hu (ih hv)

/-- **Weak solutions are smooth where the right hand side is.** -/
theorem exists_contDiff (hK : IsOrderZero hT K B) (hc : HasSmoothCore hT) {f : ℝ → S}
    (hf : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t)) {x : ℝ → Completion S} (hx : Continuous x)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (f t : Completion S)) x) :
    ∃ p : ℝ → S, (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) ∧ SolvesPath T K f p ∧
      ∀ t, (p t : Completion S) = x t := by
  have hb (n : ℕ) {r s : ℝ} (hrs : r ≤ s) :=
    hK.exists_lift_norm_le (fun n => (hf n).continuous) hx hw n hrs
  choose p hp using fun t => hc (x t) fun n => by
    obtain ⟨C, hC⟩ := hb n (le_refl t)
    exact (hC t ⟨le_rfl, le_rfl⟩).imp fun u hu => hu.1
  -- continuity in every order
  have h0 (n : ℕ) : Continuous fun t => hT.embed n (p t) := by
    refine continuous_iff_continuousAt.2 fun t₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    obtain ⟨C, hC⟩ := hb (2 * n) (show t₀ - 1 ≤ t₀ + 1 by linarith)
    have hC' (t : ℝ) (ht : t ∈ Icc (t₀ - 1) (t₀ + 1)) : ‖hT.embed (2 * n) (p t)‖ ≤ C := by
      obtain ⟨u, hu, huC⟩ := hC t ht
      rwa [hT.injective_inclusion_pow (2 * n) ((inclusion_pow_embed_self hT (2 * n) (p t)).trans
        ((hp t).trans hu.symm))]
    have h1 : Tendsto (fun t => √(‖x t - x t₀‖ * (C + C))) (𝓝 t₀) (𝓝 0) := by
      have h := (((hx.tendsto t₀).sub_const (x t₀)).norm.mul_const (C + C)).sqrt
      rwa [sub_self, norm_zero, zero_mul, Real.sqrt_zero] at h
    refine squeeze_zero' (.of_forall fun t => norm_nonneg _) ?_ h1
    filter_upwards [Icc_mem_nhds (sub_one_lt t₀) (lt_add_one t₀)] with t ht
    refine Real.le_sqrt_of_sq_le ?_
    rw [← map_sub]
    refine (norm_embed_sq_le n (p t - p t₀)).trans ?_
    rw [← Completion.norm_coe, Completion.coe_sub, hp, hp, map_sub]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC' t ht)
      (hC' t₀ (by constructor <;> linarith)))) (norm_nonneg _)
  obtain ⟨k, L, -, hL, hLK⟩ := hK.exists_lifts_embed
  -- the velocity
  set w : ℝ → S := fun t => f t + T (p t) - K t (p t)
  have hstep {j : ℕ} (h : ∀ n, ContDiff ℝ j fun t => hT.embed n (p t)) (n : ℕ) :
      ContDiff ℝ j fun t => hT.embed n (w t) := by
    have h1 (t : ℝ) : hT.embed n (w t) = hT.embed n (f t) + hT.baseMap (hT.embed (n + 1) (p t)) -
        (hT.inclusion ^ k) ((L (n + k) t ∘L hT.inclusion ^ (j + 1))
          (hT.embed (n + k + (j + 1)) (p t))) := by
      rw [ContinuousLinearMap.comp_apply, hT.inclusion_pow_embed, hLK _ (Nat.le_add_left k n),
        hT.inclusion_pow_embed, hT.baseMap_embed, map_sub, map_add]
    simp only [h1]
    exact (((hf n).of_le (by exact_mod_cast le_top)).add (hT.baseMap.contDiff.comp (h _))).sub
      ((hT.inclusion ^ k).contDiff.comp ((contDiff_of_isBddSmooth (hL _ (Nat.le_add_left k n)
        j)).clm_apply (h _)))
  have hd (n : ℕ) : ∀ t, HasDerivAt (fun t => hT.embed n (p t)) (hT.embed n (w t)) t := by
    refine hasDerivAt_of_weak Completion.denseRange_coe (i := toCompletion)
      (hT.injective_inclusion_pow n) (hstep (j := 0) (fun n => contDiff_zero.2 (h0 n)) n).continuous
      fun φ t => ?_
    have h := hw φ t
    simp only [← hp] at h
    simp only [inclusion_pow_embed_self]
    refine h.congr_deriv ?_
    simp only [w, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_right,
      hK.apply_coe, Completion.inner_coe, inner_sub_left, inner_add_left, hT.isSymmetric (p t) φ]
    ring
  refine ⟨p, fun n => contDiff_infty.2 fun j => ?_, hd 0, hp⟩
  induction j generalizing n with
  | zero => exact contDiff_zero.2 (h0 n)
  | succ j ih => exact contDiff_succ_of_hasDerivAt (hd n) (hstep ih n)

end IsOrderZero

end FurtherProofs.InstantonKnot
