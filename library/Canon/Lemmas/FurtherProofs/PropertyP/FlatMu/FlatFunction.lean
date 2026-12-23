/-
The function of layers of loops which is largest at a flat connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTermSum
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Function

/-!
# The function which is largest at a flat connection

Layers of loops round which a flat connection has the holonomy `1` or `-1` give a function of the
connections which is largest at the flat connection.  Small weights make its gradient small against
the distance from the maximum.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsPeak S B δ`: the function of `S` is largest at `B`.

## Main results

* `FurtherProofs.PropertyP.IsFlatFamily.function_sub_eq`: the distance from the maximum.
* `FurtherProofs.PropertyP.IsFlatFamily.isPeak`: the maximum.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {κ : Type*} {L : κ → LoopLayer hf q} {c ε : ℝ} {B A : Fin 3 → N → ℍ[ℝ]}

/-- The distance of a unit quaternion from a sign. -/
theorem norm_sub_sign_sq {c : ℝ} (hc : c ^ 2 = 1) {u : ℍ[ℝ]} (hu : ‖u‖ = 1) :
    c * ‖u - c‖ ^ 2 = 2 * (c - u.re) := by
  have h1 : ‖u - c‖ ^ 2 = ‖u‖ ^ 2 - 2 * (c * u.re) + c ^ 2 := by
    rw [norm_sub_sq_real, Quaternion.inner_def, Quaternion.star_coe, Quaternion.norm_coe,
      Real.norm_eq_abs, sq_abs, Quaternion.mul_coe_eq_smul, Quaternion.re_smul, smul_eq_mul]
  rw [h1, hu]
  linear_combination (c - 2 * u.re) * hc

/-- The function of the term `S` is largest at `B`, and `δ` times the distance from this value
bounds the square of the gradient. -/
structure SliceTerm.IsPeak (S : SliceTerm hf q) (B : Fin 3 → N → ℍ[ℝ]) (δ : ℝ) : Prop where
  function_le {A : Fin 3 → N → ℍ[ℝ]} : IsConnection J q A → S.function A ≤ S.function B
  integral_sq_le {A : Fin 3 → N → ℍ[ℝ]} : IsConnection J q A →
    ∫ y, ∑ i, ‖S.toFun A i y‖ ^ 2 ∂frameVolume f ≤ δ * (S.function B - S.function A)

omit [CompactSpace N] [BoundarylessManifold J N] in
theorem SliceTerm.IsPeak.mono {S : SliceTerm hf q} {δ δ' : ℝ} (hS : S.IsPeak B δ) (h : δ ≤ δ') :
    S.IsPeak B δ' where
  function_le := hS.function_le
  integral_sq_le hA := (hS.integral_sq_le hA).trans
    (mul_le_mul_of_nonneg_right h (sub_nonneg.2 (hS.function_le hA)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [CompactSpace N] in
/-- The density of the distance from the maximum. -/
theorem IsFlatFamily.weight_mul_sq_eq (h : IsFlatFamily L c B ε) (hA : IsConnection J q A) (k : κ)
    (y : N) : c * (L k).weight y * ‖(L k).holonomy A y - c‖ ^ 2 =
      2 * ((L k).weight y * (((L k).holonomy B y).re - 1) -
        (L k).weight y * (((L k).holonomy A y).re - 1)) := by
  by_cases hy : y ∈ (L k).region
  · have h1 := norm_sub_sign_sq h.sq_eq_one
      ((LoopLayer.isImaginaryPath_along hA hy).norm_transport 1)
    rw [h.holonomy_eq k y hy, Quaternion.re_coe, mul_right_comm, LoopLayer.holonomy, h1]
    ring
  · simp [(L k).weight_eq_zero hy]

theorem IsFlatFamily.integrable_weight_mul_sq (h : IsFlatFamily L c B ε) (hA : IsConnection J q A)
    (k : κ) : Integrable (fun y => c * (L k).weight y * ‖(L k).holonomy A y - c‖ ^ 2)
      (frameVolume f) := by
  simp only [h.weight_mul_sq_eq hA]
  exact (((L k).integrable_weight_mul_re_holonomy h.isConnection).sub
    ((L k).integrable_weight_mul_re_holonomy hA)).const_mul 2

variable [Fintype κ]

/-- **The distance from the maximum.** -/
theorem IsFlatFamily.function_sub_eq (h : IsFlatFamily L c B ε) (ht : IsTwist f q)
    {S : SliceTerm hf q} (hS : ∀ A, S.toFun A = ∑ k, (L k).term A) (hA : IsConnection J q A) :
    S.function B - S.function A =
      (∑ k, ∫ y, c * (L k).weight y * ‖(L k).holonomy A y - c‖ ^ 2 ∂frameVolume f) / 2 := by
  have h1 : ∀ {A}, IsConnection J q A → S.function A =
      ∑ k, ∫ y, (L k).weight y * (((L k).holonomy A y).re - 1) ∂frameVolume f := fun {A} hA => by
    have h2 : S.function A =
        (SliceTerm.sum Finset.univ fun k => (L k).sliceTerm ht).function A := by
      simp only [SliceTerm.function, SliceTerm.sum_toFun, hS]
      rfl
    rw [h2, SliceTerm.sum_function _ _ hA]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (L k).speed_mul_function_sliceTerm ht hA, h.speed_eq_one, one_mul]
  rw [h1 hA, h1 h.isConnection, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [h.weight_mul_sq_eq hA]
  rw [integral_const_mul, integral_sub ((L k).integrable_weight_mul_re_holonomy h.isConnection)
    ((L k).integrable_weight_mul_re_holonomy hA), mul_div_cancel_left₀ _ two_ne_zero]

/-- The distance from the maximum if the holonomies are close to the constant. -/
theorem IsFlatFamily.function_sub_le (h : IsFlatFamily L c B ε) (ht : IsTwist f q)
    {S : SliceTerm hf q} (hS : ∀ A, S.toFun A = ∑ k, (L k).term A) (hA : IsConnection J q A) {r : ℝ}
    (hr : ∀ k, ∀ y ∈ (L k).region, ‖(L k).holonomy A y - c‖ ≤ r) :
    S.function B - S.function A ≤
      Fintype.card κ * (frameVolume f).real univ * ε * r ^ 2 / 2 := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have : IsFiniteMeasure (frameVolume f) := CompactSpace.isFiniteMeasure
  have h1 : ∀ k, ∫ y, c * (L k).weight y * ‖(L k).holonomy A y - c‖ ^ 2 ∂frameVolume f ≤
      (frameVolume f).real univ * (ε * r ^ 2) := fun k => by
    rw [← smul_eq_mul, ← integral_const]
    refine integral_mono (h.integrable_weight_mul_sq hA k) (integrable_const _) fun y => ?_
    have h2 := h.weight_mem k y
    by_cases hy : y ∈ (L k).region
    · exact mul_le_mul h2.2 (pow_le_pow_left₀ (norm_nonneg _) (hr k y hy) 2) (by positivity)
        (h2.1.trans h2.2)
    · rw [(L k).weight_eq_zero hy, mul_zero, zero_mul]
      exact mul_nonneg (h2.1.trans h2.2) (sq_nonneg r)
  rw [h.function_sub_eq ht hS hA]
  gcongr
  refine (Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The function is largest at the flat connection.** -/
theorem IsFlatFamily.isPeak (h : IsFlatFamily L c B ε) (ht : IsTwist f q) {S : SliceTerm hf q}
    (hS : ∀ A, S.toFun A = ∑ k, (L k).term A) : S.IsPeak B (2 * Fintype.card κ * ε) where
  function_le {A} hA := by
    rw [← sub_nonneg, h.function_sub_eq ht hS hA]
    exact div_nonneg (Finset.sum_nonneg fun k _ => integral_nonneg fun y =>
      mul_nonneg (h.weight_mem k y).1 (by positivity)) zero_le_two
  integral_sq_le {A} hA := by
    have := isLocallyFiniteMeasure_frameVolume hf
    have h0 := SliceTerm.isConnection (P := S) hA
    have h1 : Integrable (fun y => ∑ i, ‖S.toFun A i y‖ ^ 2) (frameVolume f) :=
      (continuous_finsetSum _ fun i _ => (h0 i).1.continuous.norm.pow
        2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : ∀ k, Integrable (fun y => ε * (c * (L k).weight y * ‖(L k).holonomy A y - c‖ ^ 2))
        (frameVolume f) := fun k => (h.integrable_weight_mul_sq hA k).const_mul ε
    have h3 : ∀ k y, ∑ i, ‖(L k).term A i y‖ ^ 2 ≤
        ε * (c * (L k).weight y * ‖(L k).holonomy A y - c‖ ^ 2) := fun k y => by
      rw [Finset.sum_eq_single (L k).direction (fun i _ hi => by simp [LoopLayer.term, hi])
        (by simp), LoopLayer.term, if_pos rfl, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h4 := h.weight_mem k y
      have h5 : ((L k).holonomy A y).im = ((L k).holonomy A y - c).im := by simp
      have h6 : (L k).weight y ^ 2 ≤ ε * (c * (L k).weight y) := by
        nlinarith [h.sq_eq_one, mul_nonneg h4.1 (sub_nonneg.2 h4.2)]
      rw [h5, ← mul_assoc]
      exact mul_le_mul h6 (pow_le_pow_left₀ (norm_nonneg _) (norm_im_le _) 2) (by positivity)
        (mul_nonneg (h4.1.trans h4.2) h4.1)
    have h4 : ∀ y, ∑ i, ‖S.toFun A i y‖ ^ 2 ≤ Fintype.card κ *
        ∑ k, ε * (c * (L k).weight y * ‖(L k).holonomy A y - c‖ ^ 2) := fun y => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h3 k y)
        (Nat.cast_nonneg _))
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hS, Finset.sum_apply, Finset.sum_apply]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ))
    refine (integral_mono h1 ((integrable_finsetSum _ fun k _ => h2 k).const_mul _) h4).trans_eq ?_
    rw [h.function_sub_eq ht hS hA, integral_const_mul, integral_finsetSum _ fun k _ => h2 k]
    simp only [integral_const_mul, ← Finset.mul_sum]
    ring

end FurtherProofs.PropertyP
