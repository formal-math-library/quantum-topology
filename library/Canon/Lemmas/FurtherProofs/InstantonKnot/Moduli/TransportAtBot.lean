/-
Solutions of linear differential equations that start at the time minus infinity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DominatedDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Transport from the time `-∞`

If `a` decays exponentially with all derivatives towards the time `-∞`, the equation `∂u/∂t = a u`
has a solution with limit `1` there.  It is the sum of the iterated integrals of `a` over the past,
whose derivatives have the bounds of the exponential series.

## Main results

* `FurtherProofs.InstantonKnot.exists_transport_of_exp_decay`: the solution is smooth in all
  variables and tends to its limit exponentially with all derivatives.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

section Past

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivatives of the function up to the order `n` are at most `C exp (c t)` on `O`. -/
structure HasExpBound (O : Set (ℝ × E)) (n : ℕ) (C c : ℝ) (F : ℝ × E → W) : Prop where
  contDiffOn : ContDiffOn ℝ n F O
  norm_le : ∀ k ≤ n, ∀ p ∈ O, ‖iteratedFDeriv ℝ k F p‖ ≤ C * Real.exp (c * p.1)

theorem HasExpBound.continuousOn {O : Set (ℝ × E)} {n : ℕ} {C c : ℝ} {F : ℝ × E → W}
    (hF : HasExpBound O n C c F) (hO : IsOpen O) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (iteratedFDeriv ℝ k F) O :=
  (hF.contDiffOn.continuousOn_iteratedFDerivWithin (mod_cast hk) hO.uniqueDiffOn).congr
    fun _ hp => (iteratedFDerivWithin_of_isOpen k hO hp).symm

/-- The integral over the past. -/
def pastIntegral (F : ℝ × E → W) (p : ℝ × E) : W := ∫ r in Ioi (0 : ℝ), F (p - (r, 0))

variable {T C c : ℝ} {U : Set E} {n : ℕ} {F : ℝ × E → W}

omit [NormedSpace ℝ E] in
theorem sub_mem_past {p : ℝ × E} (hp : p ∈ Iio T ×ˢ U) {r : ℝ} (hr : 0 ≤ r) :
    p - (r, 0) ∈ Iio T ×ˢ U :=
  ⟨(sub_le_self p.1 hr).trans_lt hp.1, by simpa using hp.2⟩

theorem HasExpBound.norm_sub_le (hF : HasExpBound (Iio T ×ˢ U) n C c F) {k : ℕ} (hk : k ≤ n)
    {p : ℝ × E} (hp : p ∈ Iio T ×ˢ U) {r : ℝ} (hr : 0 ≤ r) :
    ‖iteratedFDeriv ℝ k F (p - (r, 0))‖ ≤ C * Real.exp (c * p.1) * Real.exp (-c * r) := by
  refine (hF.norm_le k hk _ (sub_mem_past hp hr)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, Prod.fst_sub]
  ring_nf

theorem HasExpBound.aestronglyMeasurable_sub (hF : HasExpBound (Iio T ×ˢ U) n C c F)
    (hU : IsOpen U) {k : ℕ} (hk : k ≤ n) {p : ℝ × E} (hp : p ∈ Iio T ×ˢ U) :
    AEStronglyMeasurable (fun r => iteratedFDeriv ℝ k F (p - (r, 0)))
      (volume.restrict (Ioi (0 : ℝ))) :=
  ((hF.continuousOn (isOpen_Iio.prod hU) hk).comp (by fun_prop) fun _ hr =>
    sub_mem_past hp (le_of_lt hr)).aestronglyMeasurable measurableSet_Ioi

theorem HasExpBound.integrable_sub (hF : HasExpBound (Iio T ×ˢ U) n C c F) (hU : IsOpen U)
    (hc : 0 < c) {k : ℕ} (hk : k ≤ n) {p : ℝ × E} (hp : p ∈ Iio T ×ˢ U) :
    Integrable (fun r => iteratedFDeriv ℝ k F (p - (r, 0))) (volume.restrict (Ioi (0 : ℝ))) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0).const_mul (C * Real.exp (c * p.1))).mono'
    (hF.aestronglyMeasurable_sub hU hk hp) ((ae_restrict_mem measurableSet_Ioi).mono fun _ hr =>
      hF.norm_sub_le hk hp (le_of_lt hr))

/-- The integral over the past has derivatives up to the same order, which are the integrals of the
derivatives. -/
theorem HasExpBound.iteratedFDeriv_pastIntegral (hF : HasExpBound (Iio T ×ˢ U) n C c F)
    (hU : IsOpen U) (hc : 0 < c) : ContDiffOn ℝ n (pastIntegral F) (Iio T ×ˢ U) ∧
      ∀ k ≤ n, ∀ p ∈ Iio T ×ˢ U, iteratedFDeriv ℝ k (pastIntegral F) p =
        ∫ r in Ioi (0 : ℝ), iteratedFDeriv ℝ k F (p - (r, 0)) := by
  have hO : IsOpen (Iio T ×ˢ U) := isOpen_Iio.prod hU
  have h1 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ContDiffOn ℝ n (fun p => F (p - (r, 0))) (Iio T ×ˢ U) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      hF.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn fun p hp =>
        sub_mem_past hp (le_of_lt hr)
  have h2 : ∀ k ≤ n, ∀ p ∈ Iio T ×ˢ U, AEStronglyMeasurable (fun r =>
      iteratedFDeriv ℝ k (fun q => F (q - (r, 0))) p) (volume.restrict (Ioi (0 : ℝ))) :=
    fun k hk p hp => by
      simp only [iteratedFDeriv_comp_sub]
      exact hF.aestronglyMeasurable_sub hU hk hp
  have h3 : ∀ k ≤ n, Integrable (fun r => |C| * Real.exp (c * T) * Real.exp (-c * r))
      (volume.restrict (Ioi (0 : ℝ))) := fun k hk =>
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0).const_mul _
  have h4 : ∀ k ≤ n, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ p ∈ Iio T ×ˢ U,
      ‖iteratedFDeriv ℝ k (fun q => F (q - (r, 0))) p‖ ≤
        |C| * Real.exp (c * T) * Real.exp (-c * r) := fun k hk =>
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr p hp => by
      rw [iteratedFDeriv_comp_sub]
      refine (hF.norm_sub_le hk hp (le_of_lt hr)).trans ?_
      gcongr
      · exact le_abs_self C
      · exact le_of_lt hp.1
  refine ⟨(hasFTaylorSeriesUpToOn_integral hO h1 h2 h3 h4).contDiffOn, fun k hk p hp => ?_⟩
  refine (iteratedFDeriv_integral hO h1 h2 h3 h4 hk hp).trans ?_
  simp only [iteratedFDeriv_comp_sub]

theorem HasExpBound.pastIntegral_le (hF : HasExpBound (Iio T ×ˢ U) n C c F) (hU : IsOpen U)
    (hc : 0 < c) :
    HasExpBound (Iio T ×ˢ U) n (C / c) c (pastIntegral F) where
  contDiffOn := (hF.iteratedFDeriv_pastIntegral hU hc).1
  norm_le k hk p hp := by
    rw [(hF.iteratedFDeriv_pastIntegral hU hc).2 k hk p hp]
    have h1 := integral_exp_mul_Ioi (neg_lt_zero.2 hc) 0
    refine (norm_integral_le_of_norm_le (((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc)
      0).const_mul (C * Real.exp (c * p.1)))) ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
        hF.norm_sub_le hk hp (le_of_lt hr))).trans_eq ?_
    rw [integral_const_mul, h1]
    simp
    ring

/-- The integral over the past is a primitive in the time. -/
theorem HasExpBound.hasDerivAt_pastIntegral [CompleteSpace W]
    (hF : HasExpBound (Iio T ×ˢ U) n C c F) (hU : IsOpen U) (hc : 0 < c) (hn : 1 ≤ n) {p : ℝ × E}
    (hp : p ∈ Iio T ×ˢ U) :
    HasDerivAt (fun s => pastIntegral F (s, p.2)) (F p) p.1 := by
  have hO : IsOpen (Iio T ×ˢ U) := isOpen_Iio.prod hU
  have hn' : (n : WithTop ℕ∞) ≠ 0 := mod_cast (zero_lt_one.trans_le hn).ne'
  have hd : ∀ {G : ℝ × E → W}, ContDiffOn ℝ n G (Iio T ×ˢ U) → ∀ q ∈ Iio T ×ˢ U,
      HasFDerivAt G (fderiv ℝ G q) q := fun hG q hq =>
    ((hG.contDiffAt (hO.mem_nhds hq)).differentiableAt hn').hasFDerivAt
  have h1 : fderiv ℝ (pastIntegral F) p (1, 0) = F p := by
    have h2 := congrArg (fun L => L fun _ => ((1, 0) : ℝ × E))
      ((hF.iteratedFDeriv_pastIntegral hU hc).2 1 hn p hp)
    rw [ContinuousMultilinearMap.integral_apply (hF.integrable_sub hU hc hn hp)] at h2
    simp only [iteratedFDeriv_one_apply] at h2
    rw [h2]
    refine (integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun r => -F (p - (r, 0))) (m := 0)
      (fun r hr => ?_) ?_ ?_).trans (by
        rw [zero_sub, neg_neg, show ((0 : ℝ), (0 : E)) = 0 from rfl, sub_zero])
    · have h3 := (hd hF.contDiffOn _ (sub_mem_past hp hr)).comp_hasDerivAt r
        ((hasDerivAt_const r p).sub ((hasDerivAt_id r).prodMk (hasDerivAt_const r (0 : E))))
      exact HasDerivAt.congr_deriv h3.neg (by rw [← map_neg]; simp)
    · have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × E) W
        fun _ => (1, 0)).integrable_comp (hF.integrable_sub hU hc hn hp)
      simpa [IntegrableOn, iteratedFDeriv_one_apply] using h3
    · have h3 : Tendsto (fun r => C * Real.exp (c * p.1) * Real.exp (-c * r)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul
            (C * Real.exp (c * p.1))
      refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun r hr => ?_) h3
      rw [norm_neg, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hF.norm_sub_le (Nat.zero_le n) hp hr
  have h2 := (hd (hF.iteratedFDeriv_pastIntegral hU hc).1 p hp).comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  simpa [h1, Function.comp_def] using h2

end Past

section Series

variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {n : ℕ} {A C δ c T : ℝ} {U : Set E} {a : ℝ × E → 𝔸}

theorem HasExpBound.mul {O : Set (ℝ × E)} {b : ℝ × E → 𝔸} (hO : IsOpen O)
    (ha : HasExpBound O n A δ a) (hb : HasExpBound O n C c b) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    HasExpBound O n (2 ^ n * A * C) (δ + c) fun p => a p * b p where
  contDiffOn := ha.contDiffOn.mul hb.contDiffOn
  norm_le k hk p hp := by
    have h := norm_iteratedFDerivWithin_mul_le ha.contDiffOn hb.contDiffOn hO.uniqueDiffOn hp
      (n := k) (mod_cast hk)
    simp only [iteratedFDerivWithin_of_isOpen _ hO hp] at h
    calc ‖iteratedFDeriv ℝ k (fun p => a p * b p) p‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * Real.exp (δ * p.1)) *
            (C * Real.exp (c * p.1)) := h.trans (Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          gcongr
          · exact ha.norm_le i (hi'.trans hk) p hp
          · exact hb.norm_le (k - i) ((Nat.sub_le k i).trans hk) p hp)
      _ = 2 ^ k * (A * C * Real.exp ((δ + c) * p.1)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, add_mul,
            Real.exp_add]
          push_cast
          ring
      _ ≤ 2 ^ n * A * C * Real.exp ((δ + c) * p.1) := by
          rw [mul_assoc (2 ^ n), mul_assoc (2 ^ n)]
          gcongr
          exact one_le_two

/-- The iterated integrals over the past. -/
def pastTerm (a : ℝ × E → 𝔸) : ℕ → ℝ × E → 𝔸
  | 0 => 1
  | j + 1 => pastIntegral fun p => a p * pastTerm a j p

theorem hasExpBound_pastTerm (hU : IsOpen U) (ha : HasExpBound (Iio T ×ˢ U) n A δ a) (hA : 0 ≤ A)
    (hδ : 0 < δ) (j : ℕ) : HasExpBound (Iio T ×ˢ U) n
      (‖(1 : 𝔸)‖ * (2 ^ n * A / δ) ^ j / j.factorial) (j * δ) (pastTerm a j) := by
  induction j with
  | zero =>
    refine ⟨contDiffOn_const, fun k hk p hp => ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [pastTerm]
    · rw [pastTerm, Pi.one_def, iteratedFDeriv_const_of_ne hk0]
      simp
  | succ j ih =>
    have h := (ha.mul (isOpen_Iio.prod hU) ih hA (by positivity)).pastIntegral_le hU (by positivity)
    have h1 : δ + j * δ = (j + 1 : ℕ) * δ := by push_cast; ring
    have h2 : 2 ^ n * A * (‖(1 : 𝔸)‖ * (2 ^ n * A / δ) ^ j / j.factorial) / ((j + 1 : ℕ) * δ) =
        ‖(1 : 𝔸)‖ * (2 ^ n * A / δ) ^ (j + 1) / (j + 1).factorial := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rwa [h1, h2] at h

/-- The bounds of the iterated integrals. -/
def termBound (𝔸 : Type*) [NormedRing 𝔸] (M : ℝ) (j : ℕ) : ℝ := ‖(1 : 𝔸)‖ * M ^ j / j.factorial

omit [NormedAlgebra ℝ 𝔸] in
theorem summable_termBound (M : ℝ) : Summable (termBound 𝔸 M) :=
  ((Real.summable_pow_div_factorial M).mul_left ‖(1 : 𝔸)‖).congr fun _ => (mul_div_assoc ..).symm

theorem norm_pastTerm_le (hU : IsOpen U) (ha : HasExpBound (Iio T ×ˢ U) n A δ a) (hA : 0 ≤ A)
    (hδ : 0 < δ) {S : ℝ} (j : ℕ) {k : ℕ} (hk : k ≤ n) {p : ℝ × E} (hp : p ∈ Iio T ×ˢ U)
    (hS : p.1 ≤ S) : ‖iteratedFDeriv ℝ k (pastTerm a j) p‖ ≤
      termBound 𝔸 (2 ^ n * A / δ * Real.exp (δ * S)) j := by
  have h : Real.exp (j * δ * p.1) ≤ Real.exp (δ * S) ^ j := by
    rw [← Real.exp_nat_mul, mul_assoc]
    gcongr
  refine ((hasExpBound_pastTerm hU ha hA hδ j).norm_le k hk p hp).trans ?_
  rw [termBound, mul_pow, ← mul_assoc, div_mul_eq_mul_div]
  gcongr

theorem summable_pastTerm (hU : IsOpen U) (ha : HasExpBound (Iio T ×ˢ U) n A δ a) (hA : 0 ≤ A)
    (hδ : 0 < δ) [CompleteSpace 𝔸] {p : ℝ × E} (hp : p ∈ Iio T ×ˢ U) :
    Summable fun j => pastTerm a j p :=
  .of_norm_bounded (summable_termBound _) fun j => by
    simpa using norm_pastTerm_le hU ha hA hδ j (Nat.zero_le n) hp le_rfl

variable [CompleteSpace 𝔸]

/-- The sum of the iterated integrals solves the equation. -/
theorem hasDerivAt_tsum_pastTerm (hU : IsOpen U) (ha : HasExpBound (Iio T ×ˢ U) n A δ a)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hn : 1 ≤ n) {p : ℝ × E} (hp : p ∈ Iio T ×ˢ U) :
    HasDerivAt (fun s => ∑' j, pastTerm a j (s, p.2)) (a p * ∑' j, pastTerm a j p) p.1 := by
  let g' : ℕ → ℝ → 𝔸 := fun j s => j.casesOn 0 fun j => a (s, p.2) * pastTerm a j (s, p.2)
  let b : ℕ → ℝ := fun j => j.casesOn 0 fun j =>
    A * Real.exp (δ * T) * termBound 𝔸 (2 ^ n * A / δ * Real.exp (δ * T)) j
  have hb : Summable b := (summable_nat_add_iff 1).1 ((summable_termBound _).mul_left _)
  have hb' : ∀ j, ∀ s ∈ Iio T, ‖g' j s‖ ≤ b j := fun j s hs => by
    cases j with
    | zero => simp [g', b]
    | succ j =>
      have h1 := ha.norm_le 0 (Nat.zero_le n) (s, p.2) ⟨hs, hp.2⟩
      have h2 := norm_pastTerm_le hU ha hA hδ j (Nat.zero_le n) (p := (s, p.2)) ⟨hs, hp.2⟩
        (le_of_lt hs)
      rw [norm_iteratedFDeriv_zero] at h1 h2
      refine (norm_mul_le _ _).trans (mul_le_mul (h1.trans ?_) h2 (norm_nonneg _) (by positivity))
      have : s ≤ T := le_of_lt hs
      gcongr
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun j s => pastTerm a j (s, p.2)) (g' := g') hb
    isOpen_Iio isPreconnected_Iio (fun j s hs => ?_) hb' hp.1 (summable_pastTerm hU ha hA hδ hp)
    hp.1
  · refine h.congr_deriv ?_
    rw [(Summable.of_norm_bounded hb fun j => hb' j p.1 hp.1).tsum_eq_zero_add]
    exact (zero_add _).trans ((summable_pastTerm hU ha hA hδ hp).tsum_mul_left (a p))
  · cases j with
    | zero => exact hasDerivAt_const s 1
    | succ j =>
      exact (ha.mul (isOpen_Iio.prod hU) (hasExpBound_pastTerm hU ha hA hδ j) hA
        (by positivity)).hasDerivAt_pastIntegral hU (by positivity) hn (p := (s, p.2)) ⟨hs, hp.2⟩

/-- The sum of the iterated integrals is smooth, and tends to `1` exponentially with its
derivatives. -/
theorem exists_norm_iteratedFDeriv_tsum_le (hU : IsOpen U) (ha : HasExpBound (Iio T ×ˢ U) n A δ a)
    (hA : 0 ≤ A) (hδ : 0 < δ) :
    ContDiffOn ℝ n (fun p => ∑' j, pastTerm a (j + 1) p) (Iio T ×ˢ U) ∧
      ∃ B, ∀ k ≤ n, ∀ p ∈ Iio T ×ˢ U, p.1 ≤ 0 →
        ‖iteratedFDeriv ℝ k (fun p => ∑' j, pastTerm a (j + 1) p) p‖ ≤ B * Real.exp (δ * p.1) := by
  have hO : IsOpen (Iio T ×ˢ U) := isOpen_Iio.prod hU
  have hint (M : ℝ) (hM : 0 ≤ M) : Integrable (fun j => termBound 𝔸 M (j + 1)) Measure.count :=
    integrable_count_iff.2 (((summable_nat_add_iff 1).2 (summable_termBound M)).norm)
  have h1 : ∀ᵐ j ∂(Measure.count : Measure ℕ),
      ContDiffOn ℝ n (pastTerm a (j + 1)) (Iio T ×ˢ U) :=
    Eventually.of_forall fun j => (hasExpBound_pastTerm hU ha hA hδ (j + 1)).contDiffOn
  have h2 : ∀ k ≤ n, ∀ p ∈ Iio T ×ˢ U, AEStronglyMeasurable (fun j =>
      iteratedFDeriv ℝ k (pastTerm a (j + 1)) p) (Measure.count : Measure ℕ) := fun _ _ _ _ =>
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  have h3 : ∀ k ≤ n, Integrable (fun j =>
      termBound 𝔸 (2 ^ n * A / δ * Real.exp (δ * T)) (j + 1)) Measure.count :=
    fun _ _ => hint _ (by positivity)
  have h4 : ∀ k ≤ n, ∀ᵐ j ∂(Measure.count : Measure ℕ), ∀ p ∈ Iio T ×ˢ U,
      ‖iteratedFDeriv ℝ k (pastTerm a (j + 1)) p‖ ≤
        termBound 𝔸 (2 ^ n * A / δ * Real.exp (δ * T)) (j + 1) := fun k hk =>
    Eventually.of_forall fun j p hp => norm_pastTerm_le hU ha hA hδ (j + 1) hk hp (le_of_lt hp.1)
  have he : EqOn (fun p => ∑' j, pastTerm a (j + 1) p)
      (fun p => ∫ j, pastTerm a (j + 1) p ∂Measure.count) (Iio T ×ˢ U) := fun p hp => by
    have h5 : Integrable (fun j => pastTerm a (j + 1) p) Measure.count :=
      (h3 0 n.zero_le).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable <|
        (h4 0 n.zero_le).mono fun j h => by simpa using h p hp
    simp [integral_countable h5]
  refine ⟨(hasFTaylorSeriesUpToOn_integral hO h1 h2 h3 h4).contDiffOn.congr he,
    ∫ j, termBound 𝔸 (2 ^ n * A / δ) (j + 1) ∂Measure.count, fun k hk p hp ht => ?_⟩
  rw [((he.eventuallyEq_of_mem (hO.mem_nhds hp)).iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_integral hO h1 h2 h3 h4 hk hp, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hint _ (by positivity)).mul_const _)
    (Eventually.of_forall fun j => ?_)
  refine (norm_pastTerm_le hU ha hA hδ (j + 1) hk hp le_rfl).trans ?_
  rw [termBound, termBound, mul_pow, ← mul_assoc, mul_div_right_comm]
  gcongr
  exact pow_le_of_le_one (by positivity) (Real.exp_le_one_iff.2
    (mul_nonpos_of_nonneg_of_nonpos hδ.le ht)) j.succ_ne_zero

end Series

variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential bounds for nonpositive times give one for all times up to a given one. -/
theorem exists_hasExpBound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V K : Set E}
    (hV : IsOpen V) (hKV : K ⊆ V) (hK : IsCompact K) {a : ℝ × E → W}
    (ha : ContDiffOn ℝ ∞ a (univ ×ˢ V))
    (hd : ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ t ≤ 0, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m a (t, x)‖ ≤ C * Real.exp (δ * t)) (n : ℕ) (T : ℝ) :
    ∃ A ≥ 0, ∃ δ > 0, HasExpBound (Iio T ×ˢ interior K) n A δ a := by
  have hO : IsOpen (univ ×ˢ V : Set (ℝ × E)) := isOpen_univ.prod hV
  choose C δ hδ hC using hd
  have hB : ∀ k : ℕ, ∃ B, ∀ p ∈ Icc 0 T ×ˢ K, ‖iteratedFDeriv ℝ k a p‖ ≤ B := fun k => by
    refine (isCompact_Icc.prod hK).exists_bound_of_continuousOn (ContinuousOn.mono ?_
      (prod_mono (subset_univ _) hKV))
    exact (ha.continuousOn_iteratedFDerivWithin (mod_cast le_top) hO.uniqueDiffOn).congr
      fun p hp => (iteratedFDerivWithin_of_isOpen k hO hp).symm
  choose B hB using hB
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  refine ⟨∑ k ∈ Finset.range (n + 1), (|C k| + |B k|), by positivity,
    (Finset.range (n + 1)).inf' hne δ, (Finset.lt_inf'_iff _).2 fun k _ => hδ k,
    (ha.of_le (mod_cast le_top)).mono (prod_mono (subset_univ _) (interior_subset.trans hKV)),
    fun k hk p hp => ?_⟩
  have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  have h1 : |C k| + |B k| ≤ ∑ k ∈ Finset.range (n + 1), (|C k| + |B k|) :=
    Finset.single_le_sum (f := fun k => |C k| + |B k|) (fun k _ => by positivity) hk'
  have h2 : (Finset.range (n + 1)).inf' hne δ ≤ δ k := Finset.inf'_le _ hk'
  have h3 : 0 < (Finset.range (n + 1)).inf' hne δ := (Finset.lt_inf'_iff _).2 fun k _ => hδ k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  rcases le_total p.1 0 with ht | ht
  · refine (hC k p.1 ht p.2 (interior_subset hp.2)).trans (mul_le_mul ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_right h2 ht)) (Real.exp_pos _).le (by positivity))
  · refine (hB k p ⟨⟨ht, le_of_lt hp.1⟩, interior_subset hp.2⟩).trans (((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg h3.le ht))))

variable [FiniteDimensional ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Transport from the time `-∞`.**  If `a` decays exponentially with all derivatives towards
`-∞`, the equation `∂u/∂t = a u` has a solution with limit `1` there; it is smooth in all variables
and tends to its limit exponentially with all derivatives. -/
theorem exists_transport_of_exp_decay {V : Set E} (hV : IsOpen V) {a : ℝ × E → 𝔸}
    (ha : ContDiffOn ℝ ∞ a (univ ×ˢ V))
    (hd : ∀ K ⊆ V, IsCompact K → ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ t ≤ 0, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m a (t, x)‖ ≤ C * Real.exp (δ * t)) :
    ∃ u : ℝ × E → 𝔸, ContDiffOn ℝ ∞ u (univ ×ˢ V) ∧
      (∀ t, ∀ x ∈ V, HasDerivAt (fun s => u (s, x)) (a (t, x) * u (t, x)) t) ∧
      ∀ K ⊆ V, IsCompact K → ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ t ≤ 0, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun p => u p - 1) (t, x)‖ ≤ C * Real.exp (δ * t) := by
  refine ⟨fun p => 1 + ∑' j, pastTerm a (j + 1) p, contDiffOn_infty.2 fun n => ?_,
    fun t x hx => ?_, fun K hKV hK m => ?_⟩
  · rintro ⟨t, x⟩ ⟨-, hx : x ∈ V⟩
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset hV hx
    obtain ⟨A, hA, δ, hδ, h⟩ := exists_hasExpBound hV hKV hK ha (hd K hKV hK) n (t + 1)
    exact (contDiffAt_const.add ((exists_norm_iteratedFDeriv_tsum_le isOpen_interior h hA hδ).1
      |>.contDiffAt ((isOpen_Iio.prod isOpen_interior).mem_nhds
        (show (t, x) ∈ Iio (t + 1) ×ˢ interior K from ⟨lt_add_one t, hxK⟩)))).contDiffWithinAt
  · obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset hV hx
    obtain ⟨A, hA, δ, hδ, h⟩ := exists_hasExpBound hV hKV hK ha (hd K hKV hK) 1 (t + 1)
    have h1 : ∀ s < t + 1, 1 + ∑' j, pastTerm a (j + 1) (s, x) = ∑' j, pastTerm a j (s, x) :=
      fun s hs => ((summable_pastTerm isOpen_interior h hA hδ
        (p := (s, x)) ⟨hs, hxK⟩).tsum_eq_zero_add).symm
    have h2 := hasDerivAt_tsum_pastTerm isOpen_interior h hA hδ le_rfl (p := (t, x))
      ⟨lt_add_one t, hxK⟩
    rw [← h1 t (lt_add_one t)] at h2
    exact h2.congr_of_eventuallyEq ((eventually_lt_nhds (lt_add_one t)).mono h1)
  · obtain ⟨K', hK', hKK', hKV'⟩ := exists_compact_between hK hV hKV
    obtain ⟨A, hA, δ, hδ, h⟩ := exists_hasExpBound hV hKV' hK' ha (hd K' hKV' hK') m 1
    obtain ⟨B, hB⟩ := (exists_norm_iteratedFDeriv_tsum_le isOpen_interior h hA hδ).2
    refine ⟨B, δ, hδ, fun t ht x hx => ?_⟩
    simpa only [add_sub_cancel_left] using
      hB m le_rfl (t, x) ⟨ht.trans_lt zero_lt_one, hKK' hx⟩ ht

end FurtherProofs.InstantonKnot
