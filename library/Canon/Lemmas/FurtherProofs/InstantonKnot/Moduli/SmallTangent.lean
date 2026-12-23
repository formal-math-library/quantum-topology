/-
Solutions with energy far out have tangent vectors which are small elsewhere.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SolutionVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.RegularDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearTangent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Places
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.QuietEnergy

/-!
# Small tangent vectors

A solution on a four-manifold with ends has much energy in a window far out on an end.  Then its
velocity there, cut off where it is small, is almost a tangent vector.  So there is a unit tangent
vector which is exponentially small in the distance from this window.

## Main definitions

* `FurtherProofs.InstantonKnot.IsWindowCut j d ψ`: functions of the time which cut off at the
  distance `d` from a window.
* `FurtherProofs.InstantonKnot.turningTimes ψ q`: the times near which the function `ψ` is not
  constant.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isWindowCut`: the velocity, cut off.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasRegularLimits.exists_hasTangentNear`:
  solutions with much energy far out.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The times up to the distance `q` from which the function `ψ` of the time is not constant. -/
def turningTimes (ψ : ℝ → ℝ) (q : ℕ) : Set ℝ := {t | ∃ t', |t' - t| ≤ q ∧ ψ t' ≠ ψ t}

/-- A smooth function of the time which is constant outside of two windows of length one. -/
private theorem exists_step (a b : ℝ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ t, ψ t ∈ Icc 0 1) ∧ (∀ t ∉ Icc a (b + 1), ψ t = 0) ∧ (∀ t ∈ Icc (a + 1) b, ψ t = 1) ∧
      (∀ t, |deriv ψ t| ≤ 2) ∧ ∀ q : ℕ,
        turningTimes ψ q ⊆ Ico (a - q) (a + 1 + q) ∪ Ico (b - q) (b + 1 + q) := by
  let s := Real.smoothTransition
  have hs0 {t : ℝ} (h : t ≤ 0) : s t = 0 := Real.smoothTransition.zero_of_nonpos h
  have hs1 {t : ℝ} (h : 1 ≤ t) : s t = 1 := Real.smoothTransition.one_of_one_le h
  have hs (t : ℝ) : s t ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hd (t : ℝ) : deriv s t ∈ Icc 0 2 :=
    ⟨Real.smoothTransition.monotone.deriv_nonneg, Real.deriv_smoothTransition_le_two t⟩
  let ψ (t : ℝ) : ℝ := s (t - a) * s (b + 1 - t)
  have hψ : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have h0 {t : ℝ} (h : t ≤ a ∨ b + 1 ≤ t) : ψ t = 0 := by
    rcases h with h | h
    · simp [ψ, hs0 (sub_nonpos.2 h)]
    · simp [ψ, hs0 (sub_nonpos.2 h)]
  have h1 {t : ℝ} (h : t ∈ Icc (a + 1) b) : ψ t = 1 := by
    simp only [ψ]
    rw [hs1 (by linarith [h.1]), hs1 (by linarith [h.2]), mul_one]
  have hD (t : ℝ) :
      deriv ψ t = deriv s (t - a) * s (b + 1 - t) - s (t - a) * deriv s (b + 1 - t) := by
    have h2 (t : ℝ) : HasDerivAt s (deriv s t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
    have h3 := ((h2 (t - a)).comp t ((hasDerivAt_id t).sub_const a)).mul
      ((h2 (b + 1 - t)).comp t ((hasDerivAt_id t).const_sub (b + 1)))
    refine h3.deriv.trans ?_
    simp only [Function.comp_apply, id]
    ring
  refine ⟨ψ, hψ, fun t => ⟨mul_nonneg (hs _).1 (hs _).1, mul_le_one₀ (hs _).2 (hs _).1 (hs _).2⟩,
    fun t ht => h0 ?_, fun t => h1, fun t => ?_, fun q t ⟨t', ht, hne⟩ => ?_⟩
  · by_contra! h
    exact ht ⟨h.1.le, h.2.le⟩
  · have h2 := mul_nonneg (hd (t - a)).1 (hs (b + 1 - t)).1
    have h3 := mul_nonneg (hs (t - a)).1 (hd (b + 1 - t)).1
    have h4 := mul_le_mul (hd (t - a)).2 (hs (b + 1 - t)).2 (hs _).1 zero_le_two
    have h5 := mul_le_mul (hs (t - a)).2 (hd (b + 1 - t)).2 (hd _).1 zero_le_one
    rw [hD, abs_le]
    constructor <;> linarith
  · obtain ⟨h2, h3⟩ := abs_le.1 ht
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    by_contra h
    refine hne ?_
    rcases lt_or_ge t (a - q) with h4 | h4
    · rw [h0 (.inl (by linarith)), h0 (.inl (by linarith))]
    have h5 : a + 1 + q ≤ t := not_lt.1 fun h5 => h (.inl ⟨h4, h5⟩)
    rcases lt_or_ge t (b - q) with h6 | h6
    · rw [h1 ⟨by linarith, by linarith⟩, h1 ⟨by linarith, by linarith⟩]
    · have h7 : b + 1 + q ≤ t := not_lt.1 fun h7 => h (.inr ⟨h6, h7⟩)
      rw [h0 (.inr (by linarith)), h0 (.inr (by linarith))]

/-- The length of a form of square norm `e`, and the distance from which on an exponential is less
than half of it. -/
theorem exists_small_constants {e : ℝ≥0∞} (he : 0 < e) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s ^ 2 ≤ e ∧
      ∃ D : ℕ, ∀ d : ℕ, D ≤ d → C * Real.exp (-δ * d) ≤ s / 2 := by
  have h1 : min e 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hs := Real.sqrt_pos.2 (ENNReal.toReal_pos (lt_min he one_pos).ne' h1)
  refine ⟨_, hs, ?_, ?_⟩
  · rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal h1]
    exact min_le_left _ _
  · have h2 : Tendsto (fun d : ℕ => C * Real.exp (-(δ * d))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)).const_mul C
    simpa using eventually_atTop.1 (h2.eventually_le_const (by simpa using half_pos hs))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {R : ℝ}

/-- The smooth function `ψ` of the time is one in the window from `j` to `j + 1` and zero from the
distance `d` on. -/
structure IsWindowCut (j d : ℕ) (ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  mem_Icc (t : ℝ) : ψ t ∈ Icc 0 1
  eq_zero {t : ℝ} : t ∉ Icc (j - d : ℝ) (j + 1 + d) → ψ t = 0
  eq_one {t : ℝ} : t ∈ Icc (j : ℝ) (j + 1) → ψ t = 1

namespace QuaternionBundle.Ends

omit [BoundarylessManifold I M] [T2Space M] [J.Boundaryless] [Finite κ] in
/-- The energy in successive windows of length one. -/
private theorem lintegral_piece_le_mul (W : F.Ends N ε) {A : M → FormSpace} {k : κ} {a : ℝ}
    {X : ℝ≥0∞} : ∀ n : ℕ, (∀ i < n, ∫⁻ x in W.piece k (Ico (a + i) (a + i + 1)),
      F.endDensity W.time A x ∂T.volume ≤ X) →
        ∫⁻ x in W.piece k (Ico a (a + n)), F.endDensity W.time A x ∂T.volume ≤ n * X
  | 0, _ => by simp [piece]
  | n + 1, h => by
    refine (lintegral_mono_set fun x hx => ?_).trans ((lintegral_union_le _ _ _).trans
      ((add_le_add (lintegral_piece_le_mul W n fun i hi => h i (hi.trans n.lt_succ_self))
        (h n n.lt_succ_self)).trans_eq ?_))
    · rcases lt_or_ge (W.time x) (a + n) with h1 | h1
      · exact .inl ⟨hx.1, hx.2.1, h1⟩
      · refine .inr ⟨hx.1, h1, hx.2.2.trans_eq ?_⟩
        push_cast
        ring
    · push_cast
      ring

/-- **The velocity of a solution on an end, cut off** in windows with little energy on both sides of
a given one. -/
theorem exists_isWindowCut (hR : 0 ≤ R) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ m q : ℕ, ∃ δ > 0, ∃ C > 0, ∃ D : ℕ, ∀ (Z : Set κ) (t₀ : ℝ) A S,
      F.IsConnection A → (∀ x ∈ W.beforeOn Z t₀, P.equation A x = 0) →
      W.IsQuietBefore Z t₀ A S e → S.card ≤ m → ∀ (k : κ) (j d : ℕ), D ≤ d → D + d ≤ j →
        (k ∈ Z → j + d + 2 ≤ t₀) → ∃ ψ, IsWindowCut j d ψ ∧ F.IsConnection (W.cutVelocity k ψ A) ∧
          HasCompactSupport (W.cutVelocity k ψ A) ∧
            ∫⁻ x in W.piece k (turningTimes ψ q), F.endDensity W.time A x ∂T.volume ≤
              ENNReal.ofReal (C * Real.exp (-δ * d)) ^ 2 ∧
                eLpNorm (fun x => F.deformation A (W.cutVelocity k ψ A) x +
                  P.deriv A (W.cutVelocity k ψ A) x) 2 T.volume ≤
                    ENNReal.ofReal (C * Real.exp (-δ * d)) := by
  obtain ⟨e, he, δ, hδ, C, hC, r, h⟩ := exists_lintegral_piece_le hP hN hc
  obtain ⟨R', hv⟩ := exists_cutVelocity hR hP
  refine ⟨e, he, fun m q => ⟨δ / (4 * (m + 1)), by positivity,
    √(8 * (2 * q + 3) * (C * Real.exp ((q + 4) * δ))), by positivity,
    ⌈max r (R' + 1)⌉₊ + (m + 1) * (⌈r⌉₊ + 2 * q + 10),
    fun Z t₀ A S hA hA0 hS hm k j d hd hdj hdt => ?_⟩⟩
  set L := d / (m + 1)
  have hL : (m + 1) * L ≤ d := Nat.mul_div_le d (m + 1)
  have hL' : ⌈r⌉₊ + 2 * q + 10 ≤ L := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).2 (by
    rw [mul_comm]
    exact (Nat.le_add_left _ _).trans hd)
  obtain ⟨a, ha, haL, haS⟩ := exists_forall_notMem hm k (j - d) L
  obtain ⟨b, hb, hbL, hbS⟩ := exists_forall_notMem hm k (j + 1) L
  have hr : max r (R' + 1) ≤ (j - d : ℕ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  set X := C * Real.exp ((q + 4) * δ) * Real.exp (-(δ / (4 * (m + 1))) * d) ^ 2
  -- the energy in the middle of a piece without loud windows
  have hen {a : ℕ} (ha : j - d ≤ a) (haL : a + L ≤ j + 1 + d)
      (haS : ∀ n ∈ Ico a (a + L), (k, n) ∉ S) :
      ∫⁻ x in W.piece k (Ico (a + (L / 2 : ℕ) - (q + 1 : ℕ)) (a + (L / 2 : ℕ) + 1 + (q + 1 : ℕ))),
        F.endDensity W.time A x ∂T.volume ≤ (2 * q + 3 : ℕ) * ENNReal.ofReal X := by
    have h1 : r + 2 * q + 10 ≤ L := by
      have : ((⌈r⌉₊ + 2 * q + 10 : ℕ) : ℝ) ≤ L := Nat.cast_le.2 hL'
      push_cast at this
      linarith [Nat.le_ceil r]
    have h0 : (2 * q + 10 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * q + 10 ≤ L)
    have h2 : (L : ℝ) ≤ 2 * (L / 2 : ℕ) + 1 := by exact_mod_cast (by omega : L ≤ 2 * (L / 2) + 1)
    have h3 : (2 * (L / 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * (L / 2) ≤ L)
    have haL' : (a + L : ℝ) ≤ j + 1 + d := by exact_mod_cast haL
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    refine le_of_eq_of_le ?_ (lintegral_piece_le_mul W (A := A) (k := k)
      (a := a + (L / 2 : ℕ) - (q + 1 : ℕ)) _ fun i hi => ?_)
    · congr 4
      push_cast
      ring
    have h4 : (i : ℝ) ≤ 2 * q + 2 := by exact_mod_cast (by omega : i ≤ 2 * q + 2)
    refine (h Z t₀ A S hA hA0 hS k a (a + L - 1) ((le_max_left _ _).trans
      (hr.trans (Nat.cast_le.2 ha))) (by linarith) (fun hk => by linarith [hdt hk]) (fun n hn => ?_)
      (a + (L / 2 : ℕ) - (q + 1 : ℕ) + i) (by push_cast; linarith) (by push_cast; linarith)).trans
        (ENNReal.ofReal_le_ofReal ?_)
    · by_contra! h5
      refine haS n ⟨by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h5.1), ?_⟩ hn
      have : (n : ℝ) + 1 ≤ (a + L : ℕ) := by push_cast; linarith [h5.2]
      exact_mod_cast this
    · simp only [X]
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
      have h5 : (d : ℝ) / (m + 1) ≤ L + 1 := by
        rw [div_le_iff₀' (by positivity)]
        exact_mod_cast (Nat.lt_mul_div_succ d (Nat.succ_pos m)).le
      have h6 : (L : ℝ) / 2 - q - 3 ≤ min (a + (L / 2 : ℕ) - (q + 1 : ℕ) + i - a : ℝ)
          (a + L - 1 - (a + (L / 2 : ℕ) - (q + 1 : ℕ) + i + 1)) := by
        push_cast
        exact le_min (by linarith) (by linarith)
      have h7 : (q + 4) * δ + (2 : ℕ) * (-(δ / (4 * (m + 1))) * d) =
          δ * (q + 4 - d / (m + 1) / 2) := by
        field_simp
        ring
      rw [h7]
      nlinarith
  have ha' : (j - d : ℝ) ≤ a := by
    rw [← Nat.cast_sub (by omega)]
    exact Nat.cast_le.2 ha
  have haL' : (a + (L / 2 : ℕ) + 1 : ℝ) ≤ j := by
    exact_mod_cast (by omega : a + L / 2 + 1 ≤ j)
  have hb' : (j + 1 : ℝ) ≤ b + (L / 2 : ℕ) := by exact_mod_cast (by omega : j + 1 ≤ b + L / 2)
  have hbL' : (b + (L / 2 : ℕ) + 1 : ℝ) ≤ j + 1 + d := by
    exact_mod_cast (by omega : b + L / 2 + 1 ≤ j + 1 + d)
  have hL0 : (0 : ℝ) ≤ (L / 2 : ℕ) := Nat.cast_nonneg _
  obtain ⟨ψ, hψ, hψI, hψ0, hψ1, hψ2, hψ3⟩ :=
    exists_step (a + (L / 2 : ℕ)) (b + (L / 2 : ℕ))
  obtain ⟨hvF, hvc, hvD⟩ := hv hA k (by
    have := (le_max_right _ _).trans (hr.trans (Nat.cast_le.2 ha))
    linarith : R' < a + (L / 2 : ℕ)) (by linarith : b + (L / 2 : ℕ) + 1 < (j + d + 2 : ℝ))
      (fun x hx => hA0 x (W.piece_subset_beforeOn (fun hk t ht => (mem_Iio.1 ht).trans_le (hdt hk))
        hx)) hψ hψ0
  -- the energy where the function is not constant
  have hE : 4 * ∫⁻ x in W.piece k (turningTimes ψ (q + 1)), F.endDensity W.time A x ∂T.volume ≤
      ENNReal.ofReal (√(8 * (2 * q + 3) * (C * Real.exp ((q + 4) * δ))) *
        Real.exp (-(δ / (4 * (m + 1))) * d)) ^ 2 := by
    refine (mul_le_mul_right ((lintegral_mono_set (t := W.piece k _ ∪ W.piece k _) fun x hx =>
      (hψ3 (q + 1) hx.2).imp (And.intro hx.1) (And.intro hx.1)).trans ((lintegral_union_le _ _
        _).trans (add_le_add (hen ha (by omega) haS) (hen (by omega) (by omega) hbS)))) 4).trans_eq
          ?_
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by positivity), ← two_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [X]
    push_cast
    ring
  have hturn {q q' : ℕ} (h : q ≤ q') : turningTimes ψ q ⊆ turningTimes ψ q' :=
    fun t ⟨t', ht, h'⟩ => ⟨t', ht.trans (Nat.cast_le.2 h), h'⟩
  refine ⟨ψ, ⟨hψ, hψI, fun h => hψ0 _ fun h' => h ⟨ha'.trans (by linarith [h'.1]),
    h'.2.trans hbL'⟩, fun h => hψ1 _ ⟨haL'.trans h.1, h.2.trans hb'⟩⟩, hvF, hvc, ?_, ?_⟩
  · exact (lintegral_mono_set (inter_subset_inter_right _ (preimage_mono (hturn q.le_succ)))).trans
      ((le_mul_of_one_le_left' (by norm_num)).trans hE)
  · rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq, lintegral_congr_ae
      (hvD.mono fun x hx => (congrArg (· ^ 2) hx).trans (enorm_cutVelocity_sq ..))]
    refine (lintegral_mono fun x => ?_).trans ((lintegral_indicator_le _ _).trans
      ((lintegral_const_mul' _ _ ENNReal.ofNat_ne_top).trans_le hE))
    by_cases hx : x ∈ W.piece k (turningTimes ψ (q + 1))
    · rw [indicator_of_mem hx]
      refine (indicator_le_self _ _ x).trans (mul_le_mul_left ?_ _)
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_ofNat]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [hψ2 (W.time x), abs_nonneg (deriv ψ (W.time x))]
    · refine (indicator_apply_eq_zero.2 fun hxt => ?_).trans_le (zero_le)
      have h1 : ψ =ᶠ[𝓝 (W.time x)] fun _ => ψ (W.time x) := by
        filter_upwards [Metric.ball_mem_nhds (W.time x) one_pos] with t ht
        by_contra h
        refine hx ⟨hxt, hturn (Nat.le_add_left 1 q) ⟨t, ?_, h⟩⟩
        rw [Nat.cast_one]
        exact (Metric.mem_ball.1 ht).le
      rw [h1.deriv_eq, deriv_const]
      simp

variable {k : κ} {j d : ℕ} {ψ : ℝ → ℝ} {A : M → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [J.Boundaryless] [Finite κ] in
/-- The cut-off velocity far from the window. -/
theorem cutVelocity_eq_zero (hψ : IsWindowCut j d ψ) {x : M}
    (hx : x ∉ W.piece k (Icc (j - d) (j + 1 + d))) : W.cutVelocity k ψ A x = 0 :=
  indicator_apply_eq_zero.2 fun h => by rw [hψ.eq_zero fun h' => hx ⟨h, h'⟩, zero_smul]

omit [BoundarylessManifold I M] [T2Space M] [J.Boundaryless] [Finite κ] in
/-- The norm of the cut-off velocity is large if there is much energy in the window. -/
theorem le_eLpNorm_cutVelocity (hψ : IsWindowCut j d ψ) {s : ℝ} {e : ℝ≥0∞}
    (hs : ENNReal.ofReal s ^ 2 ≤ e)
    (he : e < ∫⁻ x in W.piece k (Ico j (j + 1)), F.endDensity W.time A x ∂T.volume) :
    ENNReal.ofReal s ≤ eLpNorm (W.cutVelocity k ψ A) 2 T.volume := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq]
  refine hs.trans (he.le.trans ((setLIntegral_mono' ((W.endAt k).map.open_target.measurableSet.inter
    (W.isEndSystem.contMDiff.continuous.measurable measurableSet_Ico)) fun x hx => ?_).trans
      (setLIntegral_le_lintegral _ _)))
  rw [enorm_cutVelocity_sq, indicator_of_mem hx.1, hψ.eq_one ⟨hx.2.1, hx.2.2.le⟩]
  simp

/-- **Small tangent vectors.**  A solution with much energy in a window far out has a unit tangent
vector which is exponentially small far from this window. -/
theorem HasRegularLimits.exists_hasTangentNear [SigmaCompactSpace M] {K : Set (M → FormSpace)}
    (hR : 0 ≤ R) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice)
    (hK : W.HasRegularLimits P K) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ e' ≤ e, 0 < e' → ∀ m : ℕ, ∃ δ > 0, ∃ C > 0, ∃ D : ℕ, ∀ A ∈ K,
      (∃ L, P.problem.IsLinearization ((), A) L) → ∀ S, W.IsQuietOff A S e' → S.card ≤ m →
        ∀ (k : κ) (j d : ℕ), D ≤ d → D + d ≤ j →
          e' < ∫⁻ x in W.piece k (Ico j (j + 1)), F.endDensity W.time A x ∂T.volume →
            P.HasTangentNear A (W.piece k (Icc (j - d) (j + 1 + d)))
              (ENNReal.ofReal (C * Real.exp (-δ * d))) := by
  obtain ⟨S₀, hS₀⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨e, he, h⟩ := exists_isWindowCut hR hP hN hc
  obtain ⟨c, hc'⟩ := hK.exists_hasDualBound hP hN hc (F.imaginaryForms.isEmbedded hS₀)
  refine ⟨e, he, fun e' hee' he' m => ?_⟩
  obtain ⟨δ, hδ, C, hC, D, h⟩ := h m 0
  obtain ⟨s, hs, hse, D', hD'⟩ := exists_small_constants he' hδ (c * C)
  refine ⟨δ, hδ, (c + 1) * C / (s / 2), by positivity, max D D',
    fun A hA hL S hS hm k j d hd hdj hj => ?_⟩
  have hA' := Perturbation.isSolution_iff.1 (hK.isSolution hA)
  obtain ⟨ψ, hψ, hv, hvc, -, hD⟩ := h ∅ 0 A S hA'.1 (fun x _ => congrFun hA'.2 x)
    (fun k j hj => (hS.isQuietBefore k j hj).trans hee') hm k j d ((le_max_left _ _).trans hd)
    ((add_le_add_left (le_max_left _ _) d).trans hdj) (notMem_empty k).elim
  obtain ⟨w, hw, hw1, hw2⟩ := (W.isNearlyTangent ⟨hA'.1, hK.exists_norm_le hA⟩ (hc' A hA) hL hv hvc
    (le_eLpNorm_cutVelocity hψ hse hj) hD).hasTangentNear hs (by
      rw [← mul_assoc]
      exact hD' d ((le_max_right _ _).trans hd)) fun x => cutVelocity_eq_zero hψ
  refine ⟨w, hw, hw1, hw2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_mul_eq_mul_div, ← mul_assoc]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
