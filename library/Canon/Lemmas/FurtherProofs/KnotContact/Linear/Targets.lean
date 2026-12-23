/-
Maps of the punctured half plane that are exponentially small at the ends lie in weighted spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Decaying

/-!
# Exponentially small maps

A map of the half plane with punctures that is exponentially small in the strip coordinates of the
ends lies in `L⁴` for all small weights.  So do the admitted right-hand sides of a linear problem.

## Main results

* `KnotContact.DiscProblem.IsMarkedBy.sdiff_eq`: off the marked points there are no punctures.
* `KnotContact.exists_memLp_endWeight`: exponentially small maps.
* `KnotContact.exists_memLp_scale_smul`: right-hand sides.
-/

open MeasureTheory Set
open scoped ContDiff
open ScaledHalfPlane (IsMarking IsWeight area scale)

noncomputable section

namespace KnotContact

open Gluing (endWeight isWeight_endWeight)

/-- Off the marked points there are no punctures. -/
theorem DiscProblem.IsMarkedBy.sdiff_eq {P : DiscProblem} {X : Finset ℂ} (h : P.IsMarkedBy X) :
    upperHalf \ X = puncturedHalf P.puncture := by
  ext z
  refine and_congr_right fun hz => ⟨fun hzX i hi => hzX ?_, fun hzP hzX => ?_⟩
  · rw [hi]
    exact (h.2 _).2 ⟨i, rfl⟩
  · have h1 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (le_antisymm hz (h.1.2 z hzX))
    obtain ⟨i, hi⟩ := (h.2 z.re).1 (h1 ▸ hzX)
    exact hzP i (h1 ▸ congrArg _ hi)

/-- Points of the half plane in the strip coordinate about a real point. -/
theorem exists_exp_eq {z : ℂ} (hz : z ∈ upperHalf) {x : ℝ} (hx : z ≠ x) :
    ∃ w ∈ endStrip, z = x + Complex.exp w ∧ ‖z - x‖ = Real.exp w.re := by
  have h0 := sub_ne_zero.2 hx
  refine ⟨Complex.log (z - x), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Complex.log_im, Complex.arg_nonneg_iff, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hz
  · rw [Complex.log_im]
    exact Complex.arg_le_pi _
  · rw [Complex.exp_log h0, add_sub_cancel]
  · rw [Complex.log_re, Real.exp_log (norm_pos_iff.2 h0)]

/-- The weights are at most powers of the scale near the marked points and near infinity. -/
theorem exists_endWeight_le {X : Finset ℂ} (hX : IsMarking X) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ δ' : ℝ),
    ∀ z ∈ upperHalf \ (X : Set ℂ),
      endWeight X δ δ' z ≤ K ^ |δ'| * (min (scale X z) (scale X z)⁻¹)⁻¹ ^ (|δ| + 2 * |δ'|) := by
  obtain ⟨R, hR⟩ := (Bornology.IsBounded.subset_closedBall (X.finite_toSet.isBounded) (0 : ℂ))
  set N : ℝ := √X.card
  refine ⟨1 + 2 * (N ^ 2 + R ^ 2), by nlinarith [sq_nonneg N, sq_nonneg R], fun δ δ' z hz => ?_⟩
  have hs := ScaledHalfPlane.scale_pos hX.1 (z := z) hz.2
  obtain ⟨a, ha, hza⟩ := ScaledHalfPlane.exists_norm_sub_le hX.1 (z := z) hz.2
  set μ := (min (scale X z) (scale X z)⁻¹)⁻¹
  have hμ0 : 0 < min (scale X z) (scale X z)⁻¹ := lt_min hs (inv_pos.2 hs)
  have hμ1 : scale X z ≤ μ := by
    rw [← inv_inv (scale X z)]
    exact inv_anti₀ hμ0 (min_le_right _ _)
  have hμ2 : (scale X z)⁻¹ ≤ μ := inv_anti₀ hμ0 (min_le_left _ _)
  have hμ : 1 ≤ μ := by
    rcases le_total 1 (scale X z) with h | h
    · exact h.trans hμ1
    · exact ((one_le_inv₀ hs).2 h).trans hμ2
  have h1 : 1 + ‖z‖ ^ 2 ≤ (1 + 2 * (N ^ 2 + R ^ 2)) * μ ^ 2 := by
    have h2 : ‖z‖ ≤ N * μ + R := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub z a 0
      rw [sub_zero, sub_zero] at h3
      have h4 : ‖a‖ ≤ R := by simpa using hR ha
      exact h3.trans (add_le_add (hza.trans (mul_le_mul_of_nonneg_left hμ1 (by positivity))) h4)
    have h3 : ‖z‖ ^ 2 ≤ (N * μ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h2 2
    have h4 : 1 ≤ μ ^ 2 := one_le_pow₀ hμ
    nlinarith [sq_nonneg (N * μ - R), sq_nonneg R, mul_nonneg (sq_nonneg R) (sub_nonneg.2 h4)]
  have h2 : scale X z ^ (-δ) ≤ μ ^ |δ| := by
    rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg h, Real.rpow_neg hs.le, ← Real.inv_rpow hs.le]
      exact Real.rpow_le_rpow (by positivity) hμ2 h
    · rw [abs_of_nonpos h]
      exact Real.rpow_le_rpow hs.le hμ1 (neg_nonneg.2 h)
  have h3 : (1 + ‖z‖ ^ 2) ^ δ' ≤ (1 + 2 * (N ^ 2 + R ^ 2)) ^ |δ'| * μ ^ (2 * |δ'|) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖z‖]) (le_abs_self δ')).trans
      ((Real.rpow_le_rpow (by positivity) h1 (abs_nonneg δ')).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast μ 2,
      ← Real.rpow_mul (zero_le_one.trans hμ), Nat.cast_ofNat]
  refine (mul_le_mul h2 h3 (by positivity) (by positivity)).trans_eq ?_
  rw [Real.rpow_add (zero_lt_one.trans_le hμ)]
  ring

/-- **Exponentially small maps** lie in `L⁴` for all small weights. -/
theorem exists_memLp_endWeight {P : DiscProblem} {X : Finset ℂ} (hX : P.IsMarkedBy X) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E} (hg : ContinuousOn g (upperHalf \ X))
    (h : ∀ i, ∃ κ > (0 : ℝ), ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ -w.re →
      ‖g (P.puncture i + Complex.exp w)‖ ≤ C * Real.exp (κ * w.re))
    (h' : ∃ κ > (0 : ℝ), ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ w.re →
      ‖g (Complex.exp w)‖ ≤ C * Real.exp (-κ * w.re)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ δ', |δ'| < δ₀ → MemLp g 4 (area X (endWeight X δ δ')) := by
  obtain ⟨η, hη, C, hC⟩ := ScaledHalfPlane.exists_norm_le_min_scale hX.1 hg (fun a ha => by
    rcases (hX.1.2 a ha).lt_or_eq with h0 | h0
    · refine ⟨1, one_pos, 0, -a.im / 2, by linarith, fun z hz hza => ?_⟩
      have h1 := (Complex.abs_im_le_norm (z - a)).trans hza
      rw [Complex.sub_im] at h1
      linarith [le_abs_self (z.im - a.im), show 0 ≤ z.im from hz.1]
    · have h1 : ((a.re : ℝ) : ℂ) = a := Complex.ext rfl h0.symm
      obtain ⟨i, hi⟩ := (hX.2 a.re).1 (h1 ▸ ha)
      obtain ⟨κ, hκ, C, R, hC⟩ := h i
      refine ⟨κ, hκ, C, Real.exp (-R), Real.exp_pos _, fun z hz hza => ?_⟩
      obtain ⟨w, hw, hzw, hn⟩ := exists_exp_eq hz.1 (x := a.re) fun h => hz.2 (h.trans h1 ▸ ha)
      rw [h1] at hn
      rw [hn, Real.exp_le_exp] at hza
      have h2 := hC w hw (by linarith)
      rwa [← hi, ← hzw, mul_comm κ, Real.exp_mul, ← hn] at h2) (by
    obtain ⟨κ, hκ, C, R, hC⟩ := h'
    refine ⟨κ, hκ, C, Real.exp R, fun z hz hzR => ?_⟩
    have h0 : z ≠ (0 : ℝ) := fun h => by
      rw [h, Complex.ofReal_zero, norm_zero] at hzR
      exact (Real.exp_pos R).not_ge hzR
    obtain ⟨w, hw, hzw, hn⟩ := exists_exp_eq hz.1 h0
    rw [Complex.ofReal_zero, zero_add] at hzw
    rw [Complex.ofReal_zero, sub_zero] at hn
    rw [hn, Real.exp_le_exp] at hzR
    have h2 := hC w hw hzR
    rwa [← hzw, neg_mul, mul_comm κ, ← neg_mul, Real.exp_mul, Real.exp_neg, ← hn] at h2)
  obtain ⟨K, hK, hKw⟩ := exists_endWeight_le hX.1
  refine ⟨η / 4, by positivity, fun δ hδ δ' hδ' => ?_⟩
  obtain ⟨M, hM⟩ := isWeight_endWeight hX.1 δ δ'
  refine ScaledHalfPlane.memLp_area_of_norm_le hX.1 hM hg (C := K ^ |δ'| * |C|)
    (ε := η - (|δ| + 2 * |δ'|)) (by linarith [abs_of_pos hδ.1, hδ.2]) fun z hz => ?_
  have hs := ScaledHalfPlane.scale_pos hX.1.1 (z := z) hz.2
  have hμ : 0 < min (scale X z) (scale X z)⁻¹ := lt_min hs (inv_pos.2 hs)
  calc endWeight X δ δ' z * ‖g z‖
      ≤ K ^ |δ'| * (min (scale X z) (scale X z)⁻¹)⁻¹ ^ (|δ| + 2 * |δ'|) *
        (|C| * min (scale X z) (scale X z)⁻¹ ^ η) :=
        mul_le_mul (hKw δ δ' z hz) ((hC z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (by positivity))) (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [Real.rpow_sub hμ, Real.inv_rpow hμ.le]
        field_simp

/-- **Right-hand sides** lie in `L⁴` for all small weights. -/
theorem exists_memLp_scale_smul {P : DiscProblem} {X : Finset ℂ} (hX : P.IsMarkedBy X)
    {f : ℂ → Vec} (hf : f ∈ discTargets P.puncture) : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ δ', |δ'| < δ₀ →
      MemLp (fun z => scale X z • f z) 4 (area X (endWeight X δ δ')) := by
  obtain ⟨-, hf1, hf2, hf3⟩ := hf
  rw [← hX.sdiff_eq] at hf1
  have hs (z : ℂ) : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine exists_memLp_endWeight hX ((ScaledHalfPlane.continuousOn_scale hX.1).smul
    hf1.continuousOn) (fun i => ?_) ?_
  · obtain ⟨κ, hκ, C, R, h⟩ := hf2 i 0
    refine ⟨κ, hκ, C, R, fun w hw hwR => ?_⟩
    have h1 := h w hw (by linarith)
    rw [norm_iteratedFDerivWithin_zero, norm_smul, RCLike.norm_conj] at h1
    have h2 : scale X (P.puncture i + Complex.exp w) ≤ ‖Complex.exp w‖ := by
      simpa using ScaledHalfPlane.scale_le ((hX.2 (P.puncture i)).2 ⟨i, rfl⟩)
        (z := P.puncture i + Complex.exp w) (by simp)
    rw [norm_smul, Real.norm_of_nonneg (hs _)]
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (h1.trans_eq ?_)
    ring_nf
  · obtain ⟨κ, hκ, C, R, h⟩ := hf3 0
    obtain ⟨a, ha⟩ := hX.1.1
    refine ⟨κ, hκ, 2 * C, max R (‖a‖ + 1), fun w hw hwR => ?_⟩
    have h1 := h w hw (by linarith [(le_max_left _ _).trans hwR])
    rw [norm_iteratedFDerivWithin_zero, norm_smul, RCLike.norm_conj] at h1
    have h3 : ‖a‖ < ‖Complex.exp w‖ := by
      rw [Complex.norm_exp]
      linarith [(le_max_right _ _).trans hwR, Real.add_one_le_exp w.re]
    have h2 : scale X (Complex.exp w) ≤ 2 * ‖Complex.exp w‖ := by
      refine (ScaledHalfPlane.scale_le ha ?_).trans ((norm_sub_le _ _).trans (by linarith))
      rintro rfl
      exact h3.false
    rw [norm_smul, Real.norm_of_nonneg (hs _)]
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) zero_le_two
    ring_nf

end KnotContact

end
