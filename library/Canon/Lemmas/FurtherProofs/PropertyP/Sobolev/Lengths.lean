/-
Functions whose lengths change at most as fast as forms in `L⁴` lie in `L¹²`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Intertwining
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Kato

/-!
# Functions with a bound of the change of their lengths

In dimension four let the length of a function change at most as fast as a form in `L²`, for example
as its covariant derivative for a connection which preserves lengths.  Then the function lies in
`L⁴`, and if the form is also in `L⁴`, in `L¹²`.  The constants depend only on the constant of the
inequality of Sobolev, and the bounds pass to limits in `L²`: apply the inequality to the product of
the function and the square of its length.

## Main definition

* `FurtherProofs.PropertyP.IsLengthBound I e w Z`: the length of `w` changes at most as fast as
  the form `Z`.

## Main results

* `FurtherProofs.PropertyP.IsLengthBound.eLpNorm_four_sq_le`: the inequality of Sobolev.
* `FurtherProofs.PropertyP.eLpNorm_four_le_of_isLengthBound`: the bound in `L⁴`.
* `FurtherProofs.PropertyP.eLpNorm_twelve_le_of_isLengthBound`: the bound in `L¹²`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The estimate for the product with a function which is at most the square of the length. -/
private theorem eLpNorm_smul_le_of_le {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η : X → V} {ζ : X → W} {χ : X → ℝ} (hη : AEStronglyMeasurable η μ)
    (hζ : AEStronglyMeasurable ζ μ) (hχ : AEStronglyMeasurable χ μ)
    (hle : ∀ x, ‖χ x‖ ≤ ‖η x‖ ^ 2) (hfin : eLpNorm (χ • η) 4 μ ≠ ⊤) {K : ℝ≥0∞}
    (h : eLpNorm (χ • η) 4 μ ≤ K * (eLpNorm (χ • η) 2 μ + 3 * eLpNorm (χ • ζ) 2 μ)) :
    eLpNorm (χ • η) 4 μ ≤ K ^ 2 * (eLpNorm η 4 μ * (eLpNorm η 4 μ + 3 * eLpNorm ζ 4 μ) ^ 2) := by
  have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  set a := eLpNorm η 4 μ
  set z := eLpNorm ζ 4 μ
  set U := eLpNorm χ 4 μ
  have h1 : eLpNorm (χ • η) 4 μ ≤ K * (U * (a + 3 * z)) := by
    refine h.trans (mul_le_mul' le_rfl ?_)
    rw [mul_add, mul_left_comm]
    exact add_le_add (eLpNorm_smul_le_mul_eLpNorm hη hχ)
      (mul_le_mul' le_rfl (eLpNorm_smul_le_mul_eLpNorm hζ hχ))
  have h2 : U ^ 2 ≤ a * eLpNorm (χ • η) 4 μ := by
    have h3 : eLpNorm ((fun x => ‖η x‖) • (χ • η)) 2 μ ≤ a * eLpNorm (χ • η) 4 μ :=
      (eLpNorm_smul_le_mul_eLpNorm (hχ.smul hη) hη.norm).trans_eq
        (congrArg (· * _) (eLpNorm_norm η))
    refine le_trans ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_) h3
    calc (U ^ 2) ^ 2 = ∫⁻ x, ‖χ x‖ₑ ^ 4 ∂μ :=
          (pow_mul U 2 2).symm.trans (eLpNorm_pow_eq_lintegral χ μ 4)
      _ ≤ ∫⁻ x, ‖((fun x => ‖η x‖) • (χ • η)) x‖ₑ ^ 2 ∂μ := lintegral_mono fun x => ?_
      _ = _ := (eLpNorm_pow_eq_lintegral _ μ 2).symm
    have h4 : ‖χ x‖ₑ ≤ ‖η x‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hle x)
    calc ‖χ x‖ₑ ^ 4 = ‖χ x‖ₑ ^ 2 * ‖χ x‖ₑ ^ 2 := by ring
      _ ≤ ‖χ x‖ₑ ^ 2 * (‖η x‖ₑ ^ 2) ^ 2 := by gcongr
      _ = _ := by
        rw [Pi.smul_apply', Pi.smul_apply', enorm_smul, enorm_smul, enorm_norm]
        ring
  set Y := eLpNorm (χ • η) 4 μ
  have h3 : Y * Y ≤ K ^ 2 * (a * (a + 3 * z) ^ 2) * Y :=
    calc Y * Y ≤ K * (U * (a + 3 * z)) * (K * (U * (a + 3 * z))) := mul_le_mul' h1 h1
      _ = K ^ 2 * (U ^ 2 * (a + 3 * z) ^ 2) := by ring
      _ ≤ K ^ 2 * (a * Y * (a + 3 * z) ^ 2) := by gcongr
      _ = _ := by ring
  rcases eq_or_ne Y 0 with h0 | h0
  · exact h0.trans_le zero_le
  · exact (ENNReal.mul_le_mul_iff_left h0 hfin).1 h3

/-- Multiples by bounded functions which converge almost everywhere. -/
private theorem convergesInMean_smul {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℕ → X → V} {f : X → V} {c : ℕ → X → ℝ}
    {g : X → ℝ} {B : ℝ} (hF : ConvergesInMean 2 μ F f) (hc : ∀ n, AEStronglyMeasurable (c n) μ)
    (hB : ∀ n x, |c n x| ≤ B) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => c n x) atTop (𝓝 (g x))) :
    ConvergesInMean 2 μ (fun n x => c n x • F n x) fun x => g x • f x :=
  convergesInMean_clm_apply ENNReal.ofNat_ne_top
    (L := fun n x => c n x • ContinuousLinearMap.id ℝ V) (C := B) (fun n => (hc n).smul_const _)
    (fun n => ae_of_all _ fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hB n x))
    hF (hlim.mono fun x hx => hx.smul_const _)

/-- A smooth bounded function of the square of the length which grows at most like the square. -/
private structure IsMultiplier (c : ℝ → ℝ) (B : ℝ) : Prop where
  contDiffAt {s : ℝ} (hs : 0 ≤ s) : ContDiffAt ℝ ∞ c s
  nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ c s
  le {s : ℝ} (hs : 0 ≤ s) : c s ≤ B
  deriv_le {s : ℝ} (hs : 0 ≤ s) : |deriv c s * s| ≤ c s

private theorem IsMultiplier.continuous {c : ℝ → ℝ} {B : ℝ} (hc : IsMultiplier c B) (V : Type*)
    [NormedAddCommGroup V] : Continuous fun v : V => c (‖v‖ ^ 2) :=
  continuous_iff_continuousAt.2 fun v => (hc.contDiffAt (sq_nonneg ‖v‖)).continuousAt.comp
    (f := fun v : V => ‖v‖ ^ 2) (continuous_norm.pow 2).continuousAt

/-- Constants are multipliers. -/
private theorem isMultiplier_one : IsMultiplier (fun _ => 1) 1 :=
  ⟨fun _ => contDiffAt_const, fun _ => zero_le_one, fun _ => le_rfl, fun _ => by simp⟩

/-- The identity, cut at height `m`. -/
private def cutId (m s : ℝ) : ℝ := m * s / (m + s)

private theorem isMultiplier_cutId {m : ℝ} (hm : 0 < m) : IsMultiplier (cutId m) m where
  contDiffAt hs := (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add contDiffAt_id)
    (add_pos_of_pos_of_nonneg hm hs).ne'
  nonneg hs := by unfold cutId; positivity
  le hs := by
    rw [cutId, div_le_iff₀ (by positivity)]
    nlinarith
  deriv_le {s} hs := by
    have hpos : 0 < m + s := by positivity
    have h1 : HasDerivAt (cutId m) (m ^ 2 / (m + s) ^ 2) s :=
      (((hasDerivAt_id' s).const_mul m).fun_div ((hasDerivAt_id' s).const_add m)
        hpos.ne').congr_deriv (by ring)
    rw [h1.deriv, abs_of_nonneg (by positivity), cutId, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) hpos]
    nlinarith [mul_nonneg (mul_nonneg hm.le hs) (mul_nonneg hpos.le hs)]

/-- The cut functions tend to the identity. -/
private theorem tendsto_cutId (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => cutId (n + 1) s) atTop (𝓝 s) := by
  have h1 : Tendsto (fun n : ℕ => s / (1 + 1 / ((n : ℝ) + 1) * s)) atTop (𝓝 (s / (1 + 0 * s))) :=
    tendsto_const_nhds.div ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _).const_add 1)
      (by simp)
  rw [zero_mul, add_zero, div_one] at h1
  refine h1.congr fun n => ?_
  have h2 : (0 : ℝ) < n + 1 := by positivity
  rw [cutId]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

variable (I e) in
/-- The function `w` has compact support, the square of its length is smooth, and the length changes
at most as fast as that of the form `Z`. -/
structure IsLengthBound (w : M → V) (Z : M → PiLp 2 fun _ : ι => W) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖w x‖ ^ 2
  hasCompactSupport : HasCompactSupport w
  abs_frameDeriv_le (i : ι) (x : M) :
    |frameDeriv e i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * ‖Z x i‖

/-- Products with multipliers. -/
private theorem IsLengthBound.smul [NormedSpace ℝ V] [NormedSpace ℝ W] {w : M → V}
    {Z : M → PiLp 2 fun _ : ι => W} (h : IsLengthBound I e w Z) {c : ℝ → ℝ} {B : ℝ}
    (hc : IsMultiplier c B) : IsLengthBound I e (fun x => c (‖w x‖ ^ 2) • w x)
      ((3 : ℝ) • fun x => c (‖w x‖ ^ 2) • Z x) := by
  have h0 (x : M) : 0 ≤ ‖w x‖ ^ 2 := sq_nonneg _
  have h1 (x : M) : ‖c (‖w x‖ ^ 2) • w x‖ ^ 2 = (fun s => c s ^ 2 * s) (‖w x‖ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 (x : M) : ContDiffAt ℝ ∞ (fun s => c s ^ 2 * s) (‖w x‖ ^ 2) :=
    ((hc.contDiffAt (h0 x)).pow 2).mul contDiffAt_id
  refine ⟨?_, h.hasCompactSupport.mono fun x hx hx0 => hx (by simp [hx0]), fun i x => ?_⟩
  · simp only [h1]
    exact fun x => (h2 x).comp_contMDiffAt (f := fun y => ‖w y‖ ^ 2) (h.contMDiff x)
  set s := ‖w x‖ ^ 2
  have h3 : HasDerivAt (fun s => c s ^ 2 * s) (c s * (2 * (deriv c s * s) + c s)) s :=
    (((((hc.contDiffAt (h0 x)).differentiableAt (by simp)).hasDerivAt).fun_pow 2).fun_mul
      (hasDerivAt_id' s)).congr_deriv (by ring)
  have h4 : frameDeriv e i (fun y => (fun s => c s ^ 2 * s) (‖w y‖ ^ 2)) x =
      c s * (2 * (deriv c s * s) + c s) * frameDeriv e i (fun y => ‖w y‖ ^ 2) x := by
    have h5 := (hasMFDerivAt_iff_hasFDerivAt.2 h3.hasFDerivAt).comp x
      (h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h5.mfderiv).trans ?_
    exact mul_comm _ _
  have h5 : 0 ≤ c s := hc.nonneg (h0 x)
  have h6 : |2 * (deriv c s * s) + c s| ≤ 3 * c s := by
    have h7 := abs_le.1 (hc.deriv_le (h0 x))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  simp only [h1]
  rw [h4, abs_mul, abs_mul, abs_of_nonneg h5, norm_smul, Pi.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg h5, Real.norm_ofNat]
  calc c s * |2 * (deriv c s * s) + c s| * |frameDeriv e i (fun y => ‖w y‖ ^ 2) x|
      ≤ c s * (3 * c s) * (2 * ‖w x‖ * ‖Z x i‖) := by
        gcongr
        exact h.abs_frameDeriv_le i x
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] {S : ℝ≥0}

/-- **The inequality of Sobolev** for a function whose length changes at most as fast as the length
of a form. -/
theorem IsLengthBound.eLpNorm_four_sq_le {w : M → V} {Z : M → PiLp 2 fun _ : ι => W}
    (h : IsLengthBound I e w Z) (hS : IsSobolevPiece I e univ S) :
    eLpNorm w 4 (frameVolume e) ^ 2 ≤
      (S + 1) * (eLpNorm w 2 (frameVolume e) ^ 2 + eLpNorm Z 2 (frameVolume e) ^ 2) := by
  set μ := frameVolume e
  have h1 : ∫⁻ x, ‖w x‖ₑ ^ 4 ∂μ ≤ S * (∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖‖Z x i‖‖ₑ ^ 2) ∂μ) ^ 2 :=
    hS.lintegral_pow_four_le_of_sq h.contMDiff h.hasCompactSupport (subset_univ _) fun i x => by
      rw [abs_norm]
      exact h.abs_frameDeriv_le i x
  have h2 (x : M) : ∑ i, ‖‖Z x i‖‖ₑ ^ 2 = ‖Z x‖ₑ ^ 2 := by
    rw [← ofReal_norm (Z x), ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [enorm_norm, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h3 : ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖‖Z x i‖‖ₑ ^ 2) ∂μ ≤
      eLpNorm w 2 μ ^ 2 + eLpNorm Z 2 μ ^ 2 := by
    simp only [h2]
    have h4 : Measurable fun x => ‖w x‖ₑ ^ 2 := by
      simpa only [Real.enorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm] using h.contMDiff.continuous.measurable.enorm
    rw [lintegral_add_left h4]
    exact add_le_add (eLpNorm_pow_eq_lintegral w μ 2).ge (eLpNorm_pow_eq_lintegral Z μ 2).ge
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  refine ((pow_mul _ 2 2).symm.trans (eLpNorm_pow_eq_lintegral w μ 4)).trans_le
    (h1.trans ((mul_le_mul' le_rfl (pow_le_pow_left' h3 2)).trans ?_))
  rw [mul_pow]
  exact mul_le_mul' (le_self_add.trans (le_self_pow₀ le_add_self two_ne_zero)) le_rfl

variable [NormedSpace ℝ V] [NormedSpace ℝ W] {w : ℕ → M → V} {Z : ℕ → M → PiLp 2 fun _ : ι => W}
  {η : M → V} {ζ : M → PiLp 2 fun _ : ι => W}

/-- The inequality of Sobolev for the product of a limit and a multiplier. -/
private theorem eLpNorm_smul_le (hS : IsSobolevPiece I e univ S)
    (h : ∀ k, IsLengthBound I e (w k) (Z k)) (h1 : ConvergesInMean 2 (frameVolume e) w η)
    (h2 : ConvergesInMean 2 (frameVolume e) Z ζ) {c : ℝ → ℝ} {B : ℝ} (hc : IsMultiplier c B) :
    eLpNorm (fun x => c (‖η x‖ ^ 2) • η x) 4 (frameVolume e) ≤
      (S + 1) * (eLpNorm (fun x => c (‖η x‖ ^ 2) • η x) 2 (frameVolume e) +
        3 * eLpNorm (fun x => c (‖η x‖ ^ 2) • ζ x) 2 (frameVolume e)) := by
  set μ := frameVolume e
  have hb (v : V) : |c (‖v‖ ^ 2)| ≤ B :=
    (abs_of_nonneg (hc.nonneg (sq_nonneg _))).trans_le (hc.le (sq_nonneg _))
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (h1.1 n).1)
    h1.2.1.1 h1.2.2).exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => c (‖w (k n) x‖ ^ 2)) atTop (𝓝 (c (‖η x‖ ^ 2))) :=
    hae.mono fun x hx => ((hc.continuous V).tendsto _).comp hx
  have hc' (n : ℕ) : AEStronglyMeasurable (fun x => c (‖w (k n) x‖ ^ 2)) μ :=
    (hc.continuous V).comp_aestronglyMeasurable (h1.1 (k n)).1
  have c1 := convergesInMean_smul ⟨fun n => h1.1 (k n), h1.2.1, h1.2.2.comp hk.tendsto_atTop⟩ hc'
    (fun n x => hb _) hlim
  have c2 := convergesInMean_smul ⟨fun n => h2.1 (k n), h2.2.1, h2.2.2.comp hk.tendsto_atTop⟩ hc'
    (fun n x => hb _) hlim
  refine eLpNorm_le_of_ae_tendsto (fun n => (c1.1 n).1) ?_ (ENNReal.Tendsto.const_mul
    ((tendsto_eLpNorm_of_convergesInMean c1).add (ENNReal.Tendsto.const_mul
      (tendsto_eLpNorm_of_convergesInMean c2) (Or.inr (by finiteness))))
    (Or.inr (by finiteness))) fun n => ?_
  · filter_upwards [hae, hlim] with x hx hx' using hx'.smul hx
  have h7 : 3 * eLpNorm (fun x => c (‖w (k n) x‖ ^ 2) • Z (k n) x) 2 μ =
      eLpNorm ((3 : ℝ) • fun x => c (‖w (k n) x‖ ^ 2) • Z (k n) x) 2 μ := by
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg zero_le_three, ENNReal.ofReal_ofNat]
  rw [h7]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1
    ((((h (k n)).smul hc).eLpNorm_four_sq_le hS).trans ?_)
  rw [mul_pow]
  exact mul_le_mul' (le_self_pow₀ le_add_self two_ne_zero)
    ((add_le_add le_self_add le_rfl).trans_eq (add_sq _ _).symm)

/-- **The bound in `L⁴`.** -/
theorem eLpNorm_four_le_of_isLengthBound (hS : IsSobolevPiece I e univ S)
    (h : ∀ k, IsLengthBound I e (w k) (Z k)) (h1 : ConvergesInMean 2 (frameVolume e) w η)
    (h2 : ConvergesInMean 2 (frameVolume e) Z ζ) : eLpNorm η 4 (frameVolume e) ≤
      (S + 1) * (eLpNorm η 2 (frameVolume e) + 3 * eLpNorm ζ 2 (frameVolume e)) := by
  simpa only [one_smul] using eLpNorm_smul_le hS h h1 h2 isMultiplier_one

/-- **The bound in `L¹²`.** -/
theorem eLpNorm_twelve_le_of_isLengthBound (hS : IsSobolevPiece I e univ S)
    (h : ∀ k, IsLengthBound I e (w k) (Z k)) (hη : ConvergesInMean 2 (frameVolume e) w η)
    (hζ : ConvergesInMean 2 (frameVolume e) Z ζ) : eLpNorm η 12 (frameVolume e) ≤
      (S + 1) * (eLpNorm η 4 (frameVolume e) + 3 * eLpNorm ζ 4 (frameVolume e)) := by
  set μ := frameVolume e
  set a := eLpNorm η 4 μ
  set z := eLpNorm ζ 4 μ
  have hη' := hη.2.1
  have ha : a < ⊤ := (eLpNorm_four_le_of_isLengthBound hS h hη hζ).trans_lt (ENNReal.mul_lt_top
    (by finiteness) (ENNReal.add_lt_top.2 ⟨hη'.2, ENNReal.mul_lt_top (by finiteness) hζ.2.1.2⟩))
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => cutId (n + 1) (‖η x‖ ^ 2)) μ :=
    ((isMultiplier_cutId (by positivity)).continuous V).comp_aestronglyMeasurable hη'.1
  have key (n : ℕ) : eLpNorm (fun x => cutId (n + 1) (‖η x‖ ^ 2) • η x) 4 μ ≤
      (S + 1) ^ 2 * (a * (a + 3 * z) ^ 2) := by
    have hm : (0 : ℝ) < n + 1 := by positivity
    have hc := isMultiplier_cutId hm
    have h1 := eLpNorm_smul_le hS h hη hζ hc
    refine eLpNorm_smul_le_of_le (χ := fun x => cutId (n + 1) (‖η x‖ ^ 2)) hη'.1 hζ.2.1.1
      (hmeas n) (fun x => ?_) ?_ h1
    · rw [Real.norm_of_nonneg (hc.nonneg (sq_nonneg _)), cutId, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖η x‖ ^ 2)]
    · refine ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := n + 1) (ae_of_all _ fun x => ?_)
        4).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha)).ne
      rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (hc.nonneg (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hc.le (sq_nonneg _)) (norm_nonneg _)
  have h1 : eLpNorm (fun x => ‖η x‖ ^ 2 • η x) 4 μ ≤ (S + 1) ^ 2 * (a * (a + 3 * z) ^ 2) :=
    eLpNorm_le_of_ae_tendsto (fun n => (hmeas n).smul hη'.1)
      (ae_of_all _ fun x => (tendsto_cutId _ (sq_nonneg _)).smul_const _) tendsto_const_nhds key
  refine (ENNReal.pow_le_pow_left_iff (n := 12) (by norm_num)).1 ?_
  calc eLpNorm η 12 μ ^ 12 = ∫⁻ x, ‖η x‖ₑ ^ 12 ∂μ := eLpNorm_pow_eq_lintegral η μ 12
    _ = ∫⁻ x, ‖‖η x‖ ^ 2 • η x‖ₑ ^ 4 ∂μ := lintegral_congr fun x => by
        rw [enorm_smul, enorm_pow, enorm_norm]
        ring
    _ = eLpNorm (fun x => ‖η x‖ ^ 2 • η x) 4 μ ^ 4 := (eLpNorm_pow_eq_lintegral _ μ 4).symm
    _ ≤ (((S + 1) * (a + 3 * z)) ^ 3) ^ 4 := by
        gcongr
        refine h1.trans ?_
        rw [mul_pow, pow_succ' (a + 3 * z) 2]
        gcongr
        · exact le_add_self
        · norm_num
        · exact le_self_add
    _ = _ := (pow_mul _ 3 4).symm

end FurtherProofs.PropertyP
