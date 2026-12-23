/-
Sums over the integers of a period as integrals and residue terms, in one variable.
-/
import Canon.Lemmas.ChernSimons.ExpKernelResidue
import Canon.Lemmas.FurtherTheory.SeifertResidueSplitting
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The identity of sums, integrals and residue terms in one variable

Let `F` be meromorphic with `F (z + s L) = exp (-2πi h z) F z`, `s = ± 1`, and decay like a Gaussian
in the direction `exp (-iπ s / 4)`.  The residue theorem for `F (z) / (1 - exp (-2πi z))` on a strip
of width `L` gives the sum of `F` over the integers of a period as the sum of the `h` integrals of
`F (z) exp (-2πi t z)` over the line through the origin, less the residue terms at its poles.

## Main results

* `FurtherTheory.SeifertRankOne.sum_add_residueTerms_eq_sum_integrals`
* `FurtherTheory.SeifertRankOne.sum_fibreSum_two_add_residueTerms`: the surgery sums of `SU(2)`.
* `FurtherTheory.SeifertRankOne.sum_seifertWeightFunction_one_eq_sum_integrals`: those of `U(1)`.
* `FurtherTheory.SeifertRankOne.sum_exp_sq_add_half`: the quadratic Gauss sum.
-/

noncomputable section

open Complex Filter Finset MeasureTheory TopologicalRecursion
open scoped Real Topology

namespace FurtherTheory.SeifertRankOne

open ChernSimons ChernSimons.SurgerySplitting SeifertSplitting

variable {s : ℤ} {F G : ℂ → ℂ}

/-- Far out in every strip of the direction `exp (-iπ s / 4)` the function is below a Gaussian. -/
def HasGaussianDecay (s : ℤ) (F : ℂ → ℂ) : Prop :=
  ∀ T : ℝ, ∃ C c R : ℝ, 0 < c ∧ ∀ t v : ℝ, |t| ≤ T → R ≤ |v| →
    ‖F (t + dualLine s * v)‖ ≤ C * Real.exp (-c * v ^ 2)

/-- The direction is of length one. -/
theorem norm_dualLine (s : ℤ) : ‖dualLine s‖ = 1 := by
  rw [dualLine, norm_exp]
  simp

/-- A factor that grows at most exponentially does not spoil the decay. -/
theorem HasGaussianDecay.mul (hF : HasGaussianDecay s F)
    (hG : ∀ T : ℝ, ∃ D d R : ℝ, ∀ t v : ℝ, |t| ≤ T → R ≤ |v| →
      ‖G (t + dualLine s * v)‖ ≤ D * Real.exp (d * |v|)) :
    HasGaussianDecay s fun z => F z * G z := by
  intro T
  obtain ⟨C, c, R, hc, hC⟩ := hF T
  obtain ⟨D, d, R', hD⟩ := hG T
  refine ⟨|C * D| * Real.exp (d ^ 2 / (2 * c)), c / 2, max R R', half_pos hc, fun t v ht hv => ?_⟩
  have h1 := hC t v ht ((le_max_left _ _).trans hv)
  have h2 := hD t v ht ((le_max_right _ _).trans hv)
  have h3 : -c * v ^ 2 + d * |v| ≤ d ^ 2 / (2 * c) + -(c / 2) * v ^ 2 := by
    have e : d ^ 2 / (2 * c) + -(c / 2) * v ^ 2 - (-c * v ^ 2 + d * |v|) =
        (c * |v| - d) ^ 2 / (2 * c) := by
      rw [← sq_abs v]
      field_simp
      ring
    rw [← sub_nonneg, e]
    positivity
  calc ‖F (t + dualLine s * v) * G (t + dualLine s * v)‖
      ≤ C * Real.exp (-c * v ^ 2) * (D * Real.exp (d * |v|)) := by
        rw [norm_mul]
        exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = C * D * Real.exp (-c * v ^ 2 + d * |v|) := by rw [Real.exp_add]; ring
    _ ≤ |C * D| * Real.exp (d ^ 2 / (2 * c) + -(c / 2) * v ^ 2) :=
        mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 h3) (Real.exp_nonneg _) (abs_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

/-- An exponential does not spoil the decay. -/
theorem HasGaussianDecay.mul_exp (hF : HasGaussianDecay s F) (b : ℂ) :
    HasGaussianDecay s fun z => F z * exp (b * z) := by
  refine hF.mul fun T => ⟨Real.exp (‖b‖ * T), ‖b‖, 0, fun t v ht _ => ?_⟩
  rw [← Real.exp_add, norm_exp]
  refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
  rw [norm_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg b)
  · simpa using ht
  · simp [norm_dualLine]

/-- Neither does the quotient by `1 - exp (-2πi z)`. -/
theorem HasGaussianDecay.div_expKernel (hs : s = 1 ∨ s = -1) (hF : HasGaussianDecay s F) :
    HasGaussianDecay s fun z => F z / (1 - exp (-(2 * π * I) * z)) := by
  simp only [div_eq_mul_inv]
  refine hF.mul fun T => ⟨2, 0, 1 / |(dualLine s).im|, fun t v _ hv => ?_⟩
  have hω : 0 < |(dualLine s).im| := abs_pos.2 (dualLine_im_ne_zero hs)
  set z : ℂ := t + dualLine s * v with hz
  have him : 1 ≤ |z.im| := by
    rw [div_le_iff₀ hω] at hv
    rw [hz]
    simpa [abs_mul, mul_comm] using hv
  have he : ‖exp (-(2 * π * I) * z)‖ = Real.exp (2 * π * z.im) := by
    rw [norm_exp]; congr 1; simp
  have hπ := Real.two_le_pi
  rw [zero_mul, Real.exp_zero, mul_one, norm_inv]
  refine inv_le_of_inv_le₀ two_pos ?_
  rw [← one_div]
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h] at him
    rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [he, norm_one]
    nlinarith [Real.add_one_le_exp (2 * π * z.im)]
  · rw [abs_of_nonpos h] at him
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [he, norm_one]
    have hpos := Real.exp_pos (2 * π * z.im)
    have hm : Real.exp (2 * π * z.im) * Real.exp (-(2 * π * z.im)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : (2 : ℝ) ≤ Real.exp (-(2 * π * z.im)) := by
      nlinarith [Real.add_one_le_exp (-(2 * π * z.im))]
    nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]

/-- On a line with no singularity the function is integrable. -/
theorem HasGaussianDecay.integrable (hF : HasGaussianDecay s F) (t : ℝ)
    (hc : ∀ v : ℝ, ContinuousAt F (t + dualLine s * v)) :
    Integrable fun v : ℝ => F (t + dualLine s * v) := by
  obtain ⟨C, c, R, hc0, hC⟩ := hF |t|
  have hcont : Continuous fun v : ℝ => F (t + dualLine s * v) :=
    continuous_iff_continuousAt.2 fun v =>
      ContinuousAt.comp (f := fun v : ℝ => (t : ℂ) + dualLine s * v) (hc v) (by fun_prop)
  refine hcont.locallyIntegrable.integrable_of_isBigO_cocompact
    (g := fun v : ℝ => Real.exp (-c * v ^ 2)) ?_
    ((integrable_exp_neg_mul_sq hc0).integrableAtFilter _)
  refine Asymptotics.IsBigO.of_bound C ?_
  have h : ∀ᶠ v : ℝ in cocompact ℝ, R ≤ |v| :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop R
  filter_upwards [h] with v hv
  simpa using hC t v le_rfl hv

/-- Far out in a strip the function is small. -/
theorem HasGaussianDecay.exists_norm_le (hF : HasGaussianDecay s F) (a L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ t ∈ Set.Icc 0 L, ∀ v : ℝ, R ≤ |v| → ‖F (a + t + dualLine s * v)‖ ≤ ε := by
  obtain ⟨C, c, R, hc0, hC⟩ := hF (|a| + |L|)
  have hlim : Tendsto (fun w : ℝ => C * Real.exp (-(c * w ^ 2))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc0)).const_mul C
  obtain ⟨R', hR'⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨max R R', fun t ht v hv => ?_⟩
  have h1 := hC (a + t) v ?_ ((le_max_left _ _).trans hv)
  · have h2 := hR' |v| ((le_max_right _ _).trans hv)
    rw [sq_abs, ← neg_mul] at h2
    push_cast at h1
    exact h1.trans h2
  · refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (le_abs_self L)

/-- The residue theorem on the strip of width `L` from the line through `b` in the direction of
`s`: the function is integrable on its edges, and the integrals differ by the residues. -/
theorem integral_line_sub_eq_sum_residues (hs : s = 1 ∨ s = -1) {b L : ℝ} (hL : 0 < L)
    (S : Finset ℂ)
    (hS : ∀ c ∈ S, 0 < s * (lineCoord s c - b) ∧ s * (lineCoord s c - b) < L)
    (hd : ∀ z, 0 ≤ s * (lineCoord s z - b) → s * (lineCoord s z - b) ≤ L → z ∉ S → AnalyticAt ℂ F z)
    (hm : ∀ c ∈ S, MeromorphicAt F c) (hF : HasGaussianDecay s F) :
    Integrable (fun u : ℝ => F (b + dualLine s * u)) ∧
      Integrable (fun u : ℝ => F (b + s * L + dualLine s * u)) ∧
      dualLine s * ((∫ u : ℝ, F (b + dualLine s * u)) -
          ∫ u : ℝ, F (b + s * L + dualLine s * u)) =
        2 * π * I * ∑ c ∈ S, residue F c := by
  have hcoord : ∀ t v : ℝ, lineCoord s ((t : ℂ) + dualLine s * v) = t := fun t v => by
    rw [lineCoord_add_mul hs, lineCoord_ofReal]
  have hnot : ∀ t : ℝ, (s * (t - b) = 0 ∨ s * (t - b) = L) → ∀ v : ℝ,
      (t : ℂ) + dualLine s * v ∉ S := fun t ht v hv => by
    have h := hS _ hv
    rw [hcoord] at h
    rcases ht with ht | ht <;> rw [ht] at h <;> linarith [h.1, h.2]
  have hint : ∀ t : ℝ, (s * (t - b) = 0 ∨ s * (t - b) = L) →
      Integrable fun u : ℝ => F ((t : ℂ) + dualLine s * u) := fun t ht =>
    hF.integrable t fun v => (hd _ (by rw [hcoord]; rcases ht with h | h <;> rw [h]; exact hL.le)
      (by rw [hcoord]; rcases ht with h | h <;> rw [h]; exact hL.le) (hnot t ht v)).continuousAt
  have key : ∀ a : ℝ, (∀ t ∈ Set.Icc 0 L, 0 ≤ s * (a + t - b) ∧ s * (a + t - b) ≤ L) →
      (∀ c : ℝ, 0 < s * (c - b) → s * (c - b) < L → 0 < c - a ∧ c - a < L) →
      (s * (a - b) = 0 ∨ s * (a - b) = L) → (s * (a + L - b) = 0 ∨ s * (a + L - b) = L) →
      dualLine s * ((∫ u : ℝ, F (a + dualLine s * u)) - ∫ u : ℝ, F (a + L + dualLine s * u)) =
        (s : ℂ) * (2 * π * I * ∑ c ∈ S, residue F c) := by
    intro a h1 h2 h3 h4
    have hsign : -(Real.sign (dualLine s).im : ℂ) = (s : ℂ) := by
      rw [dualLine_eq hs]
      rcases hs with h | h <;> rw [h]
      · rw [Real.sign_of_neg (by simp)]; simp
      · rw [Real.sign_of_pos (by simp)]; simp
    rw [← hsign]
    refine integral_sub_eq_sum_residues_slanted (dualLine_im_ne_zero hs) hL S (fun c hc => ?_)
      (fun t ht v hv => ?_) hm (fun ε hε => hF.exists_norm_le a L hε) (hint a h3)
      (by simpa using hint (a + L) h4)
    · obtain ⟨v, hv⟩ := exists_eq_lineCoord_add hs c
      obtain ⟨h5, h6⟩ := h2 _ (hS c hc).1 (hS c hc).2
      exact ⟨lineCoord s c - a, v, h5, h6, by push_cast; linear_combination hv⟩
    · have e : (a : ℂ) + t + dualLine s * v = ((a + t : ℝ) : ℂ) + dualLine s * v := by
        push_cast; rfl
      rw [e] at hv ⊢
      exact (hd _ (by rw [hcoord]; exact (h1 t ht).1) (by rw [hcoord]; exact (h1 t ht).2)
        hv).differentiableAt
  have hss : (s : ℝ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  refine ⟨hint b (Or.inl (by simp)), by
    simpa using hint (b + s * L) (Or.inr (by linear_combination L * hss)), ?_⟩
  rcases hs with rfl | rfl
  · have h := key b (fun t ht => by push_cast; constructor <;> linarith [ht.1, ht.2])
      (fun c h1 h2 => by push_cast at h1 h2; constructor <;> linarith) (Or.inl (by simp))
      (Or.inr (by simp))
    simpa using h
  · have h := key (b - L) (fun t ht => by push_cast; constructor <;> linarith [ht.1, ht.2])
      (fun c h1 h2 => by push_cast at h1 h2; constructor <;> linarith) (Or.inr (by simp))
      (Or.inl (by simp))
    push_cast at h ⊢
    simp only [sub_add_cancel] at h
    rw [show (b : ℂ) + -1 * L = b - L by ring]
    linear_combination -h

/-- The contour integral in one variable. -/
theorem rotatedContourIntegral_fin_one (ω : ℂ) (F : ℂ → ℂ) :
    (rotatedContourIntegral ω fun z : Fin 1 → ℂ => F (z 0)) = ω * ∫ u : ℝ, F (ω * u) := by
  rw [rotatedContourIntegral, pow_one]
  exact congrArg _ ((volume_preserving_funUnique (Fin 1) ℝ).integral_comp' fun u : ℝ => F (ω * u))

/-- **The identity of sums, integrals and residue terms in one variable.**  The integers of the
period are the `s m`, `0 ≤ m < L`, and the nonzero poles among them those with `w m`. -/
theorem sum_add_residueTerms_eq_sum_integrals (hs : s = 1 ∨ s = -1) {L : ℕ} (hL : 0 < L) (h : ℕ)
    (w : ℕ → Prop) [DecidablePred w] (hm : ∀ z, MeromorphicAt F z)
    (han : ∀ z : ℂ, -1 / 2 ≤ s * lineCoord s z → s * lineCoord s z ≤ L - 1 / 2 →
      (∀ m : ℕ, 0 < m → w m → z ≠ s * m) → AnalyticAt ℂ F z)
    (hper : ∀ z, F (z + s * L) = exp (-(2 * π * I) * h * z) * F z) (hdec : HasGaussianDecay s F) :
    (∑ m ∈ (range L).filter fun m => ¬ w m, F (s * m)) +
        seifertResidueTerms (fun z : Fin 1 → ℂ => F (z 0))
          (((range L).filter w).image fun (m : ℕ) _ => (s : ℂ) * m) =
      ∑ t ∈ range h, rotatedContourIntegral (dualLine s) fun z : Fin 1 → ℂ =>
        F (z 0) * exp (-(2 * π * I) * t * z 0) := by
  have hss : (s : ℝ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hssc : (s : ℂ) * s = 1 := by exact_mod_cast hss
  have hω : dualLine s ≠ 0 := exp_ne_zero _
  have hcoord : ∀ m : ℤ, lineCoord s (m : ℂ) = m := fun m => by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, lineCoord_ofReal]
  have hcoords : ∀ m : ℕ, s * lineCoord s ((s : ℂ) * m) = m := fun m => by
    have := hcoord (s * m)
    push_cast at this
    rw [this, ← mul_assoc, hss, one_mul]
  set K : ℂ → ℂ := fun z => F z / (1 - exp (-(2 * π * I) * z)) with hK
  set S : Finset ℂ := (range L).image fun m : ℕ => (s : ℂ) * m with hS
  set b : ℝ := -s / 2 with hb
  have hbc : ∀ x : ℝ, s * (x - b) = s * x + 1 / 2 := fun x => by
    rw [hb]; linear_combination hss / 2
  -- the residue theorem for the quotient
  have hS' : ∀ c ∈ S, 0 < s * (lineCoord s c - b) ∧ s * (lineCoord s c - b) < (L : ℝ) := by
    intro c hc
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hc
    rw [hbc, hcoords]
    have h2 : (m : ℝ) + 1 ≤ L := by exact_mod_cast mem_range.1 hm
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
  have hKan : ∀ z, 0 ≤ s * (lineCoord s z - b) → s * (lineCoord s z - b) ≤ (L : ℝ) → z ∉ S →
      AnalyticAt ℂ K z := by
    intro z h0 h1 hz
    rw [hbc] at h0 h1
    have hmem : ∀ m : ℤ, z ≠ m := fun m hzm => by
      rw [hzm, hcoord] at h0 h1
      have h2 : -1 < 2 * (s * m) + 1 := by
        have : ((-1 : ℤ) : ℝ) < ((2 * (s * m) + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h3 : 2 * (s * m) + 1 ≤ 2 * L := by
        have : ((2 * (s * m) + 1 : ℤ) : ℝ) ≤ ((2 * L : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      refine hz (hzm ▸ mem_image.2 ⟨(s * m).toNat, mem_range.2 (by omega), ?_⟩)
      have h4 : (((s * m).toNat : ℕ) : ℂ) = s * m := by
        exact_mod_cast congrArg (Int.cast (R := ℂ)) (Int.toNat_of_nonneg (by omega : 0 ≤ s * m))
      rw [h4, ← mul_assoc, hssc, one_mul]
    refine (han z (by linarith) (by linarith) fun m _ _ h => hmem (s * m) (by
      rw [h]; push_cast; rfl)).div (by fun_prop) fun h => ?_
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
    refine hmem (-m) (mul_left_cancel₀ two_pi_I_ne_zero ?_)
    push_cast
    linear_combination -hm
  obtain ⟨hi, hi', h1⟩ := integral_line_sub_eq_sum_residues (F := K) hs (Nat.cast_pos.2 hL) S hS'
    hKan (fun c _ => (hm c).div (AnalyticAt.meromorphicAt (by fun_prop))) (hdec.div_expKernel hs)
  -- the quotients on the two edges differ by a geometric sum
  have hden : ∀ u : ℝ, exp (-(2 * π * I) * (b + dualLine s * u)) ≠ 1 := fun u hu => by
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 hu
    have h2 : (b : ℂ) + dualLine s * u = ((-m : ℤ) : ℂ) := mul_left_cancel₀ two_pi_I_ne_zero (by
      push_cast
      linear_combination -hm)
    have h3 := congrArg (lineCoord s) h2
    rw [lineCoord_add_mul hs, lineCoord_ofReal, hcoord, hb] at h3
    have h4 : ((-s : ℤ) : ℝ) = ((2 * -m : ℤ) : ℝ) := by push_cast at h3 ⊢; linarith
    have := Int.cast_inj.1 h4
    omega
  have h2 : ∀ u : ℝ, K (b + dualLine s * u) - K (b + s * (L : ℝ) + dualLine s * u) =
      ∑ t ∈ range h, F (b + dualLine s * u) *
        exp (-(2 * π * I) * t * (b + dualLine s * u)) := fun u => by
    have hq := sub_ne_zero.2 (hden u).symm
    set z : ℂ := b + dualLine s * u with hz
    have hz' : b + s * (L : ℝ) + dualLine s * u = z + s * L := by rw [hz]; push_cast; ring
    have he : exp (-(2 * π * I) * (z + s * L)) = exp (-(2 * π * I) * z) :=
      exp_eq_exp_iff_exists_int.2 ⟨-(s * L), by push_cast; ring⟩
    have hpow : ∀ t : ℕ, exp (-(2 * π * I) * t * z) = exp (-(2 * π * I) * z) ^ t := fun t => by
      rw [← exp_nat_mul]; ring_nf
    simp only [hz', hK, hper, he, hpow]
    rw [← sub_div, div_eq_iff hq, ← mul_sum]
    linear_combination -F z * geom_sum_mul_neg (exp (-(2 * π * I) * z)) h
  have hline : ∀ t : ℕ, Integrable (fun u : ℝ => F (b + dualLine s * u) *
      exp (-(2 * π * I) * t * (b + dualLine s * u))) ∧
      ∫ u : ℝ, F (b + dualLine s * u) * exp (-(2 * π * I) * t * (b + dualLine s * u)) =
        ∫ u : ℝ, F (dualLine s * u) * exp (-(2 * π * I) * t * (dualLine s * u)) := by
    intro t
    have h0 : ∀ z, 0 ≤ s * (lineCoord s z - b) → s * (lineCoord s z - b) ≤ (1 / 2 : ℝ) →
        z ∉ (∅ : Finset ℂ) → AnalyticAt ℂ (fun z => F z * exp (-(2 * π * I) * t * z)) z := by
      intro z h0 h1 _
      rw [hbc] at h0 h1
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      refine (han z (by linarith) (by linarith) fun m hm0 _ hz => ?_).mul (by fun_prop)
      rw [hz, hcoords] at h1
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      linarith
    obtain ⟨h3, -, h4⟩ := integral_line_sub_eq_sum_residues hs one_half_pos ∅ (by simp) h0
      (by simp) (hdec.mul_exp _)
    refine ⟨h3, ?_⟩
    have h5 := (mul_eq_zero.1 (h4.trans (by simp))).resolve_left hω
    rw [sub_eq_zero] at h5
    rw [h5]
    have h6 : (b : ℂ) + s * ((1 / 2 : ℝ) : ℂ) = 0 := by rw [hb]; push_cast; ring
    simp only [h6, zero_add]
  have h3 : 2 * π * I * ∑ c ∈ S, residue K c = ∑ t ∈ range h, dualLine s *
      ∫ u : ℝ, F (dualLine s * u) * exp (-(2 * π * I) * t * (dualLine s * u)) := by
    rw [← h1, ← integral_sub hi hi']
    simp only [h2]
    rw [integral_finsetSum _ fun t _ => (hline t).1, mul_sum]
    exact sum_congr rfl fun t _ => by rw [(hline t).2]
  have h4 : ∀ t : ℕ, (rotatedContourIntegral (dualLine s) fun z : Fin 1 → ℂ =>
      F (z 0) * exp (-(2 * π * I) * t * z 0)) =
      dualLine s * ∫ u : ℝ, F (dualLine s * u) * exp (-(2 * π * I) * t * (dualLine s * u)) :=
    fun t => rotatedContourIntegral_fin_one _ fun z => F z * exp (-(2 * π * I) * t * z)
  simp only [h4]
  have hs0 : (s : ℂ) ≠ 0 := fun h => by simp [h] at hssc
  have hinj : ∀ m m' : ℕ, (s : ℂ) * m = s * m' → m = m' := fun m m' h =>
    Nat.cast_injective (mul_left_cancel₀ hs0 h)
  rw [← h3, seifertResidueTerms_fin_one, hS, sum_image fun m _ m' _ h => hinj m m' (congrFun h 0),
    sum_image fun m _ m' _ h => hinj m m' h, mul_sum,
    ← sum_filter_add_sum_filter_not (range L) w (fun m => 2 * π * I * residue K (s * m)), add_comm]
  refine congrArg₂ _ rfl (sum_congr rfl fun m hm' => ?_)
  obtain ⟨hmL, hwm⟩ := mem_filter.1 hm'
  have h5 : (m : ℝ) + 1 ≤ L := by exact_mod_cast mem_range.1 hmL
  have h6 := two_pi_I_mul_residue_expKernel (g := F) (δ := 0) (a := s * m) (s * m)
    (by push_cast; ring) (han _ (by rw [hcoords]; linarith [Nat.cast_nonneg (α := ℝ) m])
      (by rw [hcoords]; linarith) fun m' _ hw h => hwm (hinj m m' h ▸ hw))
  simp only [sub_zero] at h6
  exact h6.symm

/-- The Gaussian of the direction of the contour. -/
theorem hasGaussianDecay_gaussian (hs : s = 1 ∨ s = -1) {a : ℝ} (ha : 0 < a) :
    HasGaussianDecay s fun z => exp (-(I * s * a * z ^ 2)) := by
  refine fun T => ⟨Real.exp (2 * a * T ^ 2), a / 2, 0, half_pos ha, fun t v ht _ => ?_⟩
  have hI : (I * (s : ℂ)) ^ 2 = -1 := by rcases hs with rfl | rfl <;> simp [I_sq]
  have e : -(I * s * a * (t + dualLine s * v) ^ 2) =
      ((-a * v ^ 2 : ℝ) : ℂ) + (((-(s * a * t ^ 2) : ℝ) : ℂ) * I +
        ((-(2 * a * t * v) : ℝ) : ℂ) * (I * s * dualLine s)) := by
    push_cast
    linear_combination -(I * (s : ℂ) * a * v ^ 2) * sq_dualLine hs + ((a : ℂ) * v ^ 2) * hI
  have h1 : ‖I * s * dualLine s‖ = 1 := by
    rw [norm_mul, norm_dualLine]
    rcases hs with rfl | rfl <;> simp
  have h2 : -(2 * a * t * v) * (I * s * dualLine s).re ≤ 2 * a * T * |v| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * a)]
    calc 2 * a * |t| * |v| * |(I * s * dualLine s).re| ≤ 2 * a * |t| * |v| * 1 :=
          mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h1.le) (by positivity)
      _ ≤ _ := by
          rw [mul_one]
          gcongr
  rw [norm_exp, e, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [add_re, ofReal_re, add_re, re_ofReal_mul, I_re, mul_zero, zero_add, re_ofReal_mul]
  nlinarith [mul_nonneg ha.le (sq_nonneg (|v| - 2 * T)), sq_abs v]

variable {n K : ℕ}

/-- At the weight `(z / 2, -z / 2)` of `SU(2)` the signed sum of the functions `f(β, x)` is a
constant times a Gaussian and the factor of the one pair. -/
theorem exists_fibreSum_two_eq (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) : ∃ c : ℂ, ∀ z : ℂ, fibreSum k p q 0 ![z / 2, -z / 2] =
      c * (exp (-(π * I * (seifertH p q : ℂ) * z ^ 2) / (((2 * (k + 2) * ∏ m, p m : ℕ) : ℂ))) *
        pairRatio (k + 2) p K z) := by
  obtain ⟨c, hc⟩ := exists_fibreSum_eq (N := 2) k p q hp 0
  refine ⟨c, fun z => ?_⟩
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  rw [hc, summand_eq hn, Fin.prod_univ_two, Fin.sum_univ_two, h0, h1, prod_singleton, prod_empty,
    mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
  rw [show ((2 * (k + 2) * ∏ m, p m : ℕ) : ℂ) = 2 * (((k + 2 : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ)) by
    push_cast; ring, show z / 2 - -z / 2 = z by ring]
  generalize ((k + 2 : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ) = D
  congr 3
  ring

/-- **The identity for `SU(2)`.** -/
theorem sum_fibreSum_two_add_residueTerms (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) :
    (∑ m ∈ (range (2 * (k + 2) * ∏ m, p m)).filter fun m => ¬ k + 2 ∣ m,
        fibreSum k p q 0 ![((seifertH p q).sign : ℂ) * m / 2,
          -(((seifertH p q).sign : ℂ) * m) / 2]) +
        seifertResidueTerms (fun z : Fin 1 → ℂ => fibreSum k p q 0 ![z 0 / 2, -z 0 / 2])
          (((range (2 * (k + 2) * ∏ m, p m)).filter fun m => k + 2 ∣ m).image
            fun (m : ℕ) _ => ((seifertH p q).sign : ℂ) * m) =
      ∑ t ∈ range (seifertH p q).natAbs, rotatedContourIntegral (dualLine (seifertH p q).sign)
        fun z : Fin 1 → ℂ => fibreSum k p q 0 ![z 0 / 2, -z 0 / 2] *
          exp (-(2 * π * I) * t * z 0) := by
  set H := seifertH p q with hHdef
  set s := H.sign with hsdef
  set P := ∏ m, p m with hP
  have hs : s = 1 ∨ s = -1 := by
    rcases lt_or_gt_of_ne hH with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  have hPpos : 0 < P := prod_pos fun m _ => Nat.pos_of_ne_zero (hp m)
  obtain ⟨c, hc⟩ := exists_fibreSum_two_eq hn k p q hp
  refine sum_add_residueTerms_eq_sum_integrals (F := fun z => fibreSum k p q 0 ![z / 2, -z / 2]) hs
    (by positivity) H.natAbs (fun m => k + 2 ∣ m) ?_ ?_ ?_ ?_
  · intro z
    simp only [hc]
    exact (MeromorphicAt.const c z).mul
      ((AnalyticAt.meromorphicAt (by fun_prop)).mul (meromorphicAt_pairRatio _ _ _ z))
  · intro z h0 h1 hz
    simp only [hc]
    refine analyticAt_const.mul (AnalyticAt.mul (by fun_prop)
      (analyticAt_pairRatio (by simp [hn]) (by omega) hp fun t ht => ?_))
    by_contra ht0
    have hcoord : lineCoord s z = ((k + 2 : ℕ) : ℝ) * t := by
      rw [ht, show ((k + 2 : ℕ) : ℂ) * t = ((((k + 2 : ℕ) : ℝ) * t : ℝ) : ℂ) by push_cast; rfl,
        lineCoord_ofReal]
    have hst : 0 ≤ s * t := by
      by_contra hneg
      have h2 : ((s * t : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : s * t ≤ -1)
      have h3 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
      rw [hcoord] at h0
      push_cast at h0 h2 h3
      nlinarith
    have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have hst0 : s * t ≠ 0 := fun h => ht0 <| by
      rw [← one_mul t, ← hss, mul_assoc, h, mul_zero]
      exact dvd_zero _
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le hst
    refine hz ((k + 2) * u) (Nat.mul_pos (by omega) (by omega)) (dvd_mul_right _ _) ?_
    have huc : (s : ℂ) * t = u := by exact_mod_cast congrArg (Int.cast (R := ℂ)) hu
    have hssc : (s : ℂ) * s = 1 := by exact_mod_cast congrArg (Int.cast (R := ℂ)) hss
    rw [ht, Nat.cast_mul, ← huc]
    linear_combination -((k + 2 : ℕ) : ℂ) * t * hssc
  · intro z
    have hL : ((2 * (k + 2) * P : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    have hHs : (H : ℂ) * s = H.natAbs := by
      rw [← Int.cast_mul, hsdef, mul_comm, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
    have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have hpair : pairRatio (k + 2) p K (z + s * ((2 * (k + 2) * P : ℕ) : ℂ)) =
        pairRatio (k + 2) p K z := by
      have h := pairRatio_add_int_mul_period (l := k + 2) (K := K) (by omega) hp z (2 * s)
      have h1 : ∀ a : ℤ, (-1 : ℂ) ^ (2 * s * a) = 1 := fun a => by
        rw [mul_assoc]
        exact Even.neg_one_zpow (even_two_mul _)
      simp only [h1, prod_const_one, one_pow, div_one, one_mul] at h
      rw [← h, hP]
      congr 1
      push_cast
      ring
    rw [hc, hc, hpair]
    have hexp : exp (-(π * I * (H : ℂ) * (z + s * ((2 * (k + 2) * P : ℕ) : ℂ)) ^ 2) /
        ((2 * (k + 2) * P : ℕ) : ℂ)) = exp (-(2 * π * I) * H.natAbs * z) *
        exp (-(π * I * (H : ℂ) * z ^ 2) / ((2 * (k + 2) * P : ℕ) : ℂ)) := by
      rw [← exp_add]
      refine exp_eq_exp_iff_exists_int.2 ⟨-(H * ((k + 2) * P : ℕ)), ?_⟩
      have hD : ((2 * (k + 2) * P : ℕ) : ℂ) = 2 * (((k + 2) * P : ℕ) : ℂ) := by push_cast; ring
      rw [hD] at hL ⊢
      rw [← hHs, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      generalize (((k + 2) * P : ℕ) : ℂ) = D at hL ⊢
      have hD0 : D ≠ 0 := right_ne_zero_of_mul hL
      field_simp
      linear_combination -4 * D ^ 2 * hss
    rw [hexp]
    ring
  · have hLpos : (0 : ℝ) < ((2 * (k + 2) * P : ℕ) : ℝ) := Nat.cast_pos.2 (by positivity)
    have hnat : (0 : ℝ) < H.natAbs := Nat.cast_pos.2 (Int.natAbs_pos.2 hH)
    have hpair : ∀ T : ℝ, ∃ D d R : ℝ, ∀ t v : ℝ, |t| ≤ T → R ≤ |v| →
        ‖pairRatio (k + 2) p K (t + dualLine s * v)‖ ≤ D * Real.exp (d * |v|) := by
      obtain ⟨D, d, hD, hd, hb⟩ := exists_norm_pairRatio_le (k + 2) p K (by omega)
      refine fun T => ⟨D, d, 1 / |(dualLine s).im|, fun t v _ hv => ?_⟩
      have him : |((t : ℂ) + dualLine s * v).im| = |v| * |(dualLine s).im| := by
        simp [abs_mul, mul_comm]
      rw [div_le_iff₀ (abs_pos.2 (dualLine_im_ne_zero hs)), ← him] at hv
      refine (hb _ hv).trans ?_
      rw [him]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg v)
        ((abs_im_le_norm _).trans (norm_dualLine s).le)
    have hg := ((hasGaussianDecay_gaussian hs (a := π * H.natAbs / ((2 * (k + 2) * P : ℕ) : ℝ))
      (by positivity)).mul hpair).mul (G := fun _ => c) fun T =>
        ⟨‖c‖, 0, 0, fun t v _ _ => by simp⟩
    convert hg using 2 with z
    rw [hc, mul_comm c]
    congr 3
    have hHs : (H : ℂ) = s * H.natAbs := by
      rw [← Int.cast_natCast (R := ℂ) H.natAbs, ← Int.cast_mul, hsdef, Int.sign_mul_natAbs]
    rw [← hHdef, ← hP, hHs]
    push_cast
    ring

/-- In `U(1)` the function `f(β, x)` is a Gaussian wave. -/
theorem seifertWeightFunction_fin_one (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (β : Fin 1 → ℂ)
    (x : ℂ) : (seifertWeightFunction k p q β fun _ => x) =
      exp (-(π * I * (seifertH p q : ℂ) * β 0 ^ 2) / (((k + 1) * ∏ m, p m : ℕ) : ℂ)) *
        exp (2 * π * I * x / ((k + 1 : ℕ) : ℂ) * β 0) := by
  rw [seifertWeightFunction, Fin.prod_univ_one, show Ioi (0 : Fin 1) = ∅ from rfl, prod_empty,
    div_one, Fin.sum_univ_one, Fin.sum_univ_one, Nat.cast_mul]
  congr 2
  ring

/-- **The identity for `U(1)`**, where there are no walls: if the Gaussian waves have the period
`l P` at the integers, their sum over a period is the sum of the `|H|` integrals. -/
theorem sum_seifertWeightFunction_one_eq_sum_integrals (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) (x : ℂ) (a : ℤ)
    (hx : 2 * ((∏ m, p m : ℕ) : ℂ) * x =
      (seifertH p q : ℂ) * (((k + 1) * ∏ m, p m : ℕ) : ℂ) + 2 * a) :
    ∑ m ∈ range ((k + 1) * ∏ m, p m),
        seifertWeightFunction k p q (fun _ : Fin 1 => (m : ℂ)) (fun _ => x) =
      ∑ t ∈ range (seifertH p q).natAbs, rotatedContourIntegral (dualLine (seifertH p q).sign)
        fun β : Fin 1 → ℂ => (seifertWeightFunction k p q β fun _ => x) *
          exp (-(2 * π * I) * t * β 0) := by
  set H := seifertH p q with hHdef
  set s := H.sign with hsdef
  set L := (k + 1) * ∏ m, p m with hLdef
  have hs : s = 1 ∨ s = -1 := by
    rcases lt_or_gt_of_ne hH with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  have hHs : (H : ℂ) = s * H.natAbs := by
    rw [← Int.cast_natCast (R := ℂ) H.natAbs, ← Int.cast_mul, hsdef, Int.sign_mul_natAbs]
  have hL : 0 < L := Nat.mul_pos k.succ_pos (prod_pos fun m _ => Nat.pos_of_ne_zero (hp m))
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hl : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
  have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  set F : ℂ → ℂ := fun z => exp (-(π * I * (H : ℂ) * z ^ 2) / (L : ℂ)) *
    exp (2 * π * I * x / ((k + 1 : ℕ) : ℂ) * z) with hF
  have hw : ∀ β : Fin 1 → ℂ, (seifertWeightFunction k p q β fun _ => x) = F (β 0) := fun β =>
    seifertWeightFunction_fin_one k p q β x
  have hLl : (L : ℂ) = ((k + 1 : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ) := by rw [hLdef, Nat.cast_mul]
  have hper : ∀ z, F (z + s * L) = exp (-(2 * π * I) * H.natAbs * z) * F z := by
    intro z
    simp only [hF]
    rw [← exp_add, ← exp_add, ← exp_add]
    have hx' : 2 * π * I * x / ((k + 1 : ℕ) : ℂ) * L = π * I * (H * L + 2 * a) := by
      rw [← hx, hLl]
      field_simp
    obtain ⟨b, hb⟩ : ∃ b : ℤ, s * (H * L + 2 * a) - H * L = 2 * b := by
      rcases hs with h | h <;> rw [h]
      · exact ⟨a, by ring⟩
      · exact ⟨-(H * L + a), by ring⟩
    have hbc : (s : ℂ) * (H * L + 2 * a) - H * L = 2 * b := by
      exact_mod_cast congrArg (Int.cast (R := ℂ)) hb
    refine exp_eq_exp_iff_exists_int.2 ⟨b, ?_⟩
    have h1 : -(π * I * (H : ℂ) * (z + s * L) ^ 2) / (L : ℂ) =
        -(π * I * (H : ℂ) * z ^ 2) / (L : ℂ) - 2 * π * I * H.natAbs * z - π * I * H * L := by
      have h2 : (H : ℂ) * s = H.natAbs := by rw [hHs]; linear_combination (H.natAbs : ℂ) * hss
      rw [← h2]
      field_simp
      linear_combination -(L : ℂ) ^ 2 * hss
    rw [h1]
    linear_combination (s : ℂ) * hx' + π * I * hbc
  have hdec : HasGaussianDecay s F := by
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL
    have hnat : (0 : ℝ) < H.natAbs := Nat.cast_pos.2 (Int.natAbs_pos.2 hH)
    have hg := (hasGaussianDecay_gaussian hs (a := π * H.natAbs / L) (by positivity)).mul_exp
      (2 * π * I * x / ((k + 1 : ℕ) : ℂ))
    convert hg using 2 with z
    simp only [hF]
    congr 2
    rw [hHs]
    push_cast
    ring
  have h := sum_add_residueTerms_eq_sum_integrals hs hL H.natAbs (fun _ => False)
    (fun z => AnalyticAt.meromorphicAt (by simp only [hF]; fun_prop))
    (fun z _ _ _ => by simp only [hF]; fun_prop) hper hdec
  simp only [hw]
  rw [← h]
  have hempty : seifertResidueTerms (fun z : Fin 1 → ℂ => F (z 0)) ∅ = 0 := by
    simp [seifertResidueTerms]
  simp only [not_false_eq_true, filter_true, filter_false, image_empty, hempty, add_zero]
  rcases hs with h1 | h1
  · simp only [h1, Int.cast_one, one_mul]
  · -- for negative `H` the integers are those of the period before
    have hone : ∀ m : ℕ, F (-(m : ℂ)) = F (L - m) := fun m => by
      have h2 := hper (L - m)
      have h3 : exp (-(2 * π * I) * H.natAbs * (L - m)) = 1 :=
        exp_eq_one_iff.2 ⟨-((H.natAbs : ℤ) * (L - m)), by
          rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast]; push_cast; ring⟩
      rw [h3, one_mul, h1] at h2
      rw [← h2]
      congr 1
      push_cast
      ring
    simp only [h1, Int.cast_neg, Int.cast_one, neg_one_mul, hone]
    have h4 : ∑ m ∈ range L, F (L - m) = ∑ m ∈ range L, F ((m + 1 : ℕ) : ℂ) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun m hm => ?_
      congr 1
      have h5 := mem_range.1 hm
      rw [sub_eq_iff_eq_add, ← Nat.cast_add, show m + 1 + (L - 1 - m) = L by omega]
    have h6 := (sum_range_succ (fun m : ℕ => F m) L).symm.trans
      (sum_range_succ' (fun m : ℕ => F m) L)
    have h7 := hone 0
    simp only [Nat.cast_zero, neg_zero, sub_zero] at h6 h7
    rw [← h7] at h6
    rw [h4]
    exact add_right_cancel h6

/-- A Gaussian wave over the line is a phase times the Gaussian. -/
theorem integral_gaussian_mul_exp (hs : s = 1 ∨ s = -1) {a : ℝ} (ha : 0 < a) (c : ℂ) :
    ∫ u : ℝ, exp (-(π * I * s * a * (dualLine s * u) ^ 2)) * exp (c * (dualLine s * u)) =
      exp (-(I * s * c ^ 2) / (4 * π * a)) *
        ∫ u : ℝ, exp (-(π * I * s * a * (dualLine s * u) ^ 2)) := by
  have hI : (I * (s : ℂ)) ^ 2 = -1 := by rcases hs with rfl | rfl <;> simp [I_sq]
  have hre : (((-(π * a) : ℝ) : ℂ)).re < 0 := by
    rw [ofReal_re]; exact neg_neg_of_pos (mul_pos Real.pi_pos ha)
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ∀ u : ℝ, -(π * I * s * a * (dualLine s * u) ^ 2) = ((-(π * a) : ℝ) : ℂ) * u ^ 2 := by
    intro u
    push_cast
    linear_combination -(π * I * s * a * (u : ℂ) ^ 2) * sq_dualLine hs + (π * a * (u : ℂ) ^ 2) * hI
  have e1 := integral_cexp_quadratic hre (c * dualLine s) 0
  have e2 := integral_cexp_quadratic hre 0 0
  simp only [zero_mul, add_zero, zero_div, zero_sub, neg_zero, exp_zero, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at e1 e2
  simp only [e, ← exp_add, ← mul_assoc c]
  rw [e1, e2, mul_comm]
  congr 2
  push_cast
  rw [mul_pow, sq_dualLine hs]
  field_simp

/-- **In `U(1)`** the sum over a period, moved by `d / 2`, is the integral of the Gaussian times a
sum of phases, one for each of the `|H|` integrals, `1` for `t = 0`. -/
theorem sum_seifertWeightFunction_one_eq_mul_sum_phases (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hH : seifertH p q ≠ 0) {d : ℤ}
    (hd : Even (seifertH p q * (d + ((k + 1) * ∏ m, p m : ℕ)))) :
    exp (-(π * I * (seifertH p q : ℂ) * ((d : ℂ) / 2) ^ 2) / (((k + 1) * ∏ m, p m : ℕ) : ℂ)) *
        ∑ m ∈ range ((k + 1) * ∏ m, p m), seifertWeightFunction k p q (fun _ : Fin 1 => (m : ℂ))
          (fun _ => -((seifertH p q : ℂ) * ((d : ℂ) / 2)) / ((∏ m, p m : ℕ) : ℂ)) =
      (rotatedContourIntegral (dualLine (seifertH p q).sign) fun β : Fin 1 → ℂ =>
          seifertWeightFunction k p q β 0) *
        ∑ t ∈ range (seifertH p q).natAbs, exp (π * I *
          ((t : ℂ) ^ 2 * (((k + 1) * ∏ m, p m : ℕ) : ℂ) / (seifertH p q : ℂ) + t * d)) := by
  obtain ⟨e, he⟩ := hd
  set H := seifertH p q with hHdef
  set s := H.sign with hsdef
  set L := (k + 1) * ∏ m, p m with hLdef
  have hs : s = 1 ∨ s = -1 := by
    rcases lt_or_gt_of_ne hH with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  have hHs : (H : ℂ) = s * H.natAbs := by
    rw [← Int.cast_natCast (R := ℂ) H.natAbs, ← Int.cast_mul, hsdef, Int.sign_mul_natAbs]
  have hP : ((∏ m, p m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp m)
  have hl : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
  have hLl : (L : ℂ) = ((k + 1 : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ) := by rw [hLdef, Nat.cast_mul]
  have hL : (L : ℂ) ≠ 0 := hLl ▸ mul_ne_zero hl hP
  have hHc : (H : ℂ) ≠ 0 := Int.cast_ne_zero.2 hH
  have hn : (H.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hH)
  have hss : (s : ℂ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  rw [sum_seifertWeightFunction_one_eq_sum_integrals k p q hp hH _ (-e) (by
    have hec : (H : ℂ) * (d + L) = e + e := by exact_mod_cast congrArg (Int.cast (R := ℂ)) he
    rw [← hHdef, ← hLdef, Int.cast_neg]
    field_simp
    linear_combination -hec), ← hHdef, ← hsdef, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have ha : (0 : ℝ) < H.natAbs / L := div_pos (Nat.cast_pos.2 (Int.natAbs_pos.2 hH))
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 hL)))
  have hw : ∀ (x : ℂ) (β : Fin 1 → ℂ), (seifertWeightFunction k p q β fun _ => x) =
      exp (-(π * I * s * ((H.natAbs / L : ℝ) : ℂ) * β 0 ^ 2)) *
        exp (2 * π * I * x / ((k + 1 : ℕ) : ℂ) * β 0) := fun x β => by
    rw [seifertWeightFunction_fin_one, ← hHdef, ← hLdef, hHs]
    congr 2
    push_cast
    ring
  have hw0 : ∀ β : Fin 1 → ℂ, seifertWeightFunction k p q β 0 =
      exp (-(π * I * s * ((H.natAbs / L : ℝ) : ℂ) * β 0 ^ 2)) := fun β => by
    have h := hw 0 β
    rw [mul_zero, zero_div, zero_mul, exp_zero, mul_one] at h
    exact h
  set x : ℂ := -((H : ℂ) * ((d : ℂ) / 2)) / ((∏ m, p m : ℕ) : ℂ) with hx
  have h1 : (rotatedContourIntegral (dualLine s) fun β : Fin 1 → ℂ =>
      (seifertWeightFunction k p q β fun _ => x) * exp (-(2 * π * I) * t * β 0)) =
      exp (-(I * s * (2 * π * I * x / ((k + 1 : ℕ) : ℂ) - 2 * π * I * t) ^ 2) /
        (4 * π * ((H.natAbs / L : ℝ) : ℂ))) *
        rotatedContourIntegral (dualLine s) fun β : Fin 1 → ℂ =>
          seifertWeightFunction k p q β 0 := by
    have e : ∀ β : Fin 1 → ℂ, (seifertWeightFunction k p q β fun _ => x) *
        exp (-(2 * π * I) * t * β 0) =
        exp (-(π * I * s * ((H.natAbs / L : ℝ) : ℂ) * β 0 ^ 2)) *
          exp ((2 * π * I * x / ((k + 1 : ℕ) : ℂ) - 2 * π * I * t) * β 0) := fun β => by
      rw [hw, mul_assoc, ← exp_add]
      congr 2
      ring
    simp only [e, hw0]
    rw [rotatedContourIntegral_fin_one _ fun z =>
        exp (-(π * I * s * ((H.natAbs / L : ℝ) : ℂ) * z ^ 2)) *
          exp ((2 * π * I * x / ((k + 1 : ℕ) : ℂ) - 2 * π * I * t) * z),
      rotatedContourIntegral_fin_one _ fun z =>
        exp (-(π * I * s * ((H.natAbs / L : ℝ) : ℂ) * z ^ 2)),
      integral_gaussian_mul_exp hs ha]
    ring
  have hc : 2 * π * I * x / ((k + 1 : ℕ) : ℂ) - 2 * π * I * t =
      -(2 * π * I) * (H * d / (2 * L) + t) := by
    rw [hx, hLl]
    field_simp
    ring
  have hn' : (s : ℂ) / H.natAbs = 1 / H := by
    rw [hHs, div_eq_div_iff hn (hHs ▸ hHc)]
    linear_combination (H.natAbs : ℂ) * hss
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : -(I * s * (-(2 * π * I) * (H * d / (2 * L) + t)) ^ 2) /
      (4 * π * ((H.natAbs / L : ℝ) : ℂ)) =
      π * I * ((s : ℂ) / H.natAbs) * L * (H * d / (2 * L) + t) ^ 2 := by
    rw [ofReal_div, ofReal_natCast, ofReal_natCast, mul_pow, neg_sq, mul_pow, I_sq]
    field_simp
    ring
  rw [h1, ← mul_assoc, ← exp_add, mul_comm, hc, h2, hn']
  congr 2
  field_simp
  ring

/-- **The quadratic Gauss sum** over the half-integers of an even period, with an odd source. -/
theorem sum_exp_sq_add_half {L : ℕ} (hL : L ≠ 0) (he : Even L) {c : ℤ} (hc : Odd c) :
    ∑ m ∈ range L, exp (-(π * I * ((m : ℂ) + 1 / 2) ^ 2) / L + π * I * c * ((m : ℂ) + 1 / 2) / L) =
      exp (π * I * (c : ℂ) ^ 2 / (4 * L)) * (dualLine 1 * (Real.sqrt L : ℂ)) := by
  have hH : seifertH ![L] ![1] = 1 := by
    simp [seifertH, Nat.div_self (Nat.pos_of_ne_zero hL)]
  have hP : ∏ m, (![L] : Fin 1 → ℕ) m = L := by simp
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
  have hG : (rotatedContourIntegral (dualLine 1) fun β : Fin 1 → ℂ =>
      seifertWeightFunction 0 ![L] ![1] β 0) = dualLine 1 * (Real.sqrt L : ℂ) := by
    have e : ∀ β : Fin 1 → ℂ, seifertWeightFunction 0 ![L] ![1] β 0 =
        exp (-(π * I * β 0 ^ 2) / L) := fun β => by
      rw [show (0 : Fin 1 → ℂ) = fun _ => 0 from rfl, seifertWeightFunction_fin_one, hH, hP]
      simp
    simp only [e]
    rw [rotatedContourIntegral_fin_one _ fun z => exp (-(π * I * z ^ 2) / L)]
    have e1 : ∀ u : ℝ, exp (-(π * I * (dualLine 1 * u) ^ 2) / L) =
        ((Real.exp (-(π / L) * u ^ 2) : ℝ) : ℂ) := fun u => by
      rw [mul_pow, sq_dualLine (Or.inl rfl)]
      push_cast
      congr 1
      linear_combination π * (u : ℂ) ^ 2 / L * I_sq
    simp only [e1]
    rw [integral_complex_ofReal, integral_gaussian, div_div_cancel₀ Real.pi_ne_zero]
  have h := sum_seifertWeightFunction_one_eq_mul_sum_phases 0 ![L] ![1] (by simpa using hL)
    (d := 1 - c) (by rw [hH]; exact one_ne_zero) (by
      rw [hH, hP, one_mul, zero_add, one_mul]
      exact (odd_one.sub_odd hc).add ((Int.even_coe_nat L).2 he))
  rw [hH, Int.sign_one, show Int.natAbs 1 = 1 from rfl, sum_range_one, hG, hP] at h
  norm_num at h
  rw [← h, ← mul_assoc, ← exp_add, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [seifertWeightFunction_fin_one, hH, hP, ← exp_add, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring

end FurtherTheory.SeifertRankOne

end
