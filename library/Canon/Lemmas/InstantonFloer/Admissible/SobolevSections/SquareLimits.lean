/-
Square integrals of limits of functions on a cylinder.
-/
import Canon.InstantonFloer.Webs.Bifold
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Square integrals of limits

A limit almost everywhere of continuous functions on `ℝ × C` which vanish for large times is square
integrable if they form a Cauchy sequence in `L²`.

## Main results

* `InstantonFloer.Admissible.lintegral_sq_le_of_tendsto`: a bound for the square integral.
* `InstantonFloer.Admissible.lintegral_sq_lt_top_of_tendsto`: the limit is square integrable.
-/

open scoped Topology
open Set Filter MeasureTheory
open InstantonWeb

namespace InstantonFloer.Admissible

variable {F : Type*} [NormedAddCommGroup F]

/-- The square of a sum of two numbers. -/
theorem add_sq_le (a b : ENNReal) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have h : a + b ≤ 2 * max a b := (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
    (two_mul _).symm
  refine (pow_le_pow_left' h 2).trans ?_
  rw [mul_pow, show (2 : ENNReal) ^ 2 = 4 by norm_num]
  refine mul_le_mul_right ?_ 4
  rcases max_cases a b with h | h
  · rw [h.1]; exact le_self_add
  · rw [h.1]; exact le_add_self

/-- The square integral of a limit almost everywhere of functions which stay close. -/
theorem lintegral_sq_le_of_tendsto {S : Set (ℝ × Coord 3)} (hS : MeasurableSet S)
    {g : ℕ → ℝ × Coord 3 → F} {f : ℝ × Coord 3 → F} (hg : ∀ n, ContinuousOn (g n) S)
    (hlim : ∀ᵐ p, Tendsto (fun n => g n p) atTop (𝓝 (f p))) {N : ℕ} {c : ENNReal}
    (h1 : ∀ n ≥ N, ∫⁻ p in S, ‖g n p - g N p‖ₑ ^ 2 ≤ c) :
    ∫⁻ p in S, ‖f p‖ₑ ^ 2 ≤ 4 * (c + ∫⁻ p in S, ‖g N p‖ₑ ^ 2) := by
  have hm {u : ℝ × Coord 3 → F} (hu : ContinuousOn u S) :
      AEMeasurable (fun p => ‖u p‖ₑ ^ 2) (volume.restrict S) :=
    ((ENNReal.continuous_pow 2).comp_continuousOn
      (continuous_enorm.comp_continuousOn hu)).aemeasurable hS
  have h3 : ∫⁻ p in S, ‖f p - g N p‖ₑ ^ 2 ≤ c := by
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (μ := volume.restrict S)
      (u := atTop) fun n => hm ((hg n).sub (hg N))).trans ?_)
    · filter_upwards [ae_restrict_of_ae hlim] with p hp
      have h4 : Tendsto (fun n => ‖g n p - g N p‖ₑ ^ 2) atTop (𝓝 (‖f p - g N p‖ₑ ^ 2)) :=
        ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_enorm.tendsto _).comp
          (hp.sub_const _))
      exact h4.liminf_eq.ge
    · refine (liminf_le_liminf (v := fun _ => c) ?_).trans_eq (liminf_const c)
      filter_upwards [eventually_ge_atTop N] with n hn using h1 n hn
  refine (lintegral_mono fun p => ?_).trans ((lintegral_const_mul' 4 (fun p =>
    ‖f p - g N p‖ₑ ^ 2 + ‖g N p‖ₑ ^ 2) (by norm_num)).trans_le ?_)
  · exact (pow_le_pow_left' ((congrArg enorm (sub_add_cancel (f p) (g N p)).symm).trans_le
      (enorm_add_le _ _)) 2).trans (add_sq_le _ _)
  · rw [lintegral_add_right' _ (hm (hg N))]
    gcongr

/-- **Limits in `L²`** of continuous functions on `ℝ × C` which vanish for large times. -/
theorem lintegral_sq_lt_top_of_tendsto {C : Set (Coord 3)} (hC : IsCompact C)
    {g : ℕ → ℝ × Coord 3 → F} {f : ℝ × Coord 3 → F} (hg : ∀ n, ContinuousOn (g n) (univ ×ˢ C))
    (hR : ∀ n, ∃ R : ℝ, ∀ p, R < |p.1| → g n p = 0)
    (hlim : ∀ᵐ p, Tendsto (fun n => g n p) atTop (𝓝 (f p)))
    (h : Tendsto (fun n : ℕ × ℕ => ∫⁻ p in univ ×ˢ C, ‖g n.1 p - g n.2 p‖ₑ ^ 2) atTop (𝓝 0)) :
    ∫⁻ p in univ ×ˢ C, ‖f p‖ₑ ^ 2 < ⊤ := by
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 (h.eventually_lt_const zero_lt_one)
  refine (lintegral_sq_le_of_tendsto (MeasurableSet.univ.prod hC.measurableSet) hg hlim
    (N := max N₁ N₂) (c := 1) fun n hn =>
      (hN (n, max N₁ N₂) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩).le).trans_lt ?_
  refine ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩)
  obtain ⟨R, hR⟩ := hR (max N₁ N₂)
  have hK : IsCompact (Icc (-R) R ×ˢ C) := isCompact_Icc.prod hC
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hg (max N₁ N₂)).mono (prod_mono_left (subset_univ _)))
  refine (setLIntegral_mono' (g := (Icc (-R) R ×ˢ C).indicator fun _ => ENNReal.ofReal B ^ 2)
    (MeasurableSet.univ.prod hC.measurableSet) fun p hp => ?_).trans_lt
      ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  · by_cases h : |p.1| ≤ R
    · have hp' : p ∈ Icc (-R) R ×ˢ C := ⟨abs_le.1 h, hp.2⟩
      rw [indicator_of_mem hp', ← ofReal_norm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hB p hp')) 2
    · simp [hR p (not_le.1 h)]
  · rw [lintegral_indicator_const hK.measurableSet]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hK.measure_lt_top

end InstantonFloer.Admissible
