/-
The invariants of genus zero with three points.
-/
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.QuadraticCurve
import Canon.Lemmas.StatementNotions.EynardOrantin.LowOrder

/-!
# The invariants `ω₀,₃`

On every spectral curve of genus zero `ω₀,₃` is a sum over the ramification points of one product of
three double poles.

## Main result

* `FurtherNotions.Recursion.apply_zero_three`: the formula.
-/

noncomputable section

namespace FurtherNotions

open Filter TopologicalRecursion
open scoped Topology

namespace Recursion

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}

/-- **The invariant `ω₀,₃`** is the sum over the ramification points `a` of the products of the
double poles at `a` in the three points, divided by `x''` and `y'` at `a`. -/
theorem apply_zero_three (h : IsGenusZeroInvariants dx dy R σ ω) {p : Fin 3 → ℂ}
    (hp : ∀ i, p i ∉ R) : ω 0 3 p =
      ∑ a ∈ R, 1 / (deriv dx a * dy a * ((p 0 - a) * (p 1 - a) * (p 2 - a)) ^ 2) := by
  obtain ⟨v, hv, hval⟩ := h.2.2.2 0 2 (by norm_num) p hp
  rw [hval]
  refine Finset.sum_congr rfl fun a ha => (hv a ha).unique ?_
  have hpa : ∀ i, p i - a ≠ 0 := fun i e => hp i (sub_eq_zero.1 e ▸ ha)
  have hya := (h.1.2.1 a ha).2
  obtain ⟨h0, hσ, hσ1, -, hdx, hdx0, hdx1⟩ := h.2.1 a ha
  obtain ⟨Y, hY, hY0, hY1⟩ := EynardOrantin.SpectralCurve.exists_analyticAt_valueDiff
    (h.1.2.1 a ha).1 hσ h0 hσ1
  have hslope : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f a → AnalyticAt ℂ (dslope f a) a := fun {f} hf =>
    let ⟨_, hq⟩ := hf
    hq.has_fpower_series_dslope_fslope.analyticAt
  have hmul : ∀ (f : ℂ → ℂ) z, f z = f a + (z - a) * dslope f a z := fun f z => by
    rw [← smul_eq_mul, sub_smul_dslope, add_sub_cancel]
  have hσp : ∀ i, AnalyticAt ℂ (fun z => σ a z - p i) a := fun i => hσ.sub analyticAt_const
  have hzp : ∀ i, AnalyticAt ℂ (fun z => z - p i) a := fun i => analyticAt_id.sub analyticAt_const
  have hne : ∀ i, a - p i ≠ 0 := fun i => sub_ne_zero.2 (sub_ne_zero.1 (hpa i)).symm
  have hσne : ∀ i, σ a a - p i ≠ 0 := fun i => by rw [h0]; exact hne i
  have hG : AnalyticAt ℂ (fun z => (dslope (σ a) a z - 1) / ((σ a z - p 0) * (z - p 0)) /
      (2 * (Y z * dslope dx a z)) * deriv (σ a) z *
        (1 / (z - p 1) ^ 2 * (1 / (σ a z - p 2) ^ 2) +
          1 / (z - p 2) ^ 2 * (1 / (σ a z - p 1) ^ 2))) a := by
    refine (((((hslope hσ).sub analyticAt_const).div ((hσp 0).mul (hzp 0)) ?_).div
      (analyticAt_const.mul (hY.mul (hslope hdx))) ?_).mul hσ.deriv).mul
        (((analyticAt_const.div ((hzp 1).pow 2) ?_).mul
          (analyticAt_const.div ((hσp 2).pow 2) ?_)).add
            ((analyticAt_const.div ((hzp 2).pow 2) ?_).mul
              (analyticAt_const.div ((hσp 1).pow 2) ?_)))
    · exact mul_ne_zero (hσne 0) (hne 0)
    · show 2 * (Y a * dslope dx a a) ≠ 0
      rw [hY0, dslope_same]
      exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hya) hdx1)
    exacts [pow_ne_zero 2 (hne 1), pow_ne_zero 2 (hσne 2), pow_ne_zero 2 (hne 2),
      pow_ne_zero 2 (hσne 1)]
  have hval := (hasCircleResidue_simplePole (f := fun z => kernel dx dy (p 0) z (σ a z) *
    deriv (σ a) z * bracket ω 0 (Fin.tail p) z (σ a z)) hG ?_).hasResidue
  · convert hval using 1
    rw [hY0, dslope_same, dslope_same, hσ1, h0]
    have h1 := hne 0; have h2 := hne 1; have h3 := hne 2
    rw [← neg_sub a (p 0), ← neg_sub a (p 1), ← neg_sub a (p 2)]
    generalize a - p 0 = u₀ at h1 ⊢
    generalize a - p 1 = u₁ at h2 ⊢
    generalize a - p 2 = u₂ at h3 ⊢
    field_simp
    ring
  · have hlim : Tendsto (σ a) (𝓝 a) (𝓝 a) := by
      have := hσ.continuousAt.tendsto
      rwa [h0] at this
    have hnp : ∀ᶠ z in 𝓝 a, ∀ i, z - p i ≠ 0 := eventually_all.2 fun i =>
      (eventually_ne_nhds fun e => hne i (sub_eq_zero.2 e)).mono fun _ => sub_ne_zero.2
    filter_upwards [hY1, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnp,
      mem_nhdsWithin_of_mem_nhds (hlim.eventually hnp)] with z h1 (h2 : z ≠ a) h3 h4
    have h2' : ∀ (u : ℂ) i, u - p i ≠ 0 → ω 0 2 ![u, p i] = 1 / (u - p i) ^ 2 := fun u i hu =>
      h.2.2.1 ![u, p i] (sub_ne_zero.1 hu)
    have hz := sub_ne_zero.2 h2
    have e1 : σ a z - z = (z - a) * (dslope (σ a) a z - 1) := by
      rw [hmul (σ a) z, h0]
      ring
    have e2 : 1 / (p 0 - σ a z) - 1 / (p 0 - z) =
        (z - a) * ((dslope (σ a) a z - 1) / ((σ a z - p 0) * (z - p 0))) := by
      rw [← mul_div_assoc, ← e1, ← neg_sub _ (p 0), ← neg_sub _ (p 0)]
      have := h3 0
      have := h4 0
      field_simp
      ring
    have e3 : dx z = (z - a) * dslope dx a z := by rw [hmul dx z, hdx0, zero_add]
    rw [QuadraticCurve.bracket_zero_two, kernel, e2, h1, e3]
    simp only [Fin.tail, Fin.succ_zero_eq_one, show Fin.succ (1 : Fin 2) = 2 from rfl]
    rw [h2' z 1 (h3 1), h2' z 2 (h3 2), h2' _ 1 (h4 1), h2' _ 2 (h4 2)]
    rw [show 2 * ((z - a) * Y z * ((z - a) * dslope dx a z)) =
      (z - a) * ((z - a) * (2 * (Y z * dslope dx a z))) by ring, mul_div_mul_left _ _ hz,
      div_mul_eq_div_div_swap]
    ring

end Recursion

end FurtherNotions
