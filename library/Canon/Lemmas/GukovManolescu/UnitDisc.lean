/-
Convergence of a series in the punctured unit disc.
-/
import Canon.GukovManolescu.QSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convergence in the unit disc

A series `q^Δ (a₀ + a₁ q + a₂ q² + ⋯)` converges in the punctured unit disc exactly when the sums
of its absolute values there are finite.
-/

open Filter Topology

namespace GukovManolescu

/-- **Convergence in the unit disc.**  The series `f = q^Δ (a₀ + a₁ q + a₂ q² + ⋯)`, `Δ` rational,
converges absolutely for `0 < |q| < 1` if and only if `a₀ + a₁ q + a₂ q² + ⋯` converges for every
complex number `q` of the open unit disc. -/
theorem convergesInUnitDisc_iff_tendsto {f : HahnSeries ℚ ℚ} {Δ : ℚ}
    (hf : ∀ e, f.coeff e ≠ 0 → ∃ n : ℕ, e = Δ + n) :
    ConvergesInUnitDisc f ↔ ∀ q : ℂ, ‖q‖ < 1 → ∃ s : ℂ,
      Tendsto (fun N => ∑ n ∈ Finset.range N, (f.coeff (Δ + n) : ℂ) * q ^ n) atTop (𝓝 s) := by
  have key : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (Summable fun e : ℚ => (f.coeff e : ℝ) * r ^ (e : ℝ)) ↔
      Summable fun n : ℕ => (f.coeff (Δ + n) : ℝ) * r ^ n := fun r hr => by
    have hi : Function.Injective fun n : ℕ => Δ + n := fun m n h => by simpa using h
    refine (hi.summable_iff fun e he => ?_).symm.trans ((summable_congr fun n => ?_).trans
      (summable_mul_left_iff (Real.rpow_pos_of_pos hr.1 (Δ : ℝ)).ne'))
    · rw [not_not.1 fun h => he ((hf e h).imp fun n hn => hn.symm)]
      simp
    · simp [Real.rpow_add hr.1]
      ring
  constructor
  · intro h q hq
    obtain ⟨r, hqr, hr⟩ := exists_between hq
    have h₁ := (key r ⟨(norm_nonneg q).trans_lt hqr, hr⟩).1 (h r ⟨(norm_nonneg q).trans_lt hqr, hr⟩)
    have h₂ : Summable fun n : ℕ => (f.coeff (Δ + n) : ℂ) * (r : ℂ) ^ n := by
      simpa using Complex.ofRealCLM.summable h₁
    have h₃ := summable_powerSeries_of_norm_lt h₂.hasSum.tendsto_sum_nat.cauchySeq (z := q)
      (by rwa [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg q).trans hqr.le)])
    exact ⟨_, h₃.hasSum.tendsto_sum_nat⟩
  · intro h r hr
    obtain ⟨ρ, hρ, h1⟩ := exists_between hr.2
    obtain ⟨s, hs⟩ := h ρ (by rwa [Complex.norm_real, Real.norm_of_nonneg (hr.1.trans hρ).le])
    refine (key r hr).2 ?_
    have := summable_powerSeries_of_norm_lt hs.cauchySeq (z := (r : ℂ)) (by
      rwa [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Real.norm_of_nonneg (hr.1.trans hρ).le])
    exact_mod_cast this

end GukovManolescu
