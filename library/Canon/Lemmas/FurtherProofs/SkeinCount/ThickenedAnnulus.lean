/-
The thickened annulus is connected.
-/
import Canon.Lemmas.Homfly.AnnulusStack

/-!
# The open solid torus as a thickened annulus

* `SkeinCount.isConnected_thickening_region`: it is connected.
-/

open Homfly Set

namespace SkeinCount

/-- The thickened annulus is connected. -/
theorem isConnected_thickening_region : IsConnected (thickening Annulus.region) := by
  have h : thickening Annulus.region =
      (fun q : ℝ × ℝ × ℝ => !₂[q.1 * Real.cos q.2.1, q.1 * Real.sin q.2.1, q.2.2]) ''
        Ioo 1 2 ×ˢ univ := by
    ext p
    refine Annulus.mem_interior_region.trans ⟨fun hp => ⟨(‖shadow p‖, (shadow p).arg, p 2),
      ⟨hp, trivial⟩, ?_⟩, ?_⟩
    · ext j
      fin_cases j
      exacts [Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _, rfl]
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      have : shadow !₂[q.1 * Real.cos q.2.1, q.1 * Real.sin q.2.1, q.2.2] =
          q.1 * Complex.exp (q.2.1 * Complex.I) := by
        apply Complex.ext <;> simp [shadow, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
      rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hq.1])]
      exact hq
  rw [h]
  exact ((isConnected_Ioo one_lt_two).prod isConnected_univ).image _ (by fun_prop)

end SkeinCount
