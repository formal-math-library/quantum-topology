/-
Cellular sets.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalRing.Defs

/-!
# Cellular sets

A set is cellular if every neighbourhood of it contains a closed cell with the set in its interior.
Cellular sets shrink in null families, so collapsing one does not change the space. By Brown's
lemma, the inverse sets of a map of a closed ball into a space of the same dimension are cellular
when they are finitely many and lie off the bounding sphere.
-/

open Set Metric Topology Filter Module Function

namespace FurtherProofs.RationalSurgery.DecompositionSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A punctured ball is preconnected in dimension at least two. -/
theorem isPreconnected_ball_diff (hF : 1 < finrank ℝ F) (a : F) (r : ℝ) :
    IsPreconnected (ball a r \ {a}) := by
  have hS : IsPreconnected (sphere (0 : F) 1) :=
    (isPathConnected_sphere (by rw [← finrank_eq_rank]; exact_mod_cast hF) 0
      zero_le_one).isConnected.isPreconnected
  have heq : ball a r \ {a} = (fun p : F × ℝ => a + p.2 • p.1) '' (sphere 0 1 ×ˢ Ioo 0 r) := by
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      have hn : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
      refine ⟨(‖x - a‖⁻¹ • (x - a), ‖x - a‖),
        ⟨by simp [norm_smul, hn.ne'], hn, by simpa [dist_eq_norm] using hx⟩, ?_⟩
      simp [smul_smul, hn.ne']
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa using hu
      have : dist (a + t • u) a = t := by
        simp [dist_eq_norm, norm_smul, hu', abs_of_pos ht.1]
      exact ⟨mem_ball.mpr (this.le.trans_lt ht.2), fun h => ht.1.ne (by
        rw [show a + t • u = a from h, dist_self] at this; exact this)⟩
  rw [heq]
  exact (hS.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous _).continuousOn

end FurtherProofs.RationalSurgery.DecompositionSpace
