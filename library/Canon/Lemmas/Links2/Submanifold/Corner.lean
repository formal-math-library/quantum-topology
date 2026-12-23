/-
Equations of the corner of the graph of the absolute value.
-/
import Canon.Lemmas.Bordism.Higher.Tangent

/-!
# The corner of the graph of the absolute value

A smooth equation of the graph of the absolute value near the origin has derivative zero there: it
vanishes along two half-lines with independent directions.
-/

open Set Filter Topology

namespace Published2.Submanifold

/-- The derivative at the corner of a local equation of the graph of the absolute value is zero. -/
theorem fderiv_eq_zero_of_corner {c : ℕ} {F : ℝ × ℝ → Fin c → ℝ}
    (hF : HigherBord.IsLocalEquation {p : ℝ × ℝ | p.2 = |p.1|} 0 F) : fderiv ℝ F 0 = 0 := by
  -- the derivative of an equation vanishes along both half-lines
  have key : ∀ a : ℝ, |a| = 1 → fderiv ℝ F 0 (a, 1) = 0 := by
    intro a ha
    have h0 : (0 : ℝ) • ((a, 1) : ℝ × ℝ) = 0 := zero_smul _ _
    have h1 : HasDerivAt (fun t : ℝ => t • ((a, 1) : ℝ × ℝ)) (a, 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((a, 1) : ℝ × ℝ)
    have hF0 : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • ((a, 1) : ℝ × ℝ)) :=
      h0.symm ▸ (hF.differentiableAt 0).hasFDerivAt
    have h2 : HasDerivAt (F ∘ fun t : ℝ => t • ((a, 1) : ℝ × ℝ)) (fderiv ℝ F 0 (a, 1)) 0 :=
      hF0.comp_hasDerivAt 0 h1
    refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2.hasDerivWithinAt
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : Fin c → ℝ)).congr_of_eventuallyEq ?_ ?_)
    · refine hF.eventually_eq_zero ?_ ?_
      · simpa using h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp [abs_mul, ha, abs_of_nonneg (mem_Ici.1 ht)]
    · exact (congrArg F h0).trans (hF.apply_eq_zero (by simp))
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : v = ((v.2 + v.1) / 2) • ((1, 1) : ℝ × ℝ) + ((v.2 - v.1) / 2) • ((-1, 1) : ℝ × ℝ) := by
    ext <;> simp <;> ring
  rw [h1, map_add, map_smul, map_smul, key 1 (by simp), key (-1) (by simp)]
  simp

end Published2.Submanifold
