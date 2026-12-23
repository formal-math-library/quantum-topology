/-
Functions with the same signs.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Functions with the same signs

Two real functions that have the same signs near a common zero have proportional differentials
there, with a positive factor, if neither differential is zero.
-/

open Filter
open scoped Topology

namespace Lasagna.Winding

/-- Two functions with the same signs near a common zero have differentials there that are
positive multiples of each other, if both are not zero. -/
theorem exists_pos_smul_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {w : E} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (hf0 : f w = 0)
    (h : ∀ᶠ x in 𝓝 w, Real.sign (g x) = Real.sign (f x))
    (hdf : fderiv ℝ f w ≠ 0) (hdg : fderiv ℝ g w ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, fderiv ℝ g w u = c * fderiv ℝ f w u := by
  have key : ∀ u, 0 < fderiv ℝ f w u → 0 ≤ fderiv ℝ g w u := fun u hu => by
    have hline : HasDerivAt (fun t : ℝ => w + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    have h1 : HasDerivAt (fun t : ℝ => f (w + t • u)) (fderiv ℝ f w u) 0 :=
      hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have h2 : HasDerivAt (fun t : ℝ => g (w + t • u)) (fderiv ℝ g w u) 0 :=
      hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hg0 : g w = 0 := by simpa [hf0] using h.self_of_nhds
    refine ge_of_tendsto (h2.tendsto_slope_zero_right) ?_
    filter_upwards [h1.tendsto_slope_zero_right.eventually (lt_mem_nhds hu),
      (tendsto_nhdsWithin_of_tendsto_nhds (hline.continuousAt.tendsto.congr' EventuallyEq.rfl)
        |>.eventually (by simpa using h)), self_mem_nhdsWithin] with t ht hs htpos
    simp only [zero_add, zero_smul, add_zero, hf0, sub_zero, smul_eq_mul, hg0] at ht ⊢
    have hpos : 0 < f (w + t • u) :=
      pos_of_mul_pos_right ht (inv_nonneg.2 (le_of_lt htpos))
    rw [Real.sign_of_pos hpos] at hs
    refine mul_nonneg (inv_nonneg.2 (le_of_lt htpos)) ?_
    by_contra hneg
    rw [Real.sign_of_neg (not_le.1 hneg)] at hs
    norm_num at hs
  obtain ⟨n, hn⟩ : ∃ n, fderiv ℝ f w n = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, fderiv ℝ f w m ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hdf (ContinuousLinearMap.ext h0)
    exact ⟨(fderiv ℝ f w m)⁻¹ • m, by simp [hm]⟩
  have hker : ∀ u, fderiv ℝ f w u = 0 → fderiv ℝ g w u = 0 := by
    have hle : ∀ u, fderiv ℝ f w u = 0 → 0 ≤ fderiv ℝ g w u := fun u hu => by
      have hc : Tendsto (fun ε : ℝ => fderiv ℝ g w (u + ε • n)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ g w u)) := by
        have : Continuous fun ε : ℝ => fderiv ℝ g w (u + ε • n) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact key _ (by simpa [hu, hn] using hε)
    intro u hu
    exact le_antisymm (by simpa using hle (-u) (by simp [hu])) (hle u hu)
  have hexp : ∀ u, fderiv ℝ g w u = fderiv ℝ g w n * fderiv ℝ f w u := fun u => by
    have := hker (u - fderiv ℝ f w u • n) (by simp [hn])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this, mul_comm]
  refine ⟨fderiv ℝ g w n, lt_of_le_of_ne (key n (by rw [hn]; exact one_pos)) fun e => ?_, hexp⟩
  exact hdg (ContinuousLinearMap.ext fun u => by simp [hexp u, ← e])

end Lasagna.Winding
