/-
Concatenation of smooth homotopies.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Concatenation of smooth homotopies

Two smooth homotopies of which the first ends where the second starts are concatenated to a smooth
homotopy after a change of the parameter that is constant near the middle.

## Main results

* `Manifold.exists_contMDiff_homotopy_trans`: the concatenation.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Smooth homotopies `K` and `L` with `K (1, ·) = L (0, ·)` have a smooth concatenation, from
`K (0, ·)` to `L (1, ·)`, which runs through maps of the two homotopies. -/
theorem exists_contMDiff_homotopy_trans_through {K L : ℝ × M → N}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ K) (hL : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ L)
    (h : ∀ m, K (1, m) = L (0, m)) :
    ∃ F : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F ∧
      (∀ m, F (0, m) = K (0, m)) ∧ (∀ m, F (1, m) = L (1, m)) ∧
      ∀ t, ∃ s ∈ Set.Icc (0 : ℝ) 1, (∀ m, F (t, m) = K (s, m)) ∨ ∀ m, F (t, m) = L (s, m) := by
  let a : ℝ → ℝ := fun t => Real.smoothTransition (3 * t)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2)
  have ha : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hKa : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ fun q : ℝ × M => K (a q.1, q.2) :=
    hK.comp ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hLb : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ fun q : ℝ × M => L (b q.1, q.2) :=
    hL.comp ((hb.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨fun q => if q.1 ≤ 1 / 2 then K (a q.1, q.2) else L (b q.1, q.2), fun q => ?_,
    fun m => ?_, fun m => ?_, fun t => ?_⟩
  · by_cases hq : q.1 < 2 / 3
    · refine (hKa q).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hq] with r hr
      split_ifs with h'
      · rfl
      · have h1 : a r.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h2 : b r.1 = 0 := Real.smoothTransition.zero_of_nonpos (by
          have : r.1 < 2 / 3 := hr
          linarith)
        rw [h1, h2, h]
    · refine (hLb q).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show 1 / 2 < q.1 by linarith [not_lt.1 hq])] with r hr
      exact if_neg (not_le.2 hr)
  · simp [a, Real.smoothTransition.zero]
  · norm_num [b, Real.smoothTransition.one]
  · by_cases ht : t ≤ 1 / 2
    · exact ⟨a t, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        .inl fun m => if_pos ht⟩
    · exact ⟨b t, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        .inr fun m => if_neg ht⟩

/-- Smooth homotopies `K` and `L` with `K (1, ·) = L (0, ·)` have a smooth concatenation, from
`K (0, ·)` to `L (1, ·)`. -/
theorem exists_contMDiff_homotopy_trans {K L : ℝ × M → N}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ K) (hL : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ L)
    (h : ∀ m, K (1, m) = L (0, m)) :
    ∃ F : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F ∧
      (∀ m, F (0, m) = K (0, m)) ∧ ∀ m, F (1, m) = L (1, m) :=
  let ⟨F, hF, h₀, h₁, _⟩ := exists_contMDiff_homotopy_trans_through hK hL h
  ⟨F, hF, h₀, h₁⟩

end Manifold
