/-
Isotopy of long knots is an equivalence relation.
-/
import Canon.GaussDiagram.Formula.LongKnot
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopy of long knots

Two isotopies of long knots are joined by running each, slowed down to a standstill at its ends,
in one half of the time.

## Main results

* `Knot.LongKnot.Isotopic.refl`, `Knot.LongKnot.Isotopic.symm`, `Knot.LongKnot.Isotopic.trans`.
-/

open scoped ContDiff

noncomputable section

namespace Knot.LongKnot

/-- Every long knot is isotopic to itself. -/
theorem Isotopic.refl (K : LongKnot) : K.Isotopic K := by
  obtain ⟨R, hR⟩ := K.eq_line'
  exact ⟨fun _ => K, K.contDiff'.comp contDiff_snd, ⟨R, fun _ => hR⟩, rfl, rfl⟩

/-- Isotopy of long knots is symmetric. -/
theorem Isotopic.symm {K K' : LongKnot} (h : K.Isotopic K') : K'.Isotopic K := by
  obtain ⟨F, hF, ⟨R, hR⟩, h0, h1⟩ := h
  exact ⟨fun u => F (1 - u), hF.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    ⟨R, fun u => hR _⟩, by simp [h1], by simp [h0]⟩

/-- Isotopy of long knots is transitive. -/
theorem Isotopic.trans {K K' K'' : LongKnot} (h : K.Isotopic K') (h' : K'.Isotopic K'') :
    K.Isotopic K'' := by
  obtain ⟨F, hF, ⟨R, hR⟩, hF0, hF1⟩ := h
  obtain ⟨G, hG, ⟨S, hS⟩, hG0, hG1⟩ := h'
  let σ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u)
  let τ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl : ∀ u, u ≤ 2 / 3 → τ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr : ∀ u, 1 / 3 ≤ u → σ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun u => if u ≤ 1 / 2 then F (σ u) else G (τ u), ?_, ⟨max R S, fun u t ht => ?_⟩,
    ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨u, t⟩
    have hP := hF.comp ((hσ.comp contDiff_fst).prodMk (contDiff_snd (E := ℝ) (F := ℝ)))
    have hQ := hG.comp ((hτ.comp contDiff_fst).prodMk (contDiff_snd (E := ℝ) (F := ℝ)))
    rcases lt_or_ge u (2 / 3) with hu | hu
    · refine hP.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hu)] with p hp
      have hp' : p.1 < 2 / 3 := hp
      simp only [Function.comp]
      split_ifs with h
      · rfl
      · rw [hl p.1 hp'.le, hr p.1 (by linarith), hG0, hF1]
    · refine hQ.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 1 / 2 < u by linarith))] with p hp
      have hp' : 1 / 2 < p.1 := hp
      simp only [Function.comp, if_neg (not_le.2 hp')]
  · dsimp only
    split_ifs
    · exact hR _ t (le_of_max_le_left ht)
    · exact hS _ t (le_of_max_le_right ht)
  · simp [σ, Real.smoothTransition.zero_of_nonpos, hF0]
  · have : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    norm_num [this, hG1]

end Knot.LongKnot

end
