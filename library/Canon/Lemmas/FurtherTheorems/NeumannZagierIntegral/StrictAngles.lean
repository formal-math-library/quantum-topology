/-
State integrals converge for triangulations with a strict angle structure.
-/
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Prefactor
import Canon.Lemmas.FurtherTheorems.StateIntegral.Convergence

/-!
# State integrals and strict angle structures

If the gluing equations of a Neumann–Zagier datum have a strict angle structure, then its state
integral converges for every complex number `b` with positive real part.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.exists_hasStateIntegral_zero`
-/

open Complex FurtherTheorems.StateIntegral

open scoped Real

namespace FurtherTheorems.NeumannZagierIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}

/-- The state integral converges with its prefactor exactly if it does without. -/
theorem exists_hasStateIntegral_iff :
    (∃ s, HasStateIntegral D b l m s) ↔ ∃ s, StateIntegral.HasShapeIntegral D b l m s :=
  ⟨fun ⟨_, h⟩ => ⟨_, hasStateIntegral_iff.1 h⟩, fun ⟨_, h⟩ => ⟨_,
    (hasStateIntegral_prefactor_mul_iff (fun h0 => by simpa [h0] using h.1) h.2.1).2 h⟩⟩

/-- **The state integral converges if there is a strict angle structure.** -/
theorem exists_hasStateIntegral_zero (hB : D.B.det ≠ 0) {θ θ'' : ι → ℝ}
    (hθ : ∀ j, 0 < θ j ∧ 0 < θ'' j ∧ θ j + θ'' j < π)
    (h : ∀ i, ∑ j, (D.A i j * θ j + D.B i j * θ'' j) = π * D.ν i) (hb : 0 < b.re) :
    ∃ s, HasStateIntegral D b 0 0 s := by
  have hw := AndersenKashaev.width_pos hb
  refine exists_hasStateIntegral_iff.2 (StateIntegral.exists_hasShapeIntegral_iff.2
    ⟨hb, hB, (θ, θ''), funext fun i => ?_, fun j => ⟨hθ j, ?_⟩⟩)
  · rw [← h i, Finset.sum_add_distrib]
    rfl
  · obtain ⟨-, h1, h2⟩ := hθ j
    rw [show (FigureEight.frequency b ((0 : ι → ℤ) j) ((0 : ι → ℤ) j)).re = 0 by
      simp [FigureEight.frequency], mul_zero]
    exact ⟨neg_neg_of_pos (mul_pos hw h1), mul_pos hw (by dsimp only; linarith)⟩

end FurtherTheorems.NeumannZagierIntegral
