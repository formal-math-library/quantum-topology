/-
Turns of real combinations of the numbers of a positive basis.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Turns of real combinations

A loop of complex numbers off zero keeps its number of turns when the basis `1, i` of the complex
numbers is replaced by a basis `1, μ` that moves along the loop and stays positive.

## Main results

* `FloerTheory.NegativeDefinite.winds_re_add_im_mul`: real combinations keep the turns.
-/

open Set Function FloerAnalysis.SpinClass PoleDegree
open scoped Real

namespace FloerTheory.NegativeDefinite

/-- **Real combinations with a positive basis keep the turns.** -/
theorem winds_re_add_im_mul {b μ : ℝ → ℂ} (hμ : Continuous μ) (hμp : Periodic μ (2 * π))
    (hμ0 : ∀ θ, 0 < (μ θ).im) (hb : Continuous b) (hbp : Periodic b (2 * π)) {k : ℤ}
    (h : Winds b k) : Winds (fun θ => ((b θ).re : ℂ) + ((b θ).im : ℂ) * μ θ) k := by
  set G : ℝ → ℝ → ℂ := fun τ θ =>
    ((b θ).re : ℂ) + ((b θ).im : ℂ) * ((1 - τ : ℝ) * Complex.I + (τ : ℂ) * μ θ) with hG
  have hGc : ContinuousOn (uncurry G) (Icc 0 1 ×ˢ univ) := Continuous.continuousOn (by
    show Continuous fun q : ℝ × ℝ => G q.1 q.2
    simp only [hG]
    fun_prop)
  have hG0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, G τ θ ≠ 0 := fun τ hτ θ e => by
    have hb0 : b θ ≠ 0 := by
      obtain ⟨l, -, hl, -⟩ := h
      rw [← hl θ]
      exact Complex.exp_ne_zero _
    have hpos : 0 < (1 - τ) + τ * (μ θ).im := by
      rcases hτ.1.eq_or_lt with rfl | hτ0
      · norm_num
      · nlinarith [hτ.2, hμ0 θ]
    have him := congrArg Complex.im e
    simp [hG] at him
    have him0 : (b θ).im = 0 := by
      rcases him with h' | h'
      · exact h'
      · exact absurd h' hpos.ne'
    have hre := congrArg Complex.re e
    simp [hG, him0] at hre
    exact hb0 (Complex.ext hre him0)
  have hGp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (G τ) (2 * π) := fun τ _ θ => by
    simp only [hG, hμp θ, hbp θ]
  have h0 : G 0 = b := funext fun θ => by simp [hG]
  have h1 := winds_of_homotopy hGc hG0 hGp (h0.symm ▸ h : Winds (G 0) k)
  have e1 : G 1 = fun θ => ((b θ).re : ℂ) + ((b θ).im : ℂ) * μ θ := funext fun θ => by simp [hG]
  exact e1 ▸ h1

end FloerTheory.NegativeDefinite
