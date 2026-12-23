import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.InstantonFloer.Closed.HolonomyTimeOne

/-!
# The fundamental solution depends smoothly on parameters

* `FurtherTheory.Faithful.exists_contDiff_fundamental`: the solution on the whole line of a linear
  equation in a Banach algebra, smooth in the parameters and the time together.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

/-- The solution on the whole line of a linear equation in a Banach algebra, smooth in the
parameters and the time together. -/
theorem exists_contDiff_fundamental {E 𝔸 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    {β : E × ℝ → 𝔸} (hβ : ContDiff ℝ ∞ β) :
    ∃ G : E × ℝ → 𝔸, ContDiff ℝ ∞ G ∧ (∀ x, G (x, 0) = 1) ∧
      ∀ x r, HasDerivAt (fun r => G (x, r)) (β (x, r) * G (x, r)) r := by
  choose G hG0 hG using fun x : E => LinearEquationLine.exists_solution
    (show Continuous fun r : ℝ => β (x, r) from hβ.continuous.comp (by fun_prop))
  refine ⟨fun p => G p.1 p.2, ?_, hG0, hG⟩
  let β' : (E × ℝ) × ℝ → 𝔸 := fun q => q.1.2 • β (q.1.1, q.1.2 * q.2)
  have hβ' : ContDiff ℝ ∞ β' := by fun_prop
  have h := LinearTransport.contDiff_solution hβ' (τ := 1) ⟨zero_le_one, le_rfl⟩
  have e : (fun p : E × ℝ => G p.1 p.2) = fun p => LinearTransport.solution β' (p, 1) := by
    funext p
    have h1 := LinearTransport.eq_solution hβ' p (u := fun s => G p.1 (p.2 * s)) (by simp [hG0])
      (fun s _ => ?_) 1 ⟨zero_le_one, le_rfl⟩
    · rw [← h1, mul_one]
    · have h2 := (hG p.1 (p.2 * s)).scomp s ((hasDerivAt_id s).const_mul p.2)
      simp only [mul_one] at h2
      exact (h2.congr_deriv (by simp [β'])).hasDerivWithinAt
  rw [e]
  exact h

end FurtherTheory.Faithful
