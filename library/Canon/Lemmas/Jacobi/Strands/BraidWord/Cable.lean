/-
Composition and continuity of cabling.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Letters
import Canon.Lemmas.StrandChord.PullComp

/-!
# Cabling of series

Cablings compose and commute with limits taken degree by degree.

## Main results

* `Jacobi.Strands.cable_cable`
* `Jacobi.Strands.TermTendsto.cable`
-/

open Filter

noncomputable section

namespace Jacobi.Strands

variable {n n' n'' : ℕ}

/-- **Cablings compose.** -/
theorem cable_cable (f : Fin n' → Option (Fin n)) (g : Fin n'' → Option (Fin n'))
    (x : StrandSeries n) : cable g (cable f x) = cable (fun c => (g c).bind f) x := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_cable]
  obtain ⟨a, ha⟩ := (StrandResolution.downEquiv ℝ (Fin n)).surjective
    (GradedCompletion.component _ d x)
  rw [← ha, ← StrandResolution.downEquiv_pull, ← StrandResolution.downEquiv_pull,
    ← StrandResolution.downEquiv_pull, StrandChord.ChordAlgebra.pull_pull]

/-- Cabling commutes with limits. -/
theorem TermTendsto.cable {α : Type*} {l : Filter α} {u : α → StrandSeries n}
    {x : StrandSeries n} (h : TermTendsto u l x) (f : Fin n' → Option (Fin n)) :
    TermTendsto (fun c => Strands.cable f (u c)) l (Strands.cable f x) := fun d φ => by
  simp only [component_cable]
  exact h d (φ ∘ₗ (strandPull ℝ f).toLinearMap)

end Jacobi.Strands

end
