/-
A graph with two simple zeros in a band as the graph of a wave in another band.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.SineCoordinates

/-!
# Graphs with two simple zeros as waves

A periodic graph in a band that crosses the core transversally in two points is the graph of the
wave `sin / 4` in a band inside the first with the same core.

## Main results

* `FloerTheory.AbsoluteGrading.exists_band_wave_of_graph`: the band.
-/

open scoped Manifold ContDiff Real
open Set Function FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsTwoCrossing wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- **A graph with two simple zeros is a wave** in suitable coordinates of the band. -/
theorem exists_band_wave_of_graph (hG : IsBand G) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgp : Periodic g (2 * π)) (hgb : ∀ θ, |g θ| < 1) {a b : ℝ} (h : IsTwoCrossing g a b) :
    ∃ G' : ℝ × ℝ → S, IsBand G' ∧ (∀ p, ∃ q, |q.2| < 1 ∧ G' p = G q) ∧
      (range fun s => G' (s, 0)) = (range fun s => G (s, 0)) ∧
      (range fun s => G' (s, wave (1 / 4, 0) s)) = range fun s => G (s, g s) := by
  obtain ⟨Φ, A, -, -, hΦs, -, -, -, -, hA, -, hAb, hAp, hAi, -, hAd, hA0, hA1⟩ :=
    Isotopy.exists_sineCoordinates (f := fun _ : ℝ => (0 : ℝ)) contDiff_const hg (fun _ => rfl)
      hgp (fun _ => by simp) hgb (by simpa using h) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨G ∘ A, hG.comp hA hAb hAp hAi hAd, fun p => ⟨A p, hAb p, rfl⟩, ?_, ?_⟩
  · rw [← hΦs.range_comp fun s => G (s, (0 : ℝ))]
    exact congrArg range (funext fun u => congrArg G (hA0 u))
  · rw [← hΦs.range_comp fun s => G (s, g s)]
    refine congrArg range (funext fun u => congrArg G ?_)
    rw [← hA1 u]
    simp [wave]

end FloerTheory.AbsoluteGrading
