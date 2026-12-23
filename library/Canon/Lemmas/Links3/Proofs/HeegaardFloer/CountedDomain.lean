/-
The domains of counted curves as positive domains.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieDomains
import Canon.Published3.HeegaardFloer.PositiveDomain

/-!
# Domains of counted curves

The proofs of the rational surgery formula use domains of a surface with four families of circles.
They are the positive domains for the union of the circles.

## Main results

* `Published3.Links.CountedDomain.isCountedDomain_iff`
-/

open Manifold3 (circleSet)
open FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

namespace Published3.Links.CountedDomain

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- **The domains of counted curves are the positive domains** for the circles of the four
families. -/
theorem isCountedDomain_iff (F : WindingFrame S (t + 1)) (φ : ℝ) (γ δ : Circle → S) (f : S → ℤ) :
    IsCountedDomain F φ γ δ f ↔
      IsPositiveDomain (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i)) f := by
  refine ⟨fun h u hu => ⟨h.nonneg u fun i hi => hu (Set.mem_iUnion.2 ⟨i, hi⟩), h.const u hu⟩,
    fun h => ⟨fun u hu => (h u hu).2, fun u hu => (h u fun hu' => ?_).1⟩⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu'
  exact hu i hi

end Published3.Links.CountedDomain
