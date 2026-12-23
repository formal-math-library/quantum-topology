/-
Taut loops whose holonomy is a power of the holonomy of a simple loop.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.Fewest
import Canon.Lemmas.FurtherNotions.Bracelet.Winding

/-!
# Taut bracelets exist

The `k`-th bracelet of a simple loop is a taut loop whose holonomy is the `k`-th power of the
holonomy of the simple loop.  A loop that winds `k` times round an annulus about the simple loop has
this holonomy, and there is a taut loop in its class.

## Main results

* `FurtherNotions.Bracelet.exists_isTautBracelet`: on an oriented surface every simple loop has a
  `k`-th bracelet.
-/

open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
  {L : CurveDiagram (𝓡∂ 2) S P} {k : ℕ}

/-- **Taut bracelets exist.**  On an oriented surface every simple loop has a `k`-th bracelet, that
is, a taut loop whose holonomy is the `k`-th power of the holonomy of the simple loop. -/
theorem exists_isTautBracelet (o : Manifold.Orientation (𝓡∂ 2) S) (hL : L.IsLoop) (hs : L.IsSimple)
    (hk : 0 < k) : ∃ D, FurtherNotions.IsTautBracelet L k D := by
  obtain ⟨D, hD, h⟩ := exists_windingLoop o hL hs.1 hk
  obtain ⟨i, x, δ, ε, h⟩ := (isPowerPath_iff hL).1 (h ⟨0, by rw [hD.2]; exact one_pos⟩)
  exact exists_isTautBracelet_of_loopHolonomy o hL hs hk hD h

end FurtherNotions.Bracelet
