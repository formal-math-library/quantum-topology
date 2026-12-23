/-
The invariance of the plus homology from equivalences up to each multiplicity.
-/
import Canon.FloerAnalysis.Moves

/-!
# The plus homology under single moves

Each single move is required to give plus equivalent diagrams: at regular paths of any data the
counts are equivalent up to each multiplicity.  With vanishing parities these give isomorphic
plus homologies, so the inputs of the invariance of the plus homology follow.

## Main results

* `FloerAnalysis.FlavourLevels.k_eq_of_isMove`: moves keep the number of basepoints.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis

/-- A move without further points keeps the number of basepoints. -/
theorem k_eq_of_isMove {D E : PointedDiagram} (h : D.IsMove ∅ E ∅) : E.k = D.k := by
  have hcard : ∀ {D D' : PointedDiagram} {f : D.Surface → D'.Surface},
      InjOn f (range D.w) → f '' range D.w = range D'.w → D'.k = D.k := fun {D D' f} hf he => by
    have h1 : (f '' range D.w).ncard = (range D.w).ncard := hf.ncard_image
    rw [he, ncard_range_of_injective D.w_injective, ncard_range_of_injective D'.w_injective,
      Nat.card_fin, Nat.card_fin] at h1
    exact h1
  rcases h with ⟨e, he, -⟩ | ⟨e, hw, -⟩ | ⟨e, hw, -⟩ |
    ⟨p, a, b, c, f, hp, -, hs, -, -, -, -, -, -, hw, -⟩ |
    ⟨p, a, b, c, f, hp, -, hs, -, -, -, -, -, -, hw, -⟩
  · exact hcard e.injective.injOn he.2.2.2
  · exact hcard e.injective.injOn hw
  · exact hcard e.injective.injOn hw
  all_goals have hsub := f.injOn.mono (s₁ := range _) fun x hx => hs ▸
    fun (hxp : x = p) => hp (hxp ▸ Or.inl (Or.inr hx))
  · exact hcard hsub hw
  · exact (hcard hsub hw).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
