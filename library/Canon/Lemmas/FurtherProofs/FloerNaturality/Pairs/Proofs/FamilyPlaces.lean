/-
Discs off several families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems

/-!
# Discs off several families of circles

A disc off some families of circles in general position is one for their multi-diagram.

## Main definition

* `FurtherProofs.FloerNaturality.NeckPlace.ofFamilies`: the disc, for the multi-diagram.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The disc, for the multi-diagram of several families of circles off it. -/
def NeckPlace.ofFamilies {E : PointedDiagram} (N : NeckPlace E) {n : ℕ}
    {a : Fin n → CircleFamily E} (h : AreFamilies E a) (ha : ∀ i, N.Misses (a i)) :
    MultiPlace h.multi where
  coord := N.coord
  target := N.target
  disjoint := disjoint_left.2 fun x hx hx' => hx'.elim (fun h' => by
    obtain ⟨i, j, t, rfl⟩ := mem_iUnion₂.1 h'
    exact ha i j t hx) fun h' => disjoint_left.1 N.disjoint hx (.inr h')

end FurtherProofs.FloerNaturality
