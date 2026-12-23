/-
Holomorphic curves near a map of the half plane with punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Curves near a map

## Main definitions

* `KnotContact.Gluing.IsNearCurve`: the holomorphic curves that are near a map at all points, after a
  motion of the domain, and tend to it at its ends.
-/

open Set Filter Topology Bornology Asymptotics

noncomputable section

namespace KnotContact.Gluing

open Compactness (IsCurve relDist)

/-- After the motion with the parameters `q` the curve `u'` is within `η` of the map `u` at all points.
At the punctures and at infinity it tends to this map, with exponents larger than `δ`. -/
structure IsNearCurve {U : Type*} (L : Set Phase) (J : Phase → Phase →L[ℝ] Phase) (X : Finset ℂ)
    (u : ℂ → Phase) (m : Motion U) (δ η : ℝ) (u' : ℂ → Phase) (q : U → ℝ) : Prop where
  isCurve : IsCurve J L upperHalf {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} u'
  norm_part_le : ∀ z, ‖m.part z q‖ ≤ η
  relDist_le : ∀ z ∈ upperHalf \ X, relDist (u' (m.map q z)) (u z) ≤ η
  isBigO : ∀ a : ℝ, (a : ℂ) ∈ X → ∃ ε > δ,
    (fun z => jetDist ‖z - a‖ u (fun y => u' (m.map q y)) z) =O[𝓝[upperHalf \ X] (a : ℂ)]
      fun z => ‖z - a‖ ^ ε
  isBigO_top : ∃ ε > δ,
    (fun z => jetDist ‖z‖ u (fun y => u' (m.map q y)) z) =O[cobounded ℂ ⊓ 𝓟 upperHalf]
      fun z => ‖z‖ ^ (-ε)

end KnotContact.Gluing

end
