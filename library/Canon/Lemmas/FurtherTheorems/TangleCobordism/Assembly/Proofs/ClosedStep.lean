/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Movie
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Step
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedMorphism
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Existence.Proofs.AssignedMap
import Canon.Lemmas.FurtherTheorems.TangleCobordism.StepMap

/-!
# Closed steps of movies of tangles

Let the closures of two marked tangle diagrams differ by a change of the picture, and let the maps
assigned to the closed change have the class of a link cobordism.  Then the maps assigned to the
change of the tangle diagrams are morphisms of their complexes, of the degrees of the cobordism, and
tensored with the identity of the outside they have its class.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsClosedStep`: a matching of marked link diagrams belongs to a
  cobordism.

## Main results

* `FurtherTheorems.TangleCobordism.isClosedStep_of_isMadeBy`: steps that are no Reidemeister moves.
* `FurtherTheorems.TangleCobordism.IsClosedStep.areMapsOf`: the maps of the tangle diagrams.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie
open AlgebraicTopology (eulerCharacteristic)

noncomputable section

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} (hn : 0 < n) {K : Knot.Frame X}
  {K' : Knot.Frame Y}

/-- The matching `L` of marked link diagrams belongs to the cobordism `E`, a change of kind `k`:
it has the shape of such a change, and the maps assigned to it, with all that goes with them linear
over the outside, exist and have the class of `E`. -/
structure IsClosedStep (L : DiscMatching X Y) (k : Knot.MoveKind)
    (E : Knot.LinkCobordism K.link K'.link) : Prop where
  matchesOutside : L.MatchesOutside
  hasShape : L.HasShape k
  exists_isLocallyAssignedMap : ∃ g, L.IsLocallyAssignedMap n k g
  hasClass : ∀ g, L.IsLocallyAssignedMap n k g → HasClass g (linkClass hn E)
  eulerCharacteristic_eq : eulerCharacteristic E.surface = stepEulerCharacteristic k

/-- A step that makes the matching and is no Reidemeister move. -/
theorem isClosedStep_of_isMadeBy {E : Knot.LinkCobordism K.link K'.link} {s : Knot.MovieStep X Y}
    {k : Knot.MoveKind} (hs : s.kind = k) (hk : k ≠ .reidemeister) (hE : s.IsRealizedBy K K' E)
    {L : DiscMatching X Y} (hL : L.IsMadeBy s)
    (hx : k = .saddle → ∃ (x : Fin 4 → L.marking.MarkVar) (x' : Fin 4 → L.marking'.MarkVar),
      (∀ i, x' i ∈ L.marks (x i)) ∧
      (x 3, x 0) ∈ L.marking.linkArcs ∧ (x 1, x 2) ∈ L.marking.linkArcs ∧
      (x' 1, x' 0) ∈ L.marking'.linkArcs ∧ (x' 3, x' 2) ∈ L.marking'.linkArcs ∧
      x 3 ≠ x 1 ∧ x 0 ≠ x 2) : IsClosedStep hn L k E := by
  subst hs
  exact ⟨⟨hL.1, hL.2.1, fun r r' h => ⟨(hL.2.2.1 r r' h).1, (hL.2.2.1 r r' h).2.1⟩, hL.2.2.2.1,
    hL.2.2.2.2.1⟩, hL.2.2.2.2.2.2.2, exists_isLocallyAssignedMap_of_isMadeBy hn hE hk hL hx,
    fun _ hg => hasClass_of_isMadeBy hn hE hk hL hg,
    hE.eulerCharacteristic_eq.trans (by cases s.kind <;> rfl)⟩

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H : Frame ε}
  {u v : Fin G.numArcs ≃ Fin F.numArcs} {u' v' : Fin H.numArcs ≃ Fin F.numArcs}
  {he : EndsAgree F.tangle G.tangle u v} {he' : EndsAgree F.tangle H.tangle u' v'}
  {R : G.diagram.Mark → H.diagram.Mark → Prop} {hR : IsMarkMatching R} {k : Knot.MoveKind}
  {E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link}

/-- **The maps of a closed step**, and its Euler characteristic. -/
theorem IsClosedStep.areMapsOf
    (h : IsClosedStep hn (ofMarks ((closedDatum he).matchMarks (closedDatum he') hR)) k E) :
    AreMapsOf hn he he' E {f | TangleMovie.IsAssignedMap R n (some k) f} ∧
      eulerCharacteristic E.surface = stepEulerCharacteristic k := by
  have h0 := fun I : Frame ε => I.isPlaced.2.2.1
  refine ⟨⟨?_, fun f hf => h.eulerCharacteristic_eq ▸ isMorphism_of_isAssignedMap hR hf,
    fun f hf => ?_⟩, h.eulerCharacteristic_eq⟩
  · obtain ⟨g, hg⟩ := h.exists_isLocallyAssignedMap
    exact TangleCobordism.exists_isAssignedMap hR (h0 F) (h0 G) (h0 H) hg
  · obtain ⟨g, hg⟩ := (closedDatum he).exists_extends (closedDatum he') f
      (isMorphism_of_isAssignedMap hR hf).linear
    exact ⟨g, hg, h.hasClass g
      (hg.isLocallyAssignedMap hR (h0 F) (h0 G) (h0 H) hf h.matchesOutside h.hasShape)⟩

end FurtherTheorems.TangleCobordism
