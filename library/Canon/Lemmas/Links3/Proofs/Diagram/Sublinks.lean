import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Other.Proofs.Lemmas.Knot.Cable.BandRegions
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.ShadedFaceFunctions
import Canon.Published3.LinkDiagram.SelfCrossings
import Canon.Published3.LinkDiagram.SublinkColouring

/-!
# Self-crossings and sublinks in the two codes of link diagrams

The oriented planar codes are those read from the official codes with an orientation, with the same
crossings and corresponding components.  So the crossings of a component with itself and the
colourings of the regions of a sublink are the same in the two codes.

## Main results

* `Published3.Links.Sublinks.selfCrossings_toLinkDiagram`: the self-crossings agree.
* `Published3.Links.Sublinks.isSublinkColouring_iff`: the colourings of a sublink agree.
-/

namespace Published3.Links.Sublinks

open Diagram Diagram.PD Published3.LinkDiagram

/-- **Self-crossings agree**: the self-crossings of a component of an official code are those of the
component in the code read from it with an orientation. -/
theorem selfCrossings_toLinkDiagram (P : PD) (o : P.Orientation) (i : P.Component) :
    Canon.LinkDiagram.selfCrossings (D := P.toLinkDiagram o) (P.componentEquiv o i) =
      selfCrossings P i := by
  refine Finset.ext fun c => (Finset.mem_filter_univ c).trans
    (Iff.trans ?_ (Finset.mem_filter_univ (α := P.Crossing) c).symm)
  rw [(P.componentAt_toLinkDiagram o c).1, (P.componentAt_toLinkDiagram o c).2, and_comm,
    Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]

/-- **Colourings of sublinks agree**: a colouring of the corners of a planar code is the shading of
a sublink exactly when it is a checkerboard colouring of that sublink of the official code. -/
theorem isSublinkColouring_iff {D : Canon.LinkDiagram} {h : D.IsPlanar}
    {e : (ofUnoriented D.toUnorientedDiagram h).Component ≃ D.Component}
    (he : ∀ x : Fin D.numCrossings × Fin 4,
      e ((ofUnoriented D.toUnorientedDiagram h).componentOf x) = D.componentOf x)
    (S : Finset D.Component) (χ : Fin D.numCrossings × Fin 4 → Bool) :
    IsSublinkColouring (ofUnoriented D.toUnorientedDiagram h) (e ⁻¹' S) χ ↔
      ∃ σ : D.SublinkShading S, σ.shaded = χ := by
  have hS : ∀ x : Fin D.numCrossings × Fin 4,
      (ofUnoriented D.toUnorientedDiagram h).componentOf x ∈ e ⁻¹' (S : Set D.Component) ↔
        D.componentOf x ∈ S := fun x => by
    rw [Set.mem_preimage, he, Finset.mem_coe]
  have hturn : (∀ x, χ (D.turn (D.edge x)) = χ x) → ∀ x, χ (D.turn x) = χ (D.edge x) :=
    fun hf x => (congrArg (fun y => χ (D.turn y)) (D.edge_edge x).symm).trans (hf (D.edge x))
  have key : ∀ (a b : Bool) (p : Prop) [Decidable p], (a ≠ b ↔ p) ↔ a = xor b (decide p) := by
    intro a b p _
    by_cases hp : p <;> cases a <;> cases b <;> simp [hp]
  constructor
  · rintro ⟨hf, hc⟩
    exact ⟨⟨χ, hf, fun x => (hturn hf x).trans ((key _ _ _).1 ((hc x).trans (hS x)))⟩, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.shaded_face, fun x => ((key _ _ _).2 ((hturn σ.shaded_face x).symm.trans
      (σ.shaded_turn x))).trans (hS x).symm⟩

end Published3.Links.Sublinks
