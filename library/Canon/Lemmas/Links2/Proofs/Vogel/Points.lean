/-
Connected diagrams on three points, their permutations and the tripod in the two forms.
-/
import Canon.Lemmas.Links2.Proofs.Vogel.Lambda
import Canon.Published2.JacobiDiagram.PermuteLegs
import Canon.Published2.JacobiDiagram.Tripod

/-!
# Diagrams on three points

The space `Canon.FiniteType.ThreePointSpace R` of connected diagrams on three fixed points modulo AS
and IHX is the connected part of the official space of uni-trivalent graphs with three named legs.
The permutations of the three points act on the two spaces in the same way, and the tripod of the
one is the tripod of the other.

## Main definitions

* `Published2.Links.Vogel.connEquiv R`: the isomorphism of the two spaces.

## Main statements

* `Published2.Links.Vogel.isConnectedLegged_iff`: connected diagrams with named legs.
* `Published2.Links.Vogel.connEquiv_permutePoints`: the action of the permutations.
* `Published2.Links.Vogel.ofLegged_ofDiagram_tripod`, `Published2.Links.Vogel.connEquiv_tripod`: the
  tripods.
-/

noncomputable section

namespace Published2.Links.Vogel

open Canon.FiniteType (JacobiDiagram JacobiModule Skeleton ThreePointSpace permutePoints)
open Canon.FiniteType.LeggedGraph (ofDiagram)
open Jacobi (Diagram Space)

/-- A diagram without skeleton is connected with exactly one leg of each colour exactly when it is
given by a connected graph of the official kind, whose legs are named by the colours. -/
theorem isConnectedLegged_iff {L : Type} (P : JacobiDiagram (Skeleton.circles 0) L) :
    P.IsConnectedLegged ↔ ∃ (_ : Finite L) (h : Function.Bijective P.colour),
      (Diagram.ofLegged (ofDiagram P h)).Connected := by
  constructor
  · rintro ⟨hP, h⟩
    have : Finite L := Finite.of_surjective _ h.2
    exact ⟨this, h, (connected_ofLegged_ofDiagram_iff P h).2 hP⟩
  · rintro ⟨_, h, hD⟩
    exact ⟨(connected_ofLegged_ofDiagram_iff P h).1 hD, h⟩

section Space

variable (R : Type) [CommRing R]

/-- The space of connected diagrams on three fixed points modulo AS and IHX is the connected part
of the official space of graphs with three named legs. -/
def connEquiv : ThreePointSpace R ≃ₗ[R] Jacobi.connSubmodule R (Fin 3) :=
  (LinearEquiv.ofInjective (toSpace R) (toSpace_injective R)).trans
    (LinearEquiv.ofEq _ _ (range_toSpace R))

/-- The isomorphism keeps every diagram. -/
theorem coe_connEquiv (u : ThreePointSpace R) : (connEquiv R u : Space R (Fin 3)) = toSpace R u :=
  rfl

/-- The permutations of the three points act in the same way on the two spaces. -/
theorem connEquiv_permutePoints (σ : Equiv.Perm (Fin 3)) (u : ThreePointSpace R) :
    connEquiv R (permutePoints R σ u) =
      Published2.JacobiDiagram.permuteLegs R (Fin 3) σ (connEquiv R u) :=
  Subtype.ext (toSpace_permutePoints R σ u)

omit [CommRing R] in
/-- The tripod of the proofs, with its legs named by the points, is the official tripod. -/
theorem ofLegged_ofDiagram_tripod :
    Diagram.ofLegged (ofDiagram Canon.FiniteType.JacobiDiagram.tripod
      Canon.FiniteType.JacobiDiagram.isThreePointDiagram_tripod.2) =
        Published2.JacobiDiagram.tripod := by
  refine Diagram.ext fun x => ?_
  obtain ⟨a, rfl⟩ := (Canon.FiniteType.LeggedGraph.portEquiv _
    Canon.FiniteType.JacobiDiagram.isThreePointDiagram_tripod.2).surjective x
  rw [pair_ofDiagram]
  rcases a with ⟨v, i⟩ | ⟨c, q⟩ | j
  · rfl
  · exact c.elim Fin.elim0 Fin.elim0
  · rfl

/-- The classes of the tripods agree. -/
theorem connEquiv_tripod :
    connEquiv R (Canon.FiniteType.tripod R) = Published2.JacobiDiagram.tripodClass R := by
  refine Subtype.ext ((toSpace_mk R _ _).trans ?_)
  rw [ofLegged_ofDiagram_tripod]
  exact (Diagram.cls_fin 1 Published2.JacobiDiagram.tripod).symm

end Space

end Published2.Links.Vogel
