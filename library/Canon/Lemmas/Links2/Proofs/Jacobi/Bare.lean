/-
The skeleton without vertices.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces
import Canon.Other.Proofs.FiniteType.Jacobi.Product
import Canon.Published2.JacobiDiagram.Bare

/-!
# The bare skeleton

Among the Jacobi diagrams of the proofs on `m` strands with coloured legs, the one with no vertices
and no legs is the official bare skeleton.  Their classes, the units of the products of the two
spaces of diagrams, correspond to each other.

## Main statements

* `Published2.Links.JacobiBare.nonempty_matching_iff`: a diagram of the proofs is the official bare
  skeleton exactly if it is isomorphic to the diagram without vertices and legs.
* `Published2.Links.JacobiBare.tangleSpaceEquiv_bareClass`: the classes agree.
-/

noncomputable section

open Jacobi Canon.FiniteType Published2.Links.Jacobi

namespace Published2.Links.JacobiBare

variable {m : ℕ} {C : Type}

/-- The diagram without vertices and legs is the official bare skeleton. -/
def matchingBare (m : ℕ) (C : Type) :
    Matching (JacobiDiagram.bare ((Skeleton.strands m).Component ⊕ C))
      (Canon.FiniteType.JacobiDiagram.bare m C) where
  vertex := (Equiv.equivOfIsEmpty Empty (Fin 0) :)
  leg := ⟨Empty.elim, fun a => by rcases a with ⟨_, p⟩ | j <;> exact Fin.elim0 (by assumption),
    fun a => a.elim, fun a => by rcases a with ⟨_, p⟩ | j <;> exact Fin.elim0 (by assumption)⟩
  mate_apply a := by rcases a with ⟨v, _⟩ | l <;> contradiction
  point _ := rfl
  mem_colour j := Fin.elim0 j

/-- **The bare skeletons agree**: a diagram of the proofs on `m` strands is the official bare
skeleton exactly if it is the diagram without vertices and legs, up to isomorphism. -/
theorem nonempty_matching_iff (D : Canon.FiniteType.JacobiDiagram (Skeleton.strands m) C) :
    Nonempty (Matching (JacobiDiagram.bare ((Skeleton.strands m).Component ⊕ C)) D) ↔
      Nonempty ((Canon.FiniteType.JacobiDiagram.bare m C).Iso D) := by
  refine ⟨fun ⟨e⟩ => (matchingBare m C).nonempty_iso e (b := false) (.refl _ _), fun ⟨f⟩ => ?_⟩
  have hp : ∀ x, D.numPoints x = 0 := fun x => (congrFun f.numPoints_eq x).symm
  have hT : Tip D → False := fun a => by
    rcases a with ⟨x, p⟩ | j
    exacts [Fin.elim0 (p.cast (hp x)), Fin.elim0 (f.legEquiv.symm j)]
  exact ⟨{
    vertex := (matchingBare m C).vertex.trans f.vertexEquiv
    leg := ⟨Empty.elim, fun a => (hT a).elim, fun a => a.elim, fun a => (hT a).elim⟩
    mate_apply := fun a => by rcases a with ⟨v, _⟩ | l <;> contradiction
    point := fun x => (List.ofFn_eq_nil_iff.2 (hp x)).symm
    mem_colour := fun j => Fin.elim0 (f.legEquiv.symm j) }⟩

/-- **The classes of the bare skeletons agree.** -/
theorem tangleSpaceEquiv_bareClass (R : Type*) [CommRing R] :
    tangleSpaceEquiv R (Skeleton.strands m) C JacobiSpace.bareClass =
      JacobiDiagram.bareClass R (BasedSpace.basedKinds Sum.isLeft C) :=
  tangleSpaceEquiv_mk R (matchingBare m C) _

end Published2.Links.JacobiBare

end
