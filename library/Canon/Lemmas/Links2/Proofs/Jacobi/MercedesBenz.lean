/-
The Mercedes-Benz diagram of the proofs is the official one.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Jacobi
import Canon.Published2.JacobiDiagram.MercedesBenz

/-!
# The Mercedes-Benz diagram

The closed diagram with one trivalent vertex and three points on a circle is the same in the proofs
and officially, and so are the classes of the two diagrams.

## Main statements

* `Published2.Links.Jacobi.mercedesBenzMatching`: the two diagrams agree.
* `Published2.Links.Jacobi.closedSpaceEquiv_mercedesBenzClass`: their classes agree.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

/-- The Mercedes-Benz diagram of the proofs is the official one, read as a diagram on the only
circle of the skeleton: its vertex, its three points in their order on the circle and its edges are
the same. -/
def mercedesBenzMatching :
    Matching (Published2.JacobiDiagram.mercedesBenz.embedSites (isPartialInv_equiv circleSites))
      Canon.FiniteType.JacobiDiagram.mercedesBenz where
  vertex := Equiv.refl (Fin 1)
  leg :=
    { toFun := fun i : Fin 3 => .inl ⟨.inl 0, i⟩
      invFun := Sum.elim (fun x => x.2) fun j => j.elim0
      left_inv := fun _ => rfl
      right_inv := by
        rintro (⟨x | x, i⟩ | j)
        · obtain rfl : x = 0 := Subsingleton.elim _ _
          rfl
        · exact x.elim0
        · exact j.elim0 }
  mate_apply := by
    rintro (⟨v, i⟩ | i)
    · rfl
    · rfl
  point := by
    rintro (x | x)
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      rfl
    · exact x.elim0
  mem_colour j := j.elim0

/-- The classes of the Mercedes-Benz diagram in the two spaces of closed diagrams agree, over every
field. -/
theorem closedSpaceEquiv_mercedesBenzClass (K : Type*) [Field K] :
    closedSpaceEquiv K (Canon.FiniteType.mercedesBenzClass K) =
      Published2.JacobiDiagram.mercedesBenzClass K :=
  closedSpaceEquiv_mk K mercedesBenzMatching _

end Published2.Links.Jacobi
