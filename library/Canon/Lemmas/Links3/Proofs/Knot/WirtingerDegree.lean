import Canon.Lemmas.Links3.Proofs.Knot.WirtingerGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Wirtinger
import Canon.Published3.Knot.WirtingerDegree

/-!
# The degree on the group of a diagram and on that of its code

The official homomorphism from the group of an oriented diagram to the infinite cyclic group takes
every meridian to the generator. The homomorphism of the proofs does the same with the generators of
the group presented by the code of the diagram. These generators are inverse to meridians, so the
two homomorphisms are inverse to each other.
-/

namespace Published3.Links.Wirtinger

open Diagram Published3.Wirtinger

variable {P : PD} (o : P.Orientation)

/-- **The degree.**  The degree on the group of a code is inverse to the degree on the group of the
diagram. -/
theorem wirtingerDegree_eq :
    (P.toLinkDiagram o).wirtingerDegree = (degree o)⁻¹.comp (groupEquiv o).toMonoidHom := by
  have h : ∀ a, degree o (meridian o a) = Multiplicative.ofAdd 1 := fun a =>
    congrFun (congrArg Subtype.val ((homEquiv (Multiplicative ℤ) o).apply_symm_apply _)) a
  rw [← homCongr_eq_comp]
  refine Canon.LinkDiagram.WirtingerGroup.hom_ext (fun s => ?_) fun k => ?_
  · rw [homCongr_arcGen, Canon.LinkDiagram.wirtingerDegree_arcGen, MonoidHom.inv_apply, inv_inv, h]
  · rw [homCongr_circleGen, MonoidHom.inv_apply, inv_inv, h]
    exact Canon.LinkDiagram.IsWirtingerLabelling.hom_circleGen _ _ k

end Published3.Links.Wirtinger
