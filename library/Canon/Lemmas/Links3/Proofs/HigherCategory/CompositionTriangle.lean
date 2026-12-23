import Canon.Lemmas.Links3.Proofs.HigherCategory.ChainEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Calculus
import Canon.Published3.SegalSpace.Composition

/-!
# Triangles and compositions

The triangles `Canon.MultiSimplicialSpace.Triangle p q r`, which exhibit `r` as a composite of `p`
and `q`, are the official compositions `Published3.SegalSpace.Composition` of these arrows.

## Main results

* `Published3.Links.ChainSpace.isComposite_iff`: a chain is a composition exactly if its official
  counterpart is one.
* `Published3.Links.ChainSpace.triangleEquiv`: the bijection of triangles and compositions.
* `Published3.Links.ChainSpace.triangleEquiv_apply`: it keeps the simplex of `X`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom Triangle IsComposite)

namespace Published3.Links.ChainSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {x y z : X.Obj}

private theorem objMap_eq_iff {a b : X.Obj} (p : (Hom (X := X) a b).Object)
    {F : Canon.MultiSimplicialSpace.chainSpace (a := ⦋2⦌) ![x, y, z] ⟶ Hom (X := X) a b}
    {G : SegalSpace.chainSpace X ![x, y, z] ⟶ SegalSpace.mappingSpace X a b}
    (h : F ≫ (MappingSpace.homIso a b).hom = (chainSpaceIso ![x, y, z]).hom ≫ G)
    (c : (Canon.MultiSimplicialSpace.chainSpace (a := ⦋2⦌) ![x, y, z]).Object) :
    objMap G (objMap (chainSpaceIso ![x, y, z]).hom c) = objMap (MappingSpace.homIso a b).hom p ↔
      (objMap F c).1 = p.1 := by
  have hc : objMap G (objMap (chainSpaceIso ![x, y, z]).hom c) =
      objMap (MappingSpace.homIso a b).hom (objMap F c) :=
    congrArg (fun t => objMap t c) h.symm
  have hinj : Function.Injective (objMap (MappingSpace.homIso a b).hom) :=
    ((isIso_iff_bijective ((((MappingSpace.homIso a b).hom.app _).app _))).1 inferInstance).1
  exact (Eq.congr_left hc).trans (hinj.eq_iff.trans Subtype.ext_iff)

variable (p : (Hom (X := X) x y).Object) (q : (Hom (X := X) y z).Object)
  (r : (Hom (X := X) x z).Object)

/-- A chain exhibits `r` as a composite of `p` and `q` exactly if its official counterpart has these
three sides. -/
theorem isComposite_iff (c : (Canon.MultiSimplicialSpace.chainSpace (a := ⦋2⦌) ![x, y, z]).Object) :
    IsComposite p q r c.1 ↔
      objMap (SegalSpace.chainSpace.restrict (SimplexCategory.δ 2)
          (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (objMap (chainSpaceIso ![x, y, z]).hom c) =
        objMap (MappingSpace.homIso x y).hom p ∧
      objMap (SegalSpace.chainSpace.restrict (SimplexCategory.δ 0)
          (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (objMap (chainSpaceIso ![x, y, z]).hom c) =
        objMap (MappingSpace.homIso y z).hom q ∧
      objMap (SegalSpace.chainSpace.restrict (SimplexCategory.δ 1)
          (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (objMap (chainSpaceIso ![x, y, z]).hom c) =
        objMap (MappingSpace.homIso x z).hom r :=
  .symm <| and_congr (objMap_eq_iff p (firstEdge_agreement x y z) c) <|
    and_congr (objMap_eq_iff q (secondEdge_agreement x y z) c)
      (objMap_eq_iff r (longEdge_agreement x y z) c)

/-- The triangles with given sides are the official compositions with these sides. -/
def triangleEquiv : Triangle p q r ≃ SegalSpace.Composition
    (objMap (MappingSpace.homIso x y).hom p) (objMap (MappingSpace.homIso y z).hom q)
      (objMap (MappingSpace.homIso x z).hom r) :=
  (Equiv.subtypeSubtypeEquivSubtype fun hσ =>
    Canon.MultiSimplicialSpace.mem_chainSubcomplex_of_simplexVertex hσ.simplexVertex_eq).symm.trans
      ((((chainSpaceIso ![x, y, z]).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)).toEquiv.subtypeEquiv
        (isComposite_iff p q r))

/-- A triangle and its official composition are the same simplex of `X`. -/
theorem triangleEquiv_apply (t : Triangle p q r) : (triangleEquiv p q r t).1.1 =
    (((sliceIso X).hom.app (op ⦋2⦌)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) t.1 :=
  rfl

end Published3.Links.ChainSpace
