import Canon.Lemmas.Links3.Proofs.HigherCat.ChangeOfObjects
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PointingSpace

/-!
# Pointed objects of a symmetric monoidal threefold Segal space

The proofs point the objects of a diagram of threefold Segal spaces over Segal's category by the
morphisms from the images of an object.  At each index the space of pointings is a homotopy fibre
product of the source map, and the diagram of pointed objects has as value the official change of
objects along the targets of the pointings.

## Main results

* `Published3.Links.Pointings.pointings_obj`, `pointings_map`: the spaces of pointings.
* `Published3.Links.Pointings.pointedSpace_obj`: the change of objects along the targets.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat BraidedDualizability.FramedPart
  BraidedDualizability.FramedPointing

namespace Published3.Links.Pointings

variable (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)
  (e : (((firstDirection T).obj (0 : ℕ)) _⦋0⦌) _⦋0⦌)

/-- The space of pointings at `m` is the homotopy fibre product of the source map with the image of
the object: an edge with a path from its source to this image. -/
theorem pointings_obj (m : SegalGamma) : (pointings T e).obj m =
    hoPullback ((endMap T 0).app m) (SSet.const (baseObj T e m) : Δ[0] ⟶ _) :=
  rfl

/-- The maps between the spaces of pointings are those of the homotopy fibre products. -/
theorem pointings_map {m k : SegalGamma} (f : m ⟶ k) : (pointings T e).map f =
    hoPullback.map ((edges T).map f) (𝟙 Δ[0]) ((objects T).map f)
      ((endMap T 0).naturality f).symm ((baseNat T e).naturality f).symm :=
  rfl

/-- The target of the edges in the first direction, in the space of objects. -/
def target (X : NUpleSimplicialSpace.{u} 3) : X.obj (op (firstIndex 1)) ⟶ X.core :=
  X.map (eqToHom (funext fun j => (firstIndex_zero_apply j).symm) ≫
    (sliceFunctor 0 (zeroIndex 3)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op

/-- The diagram of pointed objects has at `m` the change of objects along the targets of the
pointings. -/
theorem pointedSpace_obj (m : SegalGamma) : (pointedSpace T e).obj m =
    changeOfObjects (T.obj m)
      (hoPullback.fst ((endMap T 0).app m) (SSet.const (baseObj T e m) : Δ[0] ⟶ _) ≫
        target (T.obj m)) := by
  refine (ChangeOfObjects.repointed_obj T (targetMap T e) m).trans
    (congrArg (changeOfObjects (T.obj m)) ((Category.assoc _ _ _).trans
      (congrArg (hoPullback.fst _ _ ≫ ·) ?_)))
  refine (congrArg (· ≫ _) ((T.obj m).map_comp _ _).symm).trans
    (((T.obj m).map_comp _ _).symm.trans (congrArg (fun t => (T.obj m).map (Quiver.Hom.op t)) ?_))
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (sliceFunctor 0 (zeroIndex 3)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
      (hom_firstIndex_zero_ext _ _))

end Published3.Links.Pointings
