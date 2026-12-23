import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherFusion.Condensation.ShapeObjects

/-!
# The objects of the walking chains

The presentation of the walking chain of bimodules has only the objects `X_j` and `Y_j`, the
objects of its copies of the walking condensation, so up to paths the walking chain has no others.

## Main results

* `HigherFusion.Condensation.bimoduleShape_obj_eq`: the objects of the presentation.
* `HigherFusion.Condensation.π₀_mk_walkingChains_obj`: the objects of the chains, up to paths.
* `HigherFusion.Condensation.objMap_copies_X`, `HigherFusion.Condensation.objMap_copies_Y`: the
  copy at `j` carries `X` to `X_j` and `Y` to `Y_j`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The constant map at `p` has value `p`. -/
theorem objMap_constantAt {P A : NUpleSimplicialSpace.{u} n} (p : P.Obj) (a : A.Obj) :
    objMap (constantAt p A) a = p := by
  refine (const_app_vertex _ _).trans ?_
  rw [hom_zeroIndex_ext (toZero (zeroIndex n)) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The object `Y_j`. -/
noncomputable def bimoduleShapeY (n : ℕ) : vertexPoints.{u} n ⟶ bimoduleShape.{u} n :=
  pointsAt n (condensationPresentationY (n + 1)) ≫ pushout.inr _ _

/-- **The objects of the walking chain of bimodules.** They are the objects `X_j` and `Y_j`. -/
theorem bimoduleShape_obj_eq (k : Fin (n + 1) → SimplexCategory)
    (p : ((bimoduleShape.{u} n).obj k).Obj) :
    ∃ j, p = objMap ((bimoduleShapeX n).app k) j ∨ p = objMap ((bimoduleShapeY n).app k) j := by
  have h := ((IsPushout.of_hasPushout (vertexFacesι.{u} n)
    (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k)
  rcases Types.eq_or_eq_of_isPushout ((h.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) p with
    ⟨⟨f⟩, rfl⟩ | ⟨⟨a, j⟩, rfl⟩
  · let q : ((vertexFaces.{u} n).obj k).Obj := ⟨⟨f⟩, fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl⟩
    exact ⟨objMap ((vertexFacesCollapse n).app k) q, Or.inr (congrArg (fun t => objMap t q) h.w)⟩
  · refine ⟨j, (eq_X_or_eq_Y_condensationShape n a).imp ?_ ?_⟩ <;> intro ha <;>
      exact congrArg (objMap ((pushout.inr (vertexFacesι.{u} n)
          (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k))
        (Prod.ext (ha.trans (objMap_constantAt _ j).symm) rfl)

variable (k : Fin (n + 1) → SimplexCategory)

/-- Up to paths, every object of a walking chain is some `X_j` or some `Y_j`. -/
theorem π₀_mk_walkingChains_obj (z : ((walkingChains.{u} n).obj k).Obj) :
    ∃ j, SSet.π₀.mk z = SSet.π₀.mk (objMap ((walkingChainsUnit.{u} n).app k)
          (objMap ((bimoduleShapeX n).app k) j)) ∨
      SSet.π₀.mk z = SSet.π₀.mk (objMap ((walkingChainsUnit.{u} n).app k)
          (objMap ((bimoduleShapeY n).app k) j)) := by
  obtain ⟨p, hp⟩ := exists_objMap_of_isFreeOn (isFreeOn_walkingChainsUnit k) z
  obtain ⟨j, rfl | rfl⟩ := bimoduleShape_obj_eq k p
  exacts [⟨j, .inl hp.symm⟩, ⟨j, .inr hp.symm⟩]

/-- The copy at `j` of the presentation of the walking condensation carries an object `q` to the
object that `q` marks at `j`. -/
theorem objMap_copies (j : ((vertexPoints.{u} n).obj k).Obj)
    (q : (condensationPresentation.{u} (n + 1)).Obj) :
    objMap (lift (𝟙 _) (constantAt j _) ≫ (pushout.inr (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k) q =
      objMap ((pointsAt n q ≫ pushout.inr (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k) j :=
  congrArg (objMap ((pushout.inr (vertexFacesι.{u} n)
      (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k))
    (Prod.ext (objMap_constantAt q j).symm (objMap_constantAt j q))

/-- The copy at `j` carries `X` to `X_j`. -/
theorem objMap_copies_X (j : ((vertexPoints.{u} n).obj k).Obj) :
    objMap (lift (𝟙 _) (constantAt j _) ≫ (pushout.inr (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k)
        (condensationPresentationX (n + 1)) = objMap ((bimoduleShapeX n).app k) j :=
  objMap_copies k j _

/-- The copy at `j` carries `Y` to `Y_j`. -/
theorem objMap_copies_Y (j : ((vertexPoints.{u} n).obj k).Obj) :
    objMap (lift (𝟙 _) (constantAt j _) ≫ (pushout.inr (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k)
        (condensationPresentationY (n + 1)) = objMap ((bimoduleShapeY n).app k) j :=
  objMap_copies k j _

end HigherFusion.Condensation
