import Canon.HigherFusion.Condensation.Envelope
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Forward

/-!
# The inner condensation of a condensation, as a functor

A condensation `φ` of an object onto `y`, with arrows `f` and `g`, contains a condensation of the
composite `f ∘ g` onto the identity of `y` in the higher category of arrows from `y` to itself. On
the generators of the walking condensation one level down it is a strict map, so by freeness it is
a functor out of the walking condensation, unique up to equivalence.

## Main definitions

* `HigherFusion.Condensation.presentationInner n`: the generators one level down as arrows from `Y`
  to itself.
* `HigherFusion.Condensation.innerCondensation hK φ hy`: the inner condensation of `φ`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

section Classes

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{u}}

/-- Precomposition and postcomposition of classes of coherent transformations commute. -/
theorem mapπ₀_precomp_postcomp (α : F' ⟶ F) (β : G ⟶ G') (c : SSet.π₀ (coherentNat F G)) :
    SSet.mapπ₀ (coherentNat.precomp α G') (SSet.mapπ₀ (coherentNat.postcomp F β) c) =
      SSet.mapπ₀ (coherentNat.postcomp F' β) (SSet.mapπ₀ (coherentNat.precomp α G) c) := by
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, coherentNat.precomp_postcomp]

/-- The classes of functors out of a freely generated higher category are those of the maps out of
its generators. -/
noncomputable def freeClassEquiv {N : ℕ} {P R C : NUpleSimplicialSpace.{u} N} {i : P ⟶ R}
    (hi : IsFreeOn i) (hC : IsCompleteNFoldSegal C) :
    SSet.π₀ (coherentNat R C) ≃ SSet.π₀ (coherentNat P C) :=
  Equiv.ofBijective _ (hi.2 C hC).bijective_mapπ₀

end Classes

variable (n : ℕ)

/-- The presentation of the walking condensation one level down, in the arrows from `Y` to
itself. -/
noncomputable def presentationInner : condensationPresentation.{u} n ⟶
    (condensationPresentation.{u} (n + 1)).homSpace (condensationPresentationY (n + 1))
      (condensationPresentationY (n + 1)) :=
  suspensionHom (shapeInner n) (objMap_shapeInner_suspensionPt n 0)
    (objMap_shapeInner_suspensionPt n 1) ≫ homTo _ _ _

/-- The witness that the generators `g : Y ⟶ X` and `f : X ⟶ Y` have the composite `f ∘ g`. -/
noncomputable def presentationWitness : ((condensationPresentation.{u} (n + 1)).compSpace
    (condensationPresentationY (n + 1)) (condensationPresentationX (n + 1))
      (condensationPresentationY (n + 1))).Obj :=
  objMap (triTo _ _ _) (strictTriangle (shapeTriangle n) (map_firstVertex_zero_shapeTriangle n)
    (map_firstVertex_one_shapeTriangle n) (map_firstVertex_two_shapeTriangle n))

/-- One level down the object `X` is the composite `f ∘ g`. -/
theorem objMap_presentationInner_X :
    objMap (presentationInner.{u} n) (condensationPresentationX n) =
      objMap (compComposite _ _ _ _) (presentationWitness n) := by
  refine Eq.trans ?_ (objMap_compComposite_strictTriangle _ _ _ _).symm
  exact congrArg (objMap (homTo _ _ _))
    (Subtype.ext (congrArg (strictLevel _ 1) (shapeInner_suspendedPoint_X n)))

/-- One level down the object `Y` is the identity of `Y`. -/
theorem objMap_presentationInner_Y :
    objMap (presentationInner.{u} n) (condensationPresentationY n) =
      idHom _ (condensationPresentationY (n + 1)) := by
  refine Eq.trans ?_ (objMap_homTo_identity _)
  refine congrArg (objMap (homTo _ _ _)) (Eq.trans ?_ (strictArrow_toZero _ ?_ ?_))
  · exact Subtype.ext (congrArg (strictLevel _ 1) (shapeInner_suspendedPoint_Y n))
  all_goals
    change ((condensationPresentation.{u} (n + 1)).map _ ≫
      (condensationPresentation.{u} (n + 1)).map _).app (op ⦋0⦌) _ = _
    rw [← Functor.map_comp, ← op_comp, firstVertex_comp_toZero, op_id,
        CategoryTheory.Functor.map_id]
    rfl

variable {n} {K : NUpleSimplicialSpace.{u} (n + 1)}

/-- **The inner condensation** of a condensation `φ` in `K` of an object onto `y`: the class of
functors from the walking condensation one level down to the arrows from `y` to itself that `φ`
gives on the generators. -/
noncomputable def innerCondensation (hK : IsCompleteNFoldSegal K)
    (φ : condensationPresentation.{u} (n + 1) ⟶ K) {y : K.Obj}
    (hy : objMap φ (condensationPresentationY (n + 1)) = y) :
    SSet.π₀ (coherentNat (condensationShape.{u} n) (K.homSpace y y)) :=
  (freeClassEquiv (isFreeOn_condensationShapeUnit n) (isCompleteNFoldSegal_homSpace hK y y)).symm
    (SSet.π₀.mk (coherentNat.ofNatTrans (presentationInner n ≫ homSpaceMapOfEq φ hy hy)))

variable (hK : IsCompleteNFoldSegal K) (φ : condensationPresentation.{u} (n + 1) ⟶ K) {y : K.Obj}
  (hy : objMap φ (condensationPresentationY (n + 1)) = y)

/-- On the generators the inner condensation is given by `φ`. -/
theorem precomp_innerCondensation :
    SSet.mapπ₀ (coherentNat.precomp (condensationShapeUnit n) _) (innerCondensation hK φ hy) =
      SSet.π₀.mk (coherentNat.ofNatTrans (presentationInner n ≫ homSpaceMapOfEq φ hy hy)) :=
  (freeClassEquiv (isFreeOn_condensationShapeUnit n)
    (isCompleteNFoldSegal_homSpace hK y y)).apply_symm_apply _

/-- The inner condensation is the only class that `φ` gives on the generators. -/
theorem eq_innerCondensation {c : SSet.π₀ (coherentNat (condensationShape.{u} n) (K.homSpace y y))}
    (hc : SSet.mapπ₀ (coherentNat.precomp (condensationShapeUnit n) _) c =
      SSet.π₀.mk (coherentNat.ofNatTrans (presentationInner n ≫ homSpaceMapOfEq φ hy hy))) :
    c = innerCondensation hK φ hy :=
  (Equiv.eq_symm_apply _).2 hc

/-- The value of the inner condensation at a generating object. -/
theorem evalAt_innerCondensation (p : (condensationPresentation.{u} n).Obj) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (objMap (condensationShapeUnit n) p))
        (innerCondensation hK φ hy) =
      SSet.π₀.mk (objMap (homSpaceMapOfEq φ hy hy) (objMap (presentationInner n) p)) := by
  rw [← coherentNat.precomp_evalAt, SSet.mapπ₀_comp_apply, precomp_innerCondensation,
    SSet.mapπ₀_mk, coherentNat.evalAt_ofNatTrans]
  rfl

end HigherFusion.Condensation
