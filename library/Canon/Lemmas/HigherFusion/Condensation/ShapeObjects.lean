import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherFusion.Condensation.FullSubComplete
import Canon.Lemmas.HigherFusion.Condensation.ObjectComponents
import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The objects of the walking condensation

The presentation of the walking condensation has two objects, `X` and `Y`, and the objects of a
freely generated higher category are, up to paths, those of its generators.

## Main results

* `HigherFusion.Condensation.exists_objMap_of_isFreeOn`
* `HigherFusion.Condensation.eq_X_or_eq_Y_condensationShape`
* `HigherFusion.Condensation.π₀_mk_obj_eq_X_or_Y`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The end `v` of a suspended point is the object `v` of the suspension. -/
theorem map_firstVertex_suspendedPoint {P : NUpleSimplicialSpace.{u} n} (p : P.Obj) (v : Fin 2) :
    (((suspension.obj P).map (firstVertex n (a := ⦋1⦌) v).op).app (op ⦋0⦌)) (suspendedPoint p) =
      suspensionPt P v := by
  refine SuspensionSimplex.ext_of_isConstantMap ?_ rfl
  exact Category.comp_id _

/-- The triangle of the presentation, as a point of its level `(2, 0, …, 0)`. -/
noncomputable def shapeTriangle (n : ℕ) :
    ((condensationPresentation.{u} (n + 1)).obj (op (firstIndex n ⦋2⦌))) _⦋0⦌ :=
  generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ :
    representable.{u} (firstIndex n ⦋2⦌) ⟶ condensationPresentation.{u} (n + 1))

/-- The suspended presentation inside the presentation one level up. -/
noncomputable def shapeInner (n : ℕ) :
    suspension.obj (condensationPresentation.{u} n) ⟶ condensationPresentation.{u} (n + 1) :=
  pushout.inr _ _

/-- The vertex `0` of the triangle is `Y`. -/
theorem map_firstVertex_zero_shapeTriangle (n : ℕ) :
    ((condensationPresentation.{u} (n + 1)).map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌)
      (shapeTriangle n) = condensationPresentationY (n + 1) := by
  refine (generatorValue_representableMap_comp _ _).symm.trans (congrArg generatorValue ?_)
  refine Eq.trans ?_ (congrArg (· ≫ pushout.inl _ _) (firstVertex_inl_loopTriangle n).1)
  exact (Category.assoc _ _ _).symm

/-- The vertex `1` of the triangle is `X`. -/
theorem map_firstVertex_one_shapeTriangle (n : ℕ) :
    ((condensationPresentation.{u} (n + 1)).map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌)
      (shapeTriangle n) = condensationPresentationX (n + 1) := by
  refine (generatorValue_representableMap_comp _ _).symm.trans (congrArg generatorValue ?_)
  exact (Category.assoc _ _ _).symm

/-- The vertex `2` of the triangle is `Y`. -/
theorem map_firstVertex_two_shapeTriangle (n : ℕ) :
    ((condensationPresentation.{u} (n + 1)).map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌)
      (shapeTriangle n) = condensationPresentationY (n + 1) := by
  refine (generatorValue_representableMap_comp _ _).symm.trans (congrArg generatorValue ?_)
  refine Eq.trans ?_ (congrArg (· ≫ pushout.inl _ _) (firstVertex_inl_loopTriangle n).2)
  exact (Category.assoc _ _ _).symm

/-- The object `X` one level down is glued to the long side of the triangle. -/
theorem shapeInner_suspendedPoint_X (n : ℕ) :
    ((shapeInner.{u} n).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌)
        (suspendedPoint (condensationPresentationX n)) =
      ((condensationPresentation.{u} (n + 1)).map (firstHom n (SimplexCategory.δ (1 : Fin
          3))).op).app
        (op ⦋0⦌) (shapeTriangle n) := by
  have h := congrArg (fun t => pushout.inl _ _ ≫ t) (pushout.condition
    (f := loopTrianglePair.{u} n)
    (g := suspendedPair (condensationPresentationData.{u} n).2.1 (condensationPresentationData.{u}
        n).2.2))
  rw [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc, pushout.inl_desc_assoc,
    Category.assoc] at h
  refine Eq.trans ?_ ((congrArg generatorValue h).symm.trans
    (generatorValue_representableMap_comp _ _))
  exact congrArg (((shapeInner.{u} n).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌))
    (generatorValue_desc _).symm

/-- The object `Y` one level down is glued to the identity of `Y`. -/
theorem shapeInner_suspendedPoint_Y (n : ℕ) :
    ((shapeInner.{u} n).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌)
        (suspendedPoint (condensationPresentationY n)) =
      ((condensationPresentation.{u} (n + 1)).map (toZero (firstIndex n ⦋1⦌)).op).app
        (op ⦋0⦌) (condensationPresentationY (n + 1)) := by
  have h := congrArg (fun t => pushout.inr _ _ ≫ t) (pushout.condition
    (f := loopTrianglePair.{u} n)
    (g := suspendedPair (condensationPresentationData.{u} n).2.1 (condensationPresentationData.{u}
        n).2.2))
  rw [loopTrianglePair, suspendedPair, pushout.inr_desc_assoc, pushout.inr_desc_assoc,
    Category.assoc] at h
  refine Eq.trans ?_ ((congrArg generatorValue h).symm.trans
    (generatorValue_representableMap_comp _ _))
  exact congrArg (((shapeInner.{u} n).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌))
    (generatorValue_desc _).symm

/-- Both objects of the suspended presentation are glued to `Y`. -/
theorem objMap_shapeInner_suspensionPt (n : ℕ) (v : Fin 2) :
    objMap (shapeInner.{u} n) (suspensionPt _ v) = condensationPresentationY (n + 1) := by
  rw [← map_firstVertex_suspendedPoint (condensationPresentationY.{u} n) v]
  refine (congrArg (fun t => t.app (op ⦋0⦌) (suspendedPoint (condensationPresentationY n)))
    ((shapeInner.{u} n).naturality (firstVertex n (a := ⦋1⦌) v).op)).trans ?_
  change ((condensationPresentation.{u} (n + 1)).map _).app (op ⦋0⦌)
    (((shapeInner.{u} n).app _).app (op ⦋0⦌) (suspendedPoint (condensationPresentationY n))) = _
  rw [shapeInner_suspendedPoint_Y]
  change ((condensationPresentation.{u} (n + 1)).map _ ≫
    (condensationPresentation.{u} (n + 1)).map _).app (op ⦋0⦌) _ = _
  rw [← Functor.map_comp, ← op_comp, firstVertex_comp_toZero, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **Objects of a free higher category.** Every object lies in the path component of the image
of a generating object: the full subobject on these components has the universal property. -/
theorem exists_objMap_of_isFreeOn {P R : NUpleSimplicialSpace.{u} n} {i : P ⟶ R}
    (hi : IsFreeOn i) (z : R.Obj) :
    ∃ p : P.Obj, SSet.π₀.mk (objMap i p) = SSet.π₀.mk z := by
  let S : Set (SSet.π₀ (R.obj (op (zeroIndex n)))) :=
    Set.range fun p : P.Obj => SSet.π₀.mk (objMap i p)
  have hv : ∀ {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} (x : (P.obj K).obj L),
      (i.app K).app L x ∈ (fullSubLevel R S K.unop).obj L := fun {K L} x v j => by
    refine ⟨vertex (n := L.unop) ((P.map v.op).app L x) j, congrArg SSet.π₀.mk ?_⟩
    refine (NatTrans.naturality_apply (i.app (op (zeroIndex n))) _ _).trans ?_
    exact congrArg (fun t => vertex (n := L.unop) t j)
      (congrArg (fun t => t.app L x) (i.naturality v.op))
  let i' : P ⟶ fullSub R S :=
    { app := fun K =>
        { app := fun L => ↾fun x => ⟨(i.app K).app L x, hv x⟩
          naturality := fun _ _ θ => by
            refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
            exact NatTrans.naturality_apply (i.app K) θ x }
      naturality := fun _ _ φ => by
        ext L x
        exact Subtype.ext (congrArg (fun t => t.app L x) (i.naturality φ)) }
  obtain ⟨c, hc⟩ := (hi.2 _ (isCompleteNFoldSegal_fullSub hi.1 S)).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans i'))
  obtain ⟨r, rfl⟩ := c.mk_surjective
  have hι : i' ≫ fullSubι R S = i := rfl
  have h₁ := congrArg (SSet.mapπ₀ (coherentNat.postcomp P (fullSubι R S))) hc
  rw [← SSet.mapπ₀_comp_apply, ← coherentNat.precomp_postcomp, SSet.mapπ₀_comp_apply,
    SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans, hι] at h₁
  have h₂ : SSet.π₀.mk ((coherentNat.postcomp R (fullSubι R S)).app (op ⦋0⦌) r) =
      SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 R)) := by
    refine (hi.2 R hi.1).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk (x₀ := coherentNat.ofNatTrans (𝟙 R)), coherentNat.precomp_ofNatTrans,
      Category.comp_id]
    exact h₁
  have h₃ := congrArg (SSet.mapπ₀ (coherentNat.evalAt (G := R) (op (zeroIndex n)) z)) h₂
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.evalAt_ofNatTrans, ← NatTrans.comp_app_apply,
    coherentNat.postcomp_evalAt] at h₃
  let w := (coherentNat.evalAt (G := fullSub R S) (op (zeroIndex n)) z).app (op ⦋0⦌) r
  have hw := mem_componentsSubcomplex_zero.1 (w.2 (𝟙 _))
  rw [op_id, CategoryTheory.Functor.map_id] at hw
  obtain ⟨p, hp⟩ := hw
  exact ⟨p, hp.trans h₃⟩

/-- An object of a representable at the zero index is a vertex of the index. -/
theorem objMap_representable {N : ℕ} {a : Fin N → SimplexCategory}
    {P : NUpleSimplicialSpace.{u} N} (f : representable.{u} a ⟶ P) (h : zeroIndex N ⟶ a) :
    objMap f ⟨h⟩ = generatorValue (representableMap h ≫ f) :=
  congrArg (fun t => objMap f t) (ULift.ext _ _ (Category.id_comp h).symm)

/-- Every object of the presentation of the walking condensation is `X` or `Y`. -/
theorem eq_X_or_eq_Y_condensationShape (n : ℕ) (z : (condensationPresentation.{u} (n + 1)).Obj) :
    z = condensationPresentationX (n + 1) ∨ z = condensationPresentationY (n + 1) := by
  let P := condensationPresentationData.{u} n
  obtain ⟨t, rfl⟩ | ⟨s, rfl⟩ := Types.eq_or_eq_of_isPushout
    ((IsPushout.of_hasPushout (loopTrianglePair.{u} n) (suspendedPair P.2.1 P.2.2)).map
      ((evaluation _ _).obj (op (zeroIndex (n + 1))) ⋙ (evaluation _ _).obj (op ⦋0⦌))) z
  · obtain ⟨s, rfl⟩ | ⟨y, rfl⟩ := Types.eq_or_eq_of_isPushout
      ((IsPushout.of_hasPushout
        (coprod.desc (representableMap.{u} (firstVertex n (a := ⦋2⦌) 0))
          (representableMap (firstVertex n (a := ⦋2⦌) 2)))
        (coprod.desc (𝟙 (representable.{u} (zeroIndex (n + 1)))) (𝟙 _))).map
        ((evaluation _ _).obj (op (zeroIndex (n + 1))) ⋙ (evaluation _ _).obj (op ⦋0⦌))) t
    · obtain ⟨h⟩ := s
      obtain ⟨v, rfl⟩ : ∃ v, h = firstVertex n v := by
        refine ⟨(h 0).toOrderHom 0, funext fun i => ?_⟩
        induction i using Fin.cases with
        | zero => exact SimplexCategory.eq_const_of_zero _
        | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
      have hv := objMap_representable (pushout.inl
        (coprod.desc (representableMap.{u} (firstVertex n (a := ⦋2⦌) 0))
          (representableMap (firstVertex n (a := ⦋2⦌) 2)))
        (coprod.desc (𝟙 (representable.{u} (zeroIndex (n + 1)))) (𝟙 _))) (firstVertex n v)
      fin_cases v
      · refine .inr ((congrArg (objMap (pushout.inl (loopTrianglePair.{u} n) _)) hv).trans ?_)
        exact congrArg (fun f => objMap (pushout.inl (loopTrianglePair.{u} n) _) (generatorValue f))
          (firstVertex_inl_loopTriangle n).1
      · exact .inl (congrArg (objMap (pushout.inl (loopTrianglePair.{u} n) _)) hv)
      · refine .inr ((congrArg (objMap (pushout.inl (loopTrianglePair.{u} n) _)) hv).trans ?_)
        exact congrArg (fun f => objMap (pushout.inl (loopTrianglePair.{u} n) _) (generatorValue f))
          (firstVertex_inl_loopTriangle n).2
    · refine .inr ?_
      have hy : y = representableGenerator (zeroIndex (n + 1)) :=
        ULift.ext _ _ (hom_zeroIndex_ext _ _)
      subst hy
      rfl
  · obtain ⟨v, rfl⟩ := exists_eq_suspensionPt _ s
    exact .inr (objMap_shapeInner_suspensionPt n v)

/-- In a walking condensation every object is, up to a path, the image of `X` or that of `Y`. -/
theorem π₀_mk_obj_eq_X_or_Y {R : NUpleSimplicialSpace.{u} (n + 1)}
    {i : condensationPresentation.{u} (n + 1) ⟶ R} (hi : IsFreeOn i) (z : R.Obj) :
    SSet.π₀.mk z = SSet.π₀.mk (objMap i (condensationPresentationX (n + 1))) ∨
      SSet.π₀.mk z = SSet.π₀.mk (objMap i (condensationPresentationY (n + 1))) := by
  obtain ⟨p, hp⟩ := exists_objMap_of_isFreeOn hi z
  obtain rfl | rfl := eq_X_or_eq_Y_condensationShape n p
  exacts [.inl hp.symm, .inr hp.symm]

end HigherFusion.Condensation
