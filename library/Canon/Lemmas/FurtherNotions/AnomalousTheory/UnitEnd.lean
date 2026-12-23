/-
Vector spaces of endomorphisms of the unit.
-/
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.FurtherNotions.AnomalousTheory

/-!
# Vector spaces of endomorphisms of the unit

The closed 3-morphisms of a model of `BrTens` are the cocontinuous linear endofunctors of the
category of vector spaces.  The vector space of the value of a field theory at a closed 3-morphism is
the value at the field of the endofunctor that the theory gives to it.

* `Supplements.isEquivalence_valueEndofunctor_id`: closed 3-morphisms are endofunctors.
* `Supplements.nonempty_closedCellsValue_comp_unitEndToModuleCat_iso`: the vector spaces of the
  values of a field theory.
-/

universe v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor BrTensPresentation

namespace Supplements

variable {k : Type u} [Field k] {S : SubBrTens k} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}

/-- The strict map of the identity is the unit of the resolution. -/
theorem strictify_ofNatTrans_id {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n) :
    symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans (𝟙 A)) =
      symmMonoidalFun.resolutionUnit A := by
  -- The point of the cell is a section of the projection.
  have hp : symmMonoidalFun.pointCell A ≫
      SemiCartesianMonoidalCategory.fst (Functor.uncurry.obj A)
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (cell n).obj (zeroIndex n)) = 𝟙 (Functor.uncurry.obj A) := by
    first
      | exact CartesianMonoidalCategory.lift_fst _ _
      | rfl
      | (refine NatTrans.ext (funext fun p => NatTrans.ext (funext fun K => ?_))
         ext x
         rfl)
      | simp [symmMonoidalFun.pointCell]
  -- The transpose of a strict map is the map followed by the unit.
  have ht : cobar.transpose (coherentNat.ofNatTrans
      (SemiCartesianMonoidalCategory.fst (Functor.uncurry.obj A)
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (cell n).obj (zeroIndex n)))) =
      SemiCartesianMonoidalCategory.fst (Functor.uncurry.obj A)
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (cell n).obj (zeroIndex n)) ≫ cobar.unit (Functor.uncurry.obj A) := by
    refine NatTrans.ext (funext fun p => NatTrans.ext (funext fun K => ?_))
    first
      | refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
      | ext x
    -- Both sides are coherent families, which are compared at each chain.
    refine Subtype.ext ?_
    ext m c j z
    set_option backward.isDefEq.respectTransparency false in
    obtain ⟨g, _, τ⟩ := z
    -- The one side moves a point along `g` and then along the chain, the other along the composite.
    let g' : p ⟶ c.left := by
      first
        | exact g
        | exact ULift.down g
    let y : ((Functor.uncurry.obj A).obj p).obj K :=
      ConcreteCategory.hom (((SemiCartesianMonoidalCategory.fst (Functor.uncurry.obj A)
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (cell n).obj (zeroIndex n))).app p).app K) x
    let s : SSet.stdSimplex.obj K.unop ⟶ (Functor.uncurry.obj A).obj p :=
      SSet.yonedaEquiv.symm y
    let w : ((Functor.uncurry.obj A).obj p).obj j := ConcreteCategory.hom (s.app j) τ
    have h := congrArg (fun f : (Functor.uncurry.obj A).obj p ⟶ (Functor.uncurry.obj A).obj c.right =>
      ConcreteCategory.hom (f.app j) w) ((Functor.uncurry.obj A).map_comp g' c.hom)
    first
      | exact h.symm
      | exact h
      | rfl
  have key : symmMonoidalFun.pointCell A ≫ cobar.transpose (coherentNat.ofNatTrans
      (SemiCartesianMonoidalCategory.fst (Functor.uncurry.obj A)
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (cell n).obj (zeroIndex n)))) = cobar.unit (Functor.uncurry.obj A) := by
    rw [ht, ← Category.assoc, hp, Category.id_comp]
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun M => ?_))
  have h := congrArg (fun f : Functor.uncurry.obj A ⟶ cobar (Functor.uncurry.obj A) =>
    f.app (m, M) ≫ kanReplacementUnit.app ((cobar (Functor.uncurry.obj A)).obj (m, M))) key
  simp only [NatTrans.comp_app, Category.assoc] at h
  first
    | exact h
    | (refine NatTrans.ext (funext fun K => ?_)
       ext x
       simp [symmMonoidalFun.strictify, symmMonoidalFun.ofNatTrans,
         symmMonoidalFun.resolutionUnit]
       exact congrArg (fun t => ConcreteCategory.hom (NatTrans.app t K) x) h)

/-- The identity gives an equivalence on closed cells: the comparison of loops with closed cells of
the resolution is an equivalence, and so is its first factor. -/
theorem isEquivalence_closedCellsValue_id_of_complete (d : ℕ)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) (M : (Fin (1 + d) → SimplexCategory)ᵒᵖ),
      ((A.obj m).obj M).KanComplex)
    (cA : ∀ M : (Fin (1 + d) → SimplexCategory)ᵒᵖ,
      IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) :
    (hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1)
      (symmMonoidalFun.ofNatTrans (𝟙 A)))).IsEquivalence := by
  have hL := IsCompleteNFoldSegal.iteratedLooping d hA (gammaBase A e (1 : ℕ))
  have h₁ : (hoCat.map (closedCells.ofLoop d A e)).IsEquivalence :=
    BraidedDualizability.FFT.isEquivalence_hoCatMap (closedCells.ofLoop d A e)
      (fun K => closedCells.isWeakEquivalence_ofLoop_app d A e kA cA K)
      (fun K => hL.right.left (Opposite.unop K))
      (fun K => kanComplex_closedCells_obj d A kA K)
      (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal hL.left)
  have h₂ : (hoCat.map (closedCells.ofLoop d A e ≫
      closedCellsMap d (symmMonoidalFun.resolutionUnit A))).IsEquivalence :=
    BraidedDualizability.FFT.isEquivalence_hoCatMap_loopComparison d e kA cA hA
  rw [hoCat.map_comp] at h₂
  change (hoCat.map (closedCellsMap d
    (symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans (𝟙 A))))).IsEquivalence
  rw [strictify_ofNatTrans_id]
  exact Functor.isEquivalence_of_comp_left (hoCat.map (closedCells.ofLoop d A e)) _

/-- The identity of a model of `BrTens` gives an equivalence on closed 3-morphisms. -/
theorem isEquivalence_closedCellsValue_id (P : BrTensPresentation S A) :
    (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1)
      (symmMonoidalFun.ofNatTrans (𝟙 A)))).IsEquivalence := by
  have e : (A.obj (0 : ℕ)).Obj :=
    objMap (A.map (SegalGamma.zeroHom (1 : ℕ))) (P.obj (IsScalarValue.unitObj S))
  exact isEquivalence_closedCellsValue_id_of_complete 3 e
    (fun m L => (P.complete_values m).2.1 (Opposite.unop L))
    (IsSymmetricMonoidal.isWeakEquivalence_toUnit_obj_zero P.symmetricMonoidal) (complete P)

/-- The closed 3-morphisms of a model of `BrTens` are the endofunctors of the category of vector
spaces. -/
theorem isEquivalence_valueEndofunctor_id (hP : IsStrictAtUnitTwo P e) :
    (valueEndofunctor hP (symmMonoidalFun.ofNatTrans (𝟙 A))).IsEquivalence := by
  have := isEquivalence_unitLoops hP
  have : (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1)
      (symmMonoidalFun.ofNatTrans (𝟙 A)))).IsEquivalence :=
    isEquivalence_closedCellsValue_id P
  unfold valueEndofunctor readValue
  infer_instance

/-- The vector space of an endomorphism of the unit: the endomorphism is read as a closed 3-morphism
of the model, and this as the value at the field of its endofunctor. -/
noncomputable def unitEndToModuleCat (hP : IsStrictAtUnitTwo P e) :
    hoCat (closedCells 3 (n := 1) (symmMonoidalFun.resolution A)) ⥤ ModuleCat k :=
  haveI : (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1)
      (symmMonoidalFun.ofNatTrans (𝟙 A)))).IsEquivalence :=
    isEquivalence_closedCellsValue_id P
  (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1)
    (symmMonoidalFun.ofNatTrans (𝟙 A)))).inv ⋙
      valueEndofunctor hP (symmMonoidalFun.ofNatTrans (𝟙 A)) ⋙ evalAtField

/-- The vector space of an endomorphism of the unit is the value at the field of the endofunctor
whose cell it is. -/
theorem nonempty_unitEndToModuleCat_iso (hP : IsStrictAtUnitTwo P e) :
    haveI := isEquivalence_unitLoops hP
    Nonempty (Iso (C := hoCat (closedCells 3 (n := 1) (symmMonoidalFun.resolution A)) ⥤ ModuleCat k)
      (unitEndToModuleCat hP) ((unitLoops hP).inv ⋙ evalAtField)) := by
  have := isEquivalence_unitLoops hP
  let I := symmMonoidalFun.ofNatTrans (𝟙 A)
  let L := hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) I)
  let N := (unitLoops hP).inv ⋙ evalAtField
  have : L.IsEquivalence :=
    isEquivalence_closedCellsValue_id P
  have h : unitEndToModuleCat hP = L.inv ⋙ valueEndofunctor hP I ⋙ evalAtField := rfl
  rw [show valueEndofunctor hP I = L ⋙ (unitLoops hP).inv from rfl, Functor.assoc] at h
  exact ⟨eqToIso h ≪≫ (Functor.associator L.inv L N).symm ≪≫
    Functor.isoWhiskerRight L.asEquivalence.counitIso N ≪≫ Functor.leftUnitor N⟩

/-- The vector spaces of the values of a field theory `Z` are the values at the field of its
endofunctors. -/
theorem nonempty_closedCellsValue_comp_unitEndToModuleCat_iso (hP : IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) :
    Nonempty (Functor.comp (D := hoCat (closedCells 3 (n := 1) (symmMonoidalFun.resolution A)))
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)) (unitEndToModuleCat hP) ≅
      valueEndofunctor hP Z ⋙ evalAtField) := by
  obtain ⟨i⟩ := nonempty_unitEndToModuleCat_iso hP
  have := isEquivalence_unitLoops hP
  exact ⟨Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm⟩

end Supplements
