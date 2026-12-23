import Canon.Lemmas.DerivedGeometry.Postnikov.SplitFunctorial
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftForms

/-!
# `K ⊕ ΣV` among the cycles of `K ⊕ V[1]` with forms, naturally in `V`

The map of `K ⊕ ΣV` to the cycles of degree zero of `(K ⊕ V[1]) ⊗ Ω(Δ^•)` commutes with the maps
of linear maps of coefficients.

## Main definitions

* `LanglandsSpectral.shiftFormsMap`.

## Main results

* `LanglandsSpectral.shiftSimplicialMap_natural`.
-/

universe u

open CategoryTheory Simplicial Opposite TrivSqZeroExt DerivedGeometry

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra shiftPartModule

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- Linear maps commute with the generators of suspended modules. -/
theorem suspendedGenerator_natural {V W : ModuleCat.{u} K} (v : V ⟶ W) :
    suspendedGenerator V ≫ ((suspendedModules K).map v).app _ = v ≫ suspendedGenerator W := by
  let S := HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℕ) 1
  have h₁ : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 V).inv ≫ (S.map v).f 1 =
      v ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 W).inv := by
    simp [S, HomologicalComplex.single_map_f_self]
  have h₂ := congrArg (fun f => HomologicalComplex.Hom.f f 1)
    (suspendedAdjunction.unit.naturality (S.map v))
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let e := (suspendedModules K).map v
  refine (congr($(normalizedMooreComplex_map_arrow e) _)).symm.trans ?_
  exact congrArg (AlgebraicTopology.NormalizedMooreComplex.objX ((suspendedModules K).obj W)
    1).arrow.hom (congr($(h₂) _).symm.trans
      (congrArg ((suspendedAdjunction.unit.app (S.obj W)).f 1).hom congr($(h₁) x)))

variable {V W : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V] [IsScalarTower k K V] [AddCommGroup W] [Module k W] [Module K W]
  [Module Kᵐᵒᵖ W] [IsCentralScalar K W] [IsScalarTower k K W] (v : V →ₗ[K] W)

/-- The map of split extensions of a linear map. -/
abbrev coefficientShift : squareZeroShift k K V 1 ⟶ squareZeroShift k K W 1 :=
  shiftNat (AlgHom.id k K) v.toAddMonoidHom v.map_smul 1

/-- A linear map keeps the scalars. -/
theorem coefficientShift_shiftScalars (d : SimplexCategoryᵒᵖ) (r : K) :
    ((cycleAlgebraMap (coefficientShift v)).app d).hom (shiftScalars K V d r) =
      shiftScalars K W d r := by
  refine Subtype.ext ((CommDGAlgCat.tensorMapLinear_tm (coefficientShift v) (𝟙 _) _ _).trans ?_)
  exact congrArg (fun c : (squareZeroShift k K W 1).obj.carrier => CommDGAlgCat.tm c _)
    (TrivSqZeroExt.ext (x := extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul
        (inl r : TrivSqZeroExt K V))
      (y := (inl r : TrivSqZeroExt K W))
      ((fst_extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul _).trans
          ((fst_inl V r).trans (fst_inl W r).symm))
      ((snd_extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul _).trans
          ((congrArg v (snd_inl V r)).trans
        ((map_zero v).trans (snd_inl W r).symm))))

/-- A linear map keeps the base part. -/
theorem squareZeroShiftBase_coefficientShift :
    squareZeroShiftBase k K V 1 ≫ coefficientShift v =
      coefficientShift v ≫ squareZeroShiftBase k K W 1 :=
  DerivedGeometry.hom_ext_apply fun x => TrivSqZeroExt.ext
    (x := extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul (inl (fst x)))
    (y := (inl (fst (extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul x)) :
      TrivSqZeroExt K W))
    ((fst_extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul _).trans ((fst_inl V _).trans
      ((fst_extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul _).symm.trans
          (fst_inl W _).symm)))
    ((snd_extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul _).trans
        ((congrArg v (snd_inl V _)).trans
      ((map_zero v).trans (snd_inl W _).symm)))

/-- A linear map keeps the cycles without base part. -/
theorem coefficientShift_mem_shiftPart {d : SimplexCategoryᵒᵖ}
    {x : (cycleAlgebra (squareZeroShift k K V 1)).obj d} (hx : x ∈ shiftPart K V d) :
    ((cycleAlgebraMap (coefficientShift v)).app d).hom x ∈ shiftPart K W d := by
  have h := congr(((cycleAlgebraMap $(squareZeroShiftBase_coefficientShift v)).app d).hom x)
  rw [cycleAlgebraMap_comp, cycleAlgebraMap_comp] at h
  exact h.symm.trans ((congrArg ((cycleAlgebraMap (coefficientShift v)).app d).hom
    (RingHom.mem_ker.1 hx)).trans (map_zero _))

/-- The map of the cycles without base part. -/
def shiftFormsMapAt (d : SimplexCategoryᵒᵖ) : shiftPart K V d →ₗ[K] shiftPart K W d where
  toFun x := ⟨((cycleAlgebraMap (coefficientShift v)).app d).hom x.1,
    coefficientShift_mem_shiftPart v x.2⟩
  map_add' x y := Subtype.ext (map_add ((cycleAlgebraMap _).app d).hom x.1 y.1)
  map_smul' r x := Subtype.ext ((map_mul ((cycleAlgebraMap _).app d).hom _ x.1).trans
    (congrArg (· * _) (coefficientShift_shiftScalars v d r)))

/-- The map of cycles without base part, as simplicial modules. -/
def shiftFormsMap : shiftForms K V ⟶ shiftForms K W where
  app d := ModuleCat.ofHom (shiftFormsMapAt v d)
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (NatTrans.naturality_apply (cycleAlgebraMap (coefficientShift v)) θ x.1))

/-- The maps of suspended modules to the cycles commute with linear maps. -/
theorem shiftModuleMap_natural :
    (suspendedModules K).map (ModuleCat.ofHom v) ≫ shiftModuleMap K W =
      shiftModuleMap K V ≫ shiftFormsMap v := by
  refine suspended_hom_ext ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, ← Category.assoc]
  erw [suspendedGenerator_natural, shiftModuleMap_generator, Category.assoc,
    shiftModuleMap_generator]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (Subtype.ext ?_))
  show formTerm (squareZeroShift k K W 1) 1 (shiftModuleElt K W (v x))
      (PolynomialForm.relativeClass k 1) =
    CommDGAlgCat.tensorMapLinear (coefficientShift v) (𝟙 ((polynomialForms k).obj (op ⦋1⦌)))
      (CommDGAlgCat.tm (shiftModuleElt K V x) (PolynomialForm.relativeClass k 1))
  refine Eq.trans ?_ (CommDGAlgCat.tensorMapLinear_tm (coefficientShift v) (𝟙 _) _ _).symm
  refine congrArg (fun a => formTerm (squareZeroShift k K W 1) 1 a
    (PolynomialForm.relativeClass k 1)) ?_
  exact TrivSqZeroExt.ext (x := (inr (v x) : TrivSqZeroExt K W))
    (y := extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul (inr x : TrivSqZeroExt K V))
    ((fst_inr K _).trans ((fst_extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul _).trans
      ((congrArg (AlgHom.id k K) (fst_inr K x)).trans (map_zero _))).symm)
    ((snd_inr K _).trans ((snd_extensionMap (AlgHom.id k K) v.toAddMonoidHom v.map_smul _).trans
      (congrArg v.toAddMonoidHom (snd_inr K x))).symm)

/-- **`K ⊕ ΣV` maps to the cycles naturally in `V`.** -/
theorem shiftSimplicialMap_natural :
    Functor.whiskerRight ((suspendedModules K).map (ModuleCat.ofHom v)) (squareZeroOfModule K) ≫
        shiftSimplicialMap K W =
      shiftSimplicialMap K V ≫ cycleAlgebraMap (coefficientShift v) := by
  refine NatTrans.ext (funext fun d => CommAlgCat.hom_ext (AlgHom.ext fun z => ?_))
  let f := ((suspendedModules K).map (ModuleCat.ofHom v)).app d
  show shiftScalars K W d (TrivSqZeroExt.map f.hom z).fst +
      (((shiftModuleMap K W).app d).hom (TrivSqZeroExt.map f.hom z).snd).1 =
    ((cycleAlgebraMap (coefficientShift v)).app d).hom (shiftScalars K V d z.fst +
      (((shiftModuleMap K V).app d).hom z.snd).1)
  refine Eq.trans ?_ ((map_add ((cycleAlgebraMap (coefficientShift v)).app d).hom _ _).trans
    (congrArg (· + _) (coefficientShift_shiftScalars v d _))).symm
  exact congrArg₂ (· + ·) (congrArg (shiftScalars K W d) (fst_map f.hom z))
    ((congrArg (fun m => (((shiftModuleMap K W).app d).hom m).1) (snd_map f.hom z)).trans
      (congrArg Subtype.val congr((($(shiftModuleMap_natural v)).app d).hom (snd z))))

end LanglandsSpectral
