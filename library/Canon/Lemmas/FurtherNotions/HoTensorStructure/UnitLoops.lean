/-
The endomorphisms of the unit of the Morita 4-category as vector spaces, symmetric monoidally.
-/
import Canon.Bordism.Higher.BoundaryTheory
import Canon.Lemmas.Checks.StateSpaceProduct.StateSpaces
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.StrictificationPrecomp
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Comp
import Canon.Lemmas.FurtherNotions.HoTensorStructure.UnitTransformations
import Canon.Lemmas.FurtherNotions.HoTensorStructure.VectorSpaces

/-!
# Endomorphisms of the unit as vector spaces

The closed 3-morphisms of a model of the Morita 4-category of braided tensor categories are read as
endofunctors of the category of vector spaces, and these as vector spaces, by their value at the
field.  This reading is a symmetric monoidal functor.

## Main results

* `FurtherNotions.segalDiagram_closedCellsGamma_resolution`: the closed cells of a symmetric monoidal
  higher category satisfy the Segal condition.
* `FurtherNotions.exists_map_evalAtField_eq`: the reading is full on the morphisms out of the unit.
* `FurtherNotions.nonempty_hoTensorStructure_unitLoops`: the symmetric monoidal structure.
* `FurtherNotions.exists_hoTensorStructure_forall_precomp`: the symmetric monoidal structures on the
  values of all field theories.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor BrTensPresentation
open Checks.StateSpaceProduct

noncomputable section

namespace FurtherNotions

/-- A map of functors out of `Γ` that gives equivalences of homotopy categories keeps the Segal
condition. -/
theorem segalDiagram_of_isEquivalence {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z : A ⟶ A') (hZ : ∀ m, (hoCat.map (Z.app m)).IsEquivalence) (h : SegalDiagram (hoDiagram A)) :
    SegalDiagram (hoDiagram A') := by
  intro m
  have hA : (gammaSegal (hoDiagram A) m).IsEquivalence := h m
  have := hZ m
  have := hZ (1 : ℕ)
  have hpi : (Functor.pi fun _ : Fin m => hoCat.map (Z.app (1 : ℕ))).IsEquivalence :=
    (Equivalence.pi fun _ : Fin m =>
      (hoCat.map (Z.app (1 : ℕ))).asEquivalence).isEquivalence_functor
  have e : gammaSegal (hoDiagram A) m ⋙ (Functor.pi fun _ : Fin m => hoCat.map (Z.app (1 : ℕ))) ≅
      hoCat.map (Z.app m) ⋙ gammaSegal (hoDiagram A') m :=
    NatIso.pi' fun β => eqToIso (Bridge.hoCat_map_comp_app Z (SegalGamma.segalMorphism m β))
  have hc := @Functor.isEquivalence_of_iso _ _ _ _ _ _ e
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hA hpi)
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ (hoCat.map (Z.app m)) _ _ hc

/-- The closed cells of a symmetric monoidal higher category, read in its resolution, satisfy the
Segal condition. -/
theorem segalDiagram_closedCellsGamma_resolution (d : ℕ)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + d)} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) :
    SegalDiagram (hoDiagram (closedCellsGamma d (n := 1) (symmMonoidalFun.resolution A))) :=
  segalDiagram_of_isEquivalence (loopToResolution A e) (isEquivalence_loopToResolution e hA)
    fun m => (hA.loopGamma e).isEquivalence_hoSegalFunctor m

/-- A multiplicative functor sends the unit to the unit of the operation if it reaches it. -/
theorem nonempty_iso_of_isMultiplicative {E : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} {C : Type*}
    [Category* C] {V : hoCat (E.obj (1 : ℕ)) ⥤ C} [V.EssSurj] {m : C × C ⥤ C}
    (h : IsMultiplicative E V m) (hE : SegalDiagram (hoDiagram E)) {I : C}
    (hr : Nonempty ((𝟭 C).prod' ((Functor.const C).obj I) ⋙ m ≅ 𝟭 C)) (p : hoCat (E.obj (0 : ℕ))) :
    Nonempty (V.obj ((hoCat.map (E.map (SegalGamma.unitHom (1 : ℕ)))).obj p) ≅ I) := by
  obtain ⟨τ⟩ := h
  obtain ⟨r⟩ := hr
  let x := V.objPreimage I
  let f : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![2]
  let g : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun ![0]
  have e₀ := V.mapIso (hoGammaCompIso E f (SegalGamma.segalMorphism 2 0)
    (c := g ≫ SegalGamma.unitHom (1 : ℕ)) (SegalGamma.hom_ext (by decide)) x)
  have e₁ := V.mapIso (hoGammaCompIso E f (SegalGamma.segalMorphism 2 1)
    (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) x)
  have e₂ := V.mapIso (hoGammaCompIso E f SegalGamma.fold
    (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) x)
  have e₃ := V.mapIso (hoGammaCompIso E g (SegalGamma.unitHom (1 : ℕ)) rfl x)
  have e₄ := V.mapIso ((hoCat.map (E.map (SegalGamma.unitHom (1 : ℕ)))).mapIso
    (hE.zeroIso p ((hoCat.map (E.map g)).obj x)))
  have i := V.mapIso (hoGammaIdIso E x) ≪≫ V.objObjPreimageIso I
  exact ⟨(r.app _).symm ≪≫ m.mapIso (Iso.prod (e₄ ≪≫ e₃.symm ≪≫ e₀) (i.symm ≪≫ e₁)) ≪≫
    (τ.app ((hoCat.map (E.map f)).obj x)).symm ≪≫ e₂.symm ≪≫ i⟩

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- Every linear map out of the value of the identity at the field is the value there of a
transformation. -/
theorem exists_map_evalAtField_eq (g : UnitEndofunctor S)
    (f : evalAtField.obj (idEndofunctor S) ⟶ evalAtField.obj g) :
    ∃ η : idEndofunctor S ⟶ g, evalAtField.map η = f := by
  obtain ⟨η, hη⟩ := exists_app_eq g.1 f
  exact ⟨InducedCategory.homMk η, hη⟩

section Reading

variable {E : SegalGamma ⥤ NUpleSimplicialSpace.{v} 1} (hE : SegalDiagram (hoDiagram E))
  {V : hoCat (E.obj (1 : ℕ)) ⥤ UnitEndofunctor S} [V.IsEquivalence]
  (h : IsMultiplicative E V (endofunctorComp S))
include hE h

/-- A multiplicative reading by endofunctors of the vector spaces gives one by vector spaces that is
full on the morphisms out of the unit. -/
theorem surjective_map_comp_evalAtField (p : hoCat (E.obj (0 : ℕ))) (X : hoCat (E.obj (1 : ℕ))) :
    Function.Surjective fun f : (hoCat.map (E.map (SegalGamma.unitHom (1 : ℕ)))).obj p ⟶ X =>
      (V ⋙ evalAtField).map f := by
  intro f
  obtain ⟨i⟩ := nonempty_iso_of_isMultiplicative h hE nonempty_endofunctorComp_rightUnitor p
  obtain ⟨η, hη⟩ := exists_map_evalAtField_eq (V.obj X) (evalAtField.map i.inv ≫ f)
  refine ⟨V.preimage (i.hom ≫ η), ?_⟩
  dsimp only [Functor.comp_map]
  rw [V.map_preimage, Functor.map_comp, hη, ← Functor.map_comp_assoc, i.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The reading by vector spaces is a symmetric monoidal functor. -/
theorem nonempty_hoTensorStructure_comp_evalAtField :
    Nonempty (HoTensorStructure E (V ⋙ evalAtField)) := by
  have hf : SegalGamma.fold = SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  have h' := h.comp_functor (nonempty_endofunctorComp_evalAtField_iso S)
  rw [IsMultiplicative, hf] at h'
  obtain ⟨τ⟩ := h'
  obtain ⟨T, -⟩ := exists_hoTensorStructure_of_full hE (surjective_map_comp_evalAtField hE h)
    (fun p => (nonempty_iso_of_isMultiplicative h hE nonempty_endofunctorComp_rightUnitor p).map
      fun i => (evalAtField.mapIso i : _ ≅ evalAtField.obj (idEndofunctor S))) τ.symm
  exact ⟨T⟩

/-- It is symmetric monoidal in one way, up to a scalar. -/
theorem exists_smul_eq_comp_evalAtField {W : hoCat (E.obj (1 : ℕ)) ⥤ ModuleCat.{u} k}
    (hW : W = V ⋙ evalAtField) (T T' : HoTensorStructure E W) :
    ∃ c : k, c ≠ 0 ∧ ∀ X, c • T'.tensorIso.hom.app X = T.tensorIso.hom.app X := by
  subst hW
  obtain ⟨c, hc, h, -⟩ := exists_smul_eq hE (surjective_map_comp_evalAtField hE h) T T'
  exact ⟨c, hc, h⟩

end Reading

/-- A functor on closed cells is an equivalence in both forms. -/
theorem isEquivalence_onClosedCells {C : Type*} [Category* C] {d : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (V : hoCat (closedCells d (n := 1) A) ⥤ C)
    [h : V.IsEquivalence] : (onClosedCells V).IsEquivalence :=
  h

/-- A composite in both forms. -/
theorem onClosedCells_comp {C D : Type*} [Category* C] [Category* D] {d : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (V : hoCat (closedCells d (n := 1) A) ⥤ C)
    (W : C ⥤ D) : onClosedCells (V ⋙ W) = onClosedCells V ⋙ W :=
  rfl

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {e : (A.obj (0 : ℕ)).Obj}

/-- The reading of the closed 3-morphisms of the resolution by vector spaces is a symmetric monoidal
functor. -/
theorem nonempty_hoTensorStructure_unitLoops (hP : IsStrictAtUnitTwo P e) :
    Nonempty (HoTensorStructure (closedCellsGamma 3 (n := 1) (symmMonoidalFun.resolution A))
      (onClosedCells ((unitLoops hP).inv ⋙ evalAtField))) := by
  have := isEquivalence_onClosedCells (unitLoops hP).inv
  rw [onClosedCells_comp]
  exact nonempty_hoTensorStructure_comp_evalAtField
    (segalDiagram_closedCellsGamma_resolution 3 P.symmetricMonoidal e)
    (isMultiplicative_unitLoops_inv_three hP)

/-- A symmetric monoidal reading of the closed cells of the resolution gives one of the values of a
field theory. -/
def HoTensorStructure.closedCellsValue {C D : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] [Category* D] {d : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)}
    {V : hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A)) ⥤ D} {W : D ⥤ C}
    (T : HoTensorStructure (closedCellsGamma d (n := 1) (symmMonoidalFun.resolution A))
      (onClosedCells (V ⋙ W)))
    {F : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (Z : (symmMonoidalFun F A).Obj) :
    HoTensorStructure (closedCellsGamma d (n := 1) F)
      (onClosedCells ((hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1) Z) ⋙ V) ⋙ W)) :=
  T.comp (closedCellsGammaMap d (symmMonoidalFun.strictify Z))

/-- The structures agree when a field theory is restricted along a map of its source. -/
theorem HoTensorStructure.closedCellsValue_precomp_heq {C D : Type*} [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] [Category* D] {d : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)}
    {V : hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A)) ⥤ D} {W : D ⥤ C}
    (T : HoTensorStructure (closedCellsGamma d (n := 1) (symmMonoidalFun.resolution A))
      (onClosedCells (V ⋙ W)))
    {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (a : F ⟶ F')
    (Z : (symmMonoidalFun F' A).Obj) (X : hoCat ((closedCellsGamma d (n := 1) F).obj (2 : ℕ))) :
    HEq ((T.closedCellsValue (NUpleSimplicialSpace.objMap
        (symmMonoidalFun.precomp a A) Z)).tensorIso.hom.app X)
      ((T.closedCellsValue Z).tensorIso.hom.app
        ((hoCat.map ((closedCellsGammaMap d (n := 1) a).app (2 : ℕ))).obj X)) := by
  have h : (hoCat.map ((closedCellsGammaMap d (n := 1) (symmMonoidalFun.strictify
        (NUpleSimplicialSpace.objMap (symmMonoidalFun.precomp a A) Z))).app (2 : ℕ))).obj X =
      (hoCat.map ((closedCellsGammaMap d (n := 1) (symmMonoidalFun.strictify Z)).app (2 : ℕ))).obj
        ((hoCat.map ((closedCellsGammaMap d (n := 1) a).app (2 : ℕ))).obj X) := by
    rw [symmMonoidalFun.strictify_precomp, closedCellsGammaMap_comp, NatTrans.comp_app,
      hoCat.map_comp]
    rfl
  exact (HoTensorStructure.compTensorIso_heq _ T.tensorIso X).trans
    ((congr_arg_heq (fun t => T.tensorIso.hom.app t) h).trans
      (HoTensorStructure.compTensorIso_heq _ T.tensorIso _).symm)

/-- The vector spaces of all field theories with values in `A` are symmetric monoidal functors, in a
way that agrees when a theory is restricted along a map of its source. -/
theorem exists_hoTensorStructure_forall_precomp (hP : IsStrictAtUnitTwo P e) :
    ∃ T : ∀ {F : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (Z : (symmMonoidalFun F A).Obj),
      HoTensorStructure (closedCellsGamma 3 (n := 1) F) (valueEndofunctor hP Z ⋙ evalAtField),
      ∀ {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (a : F ⟶ F')
        (Z : (symmMonoidalFun F' A).Obj) (X : hoCat ((closedCellsGamma 3 (n := 1) F).obj (2 : ℕ))),
        HEq ((T (NUpleSimplicialSpace.objMap
            (symmMonoidalFun.precomp a A) Z)).tensorIso.hom.app X)
          ((T Z).tensorIso.hom.app
            ((hoCat.map ((closedCellsGammaMap 3 (n := 1) a).app (2 : ℕ))).obj X)) := by
  obtain ⟨T⟩ := nonempty_hoTensorStructure_unitLoops hP
  exact ⟨fun Z => T.closedCellsValue Z, fun a Z X => T.closedCellsValue_precomp_heq a Z X⟩

end FurtherNotions
