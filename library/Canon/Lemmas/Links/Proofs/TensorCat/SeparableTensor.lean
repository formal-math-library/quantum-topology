import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.CategoryTheory.Monoidal.Module.SeparableTensor
import Canon.Lemmas.Bimod.FreeRetract
import Canon.Lemmas.SharedLemmasB.FiniteModuleCategories
import Canon.Lemmas.DrinfeldCenter.RegularSeparable
import Canon.Lemmas.FieldTheory.RatFuncImperfect
import Canon.Lemmas.Links.Proofs.Category.Semisimple
import Canon.Lemmas.Links.Proofs.TensorCat.DeligneProduct
import Canon.Lemmas.Links.Proofs.TensorCat.RightModule
import Canon.Lemmas.FurtherNotions.TensorCat.SeparableBimodule
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.CircleFactor
import Canon.Lemmas.TensorCat.Dual.CanonicalSection
import Canon.Lemmas.TensorCat.Dual.CenterCoendSection
import Canon.Lemmas.TensorCat.Dual.DenseLeftLinear
import Canon.Lemmas.TensorCat.Dual.EnvelopingCanonical
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.Lemmas.TensorCat.TCSep.CenterAverage
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Other.Proofs.HigherCategory.TensorMorita.Separable
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Tactic.CategoryTheory.Coherence

/-!
# Separable tensor categories: the two definitions agree over perfect fields

A finite semisimple tensor category `C` is a module category over a Deligne product `P` of `C` and
its monoidal opposite, by tensoring on the two sides. `Canon.IsSeparableTensorCategory` asks that
this module category is the category of modules over some separable algebra in `P`.
`CategoryTheory.IsSeparableTensorCategory` asks that the ground field is perfect and that the
canonical algebra of the module category, the internal endomorphisms of the unit object, is
separable. Over a perfect field both say that the Drinfeld centre of `C` is semisimple, which is
`TensorCat.IsSeparable`. Over an imperfect field the second notion never holds, and the first one
holds for the finite-dimensional vector spaces.

## Main results

* `Published.Links.SeparableTensor.isSeparableTensorCategory_iff`: the comparison.
* `Published.Links.SeparableTensor.isSeparableLeftModuleCategory_iff`: the module categories over
  separable algebras, with the two categories of modules over an algebra.
* `Published.Links.SeparableTensor.isSeparableTensorCategory_vect_and_not`: the vector spaces over
  an imperfect field.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace Published.Links.SeparableTensor

section Comparison

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}
  (T : FinTensorCat.Product C C.mop E)
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction E.carrier M]

attribute [local instance] FurtherProofs.TVRT.leftAct

open Functor.OplaxMonoidal in
/-- The isomorphisms `F ((c ⊗ m) ⊗ d) ≅ (c ⊠ d) ⊙ₗ F m` are natural in the three variables and
compatible with the tensor products and the units, so that `F` carries the two-sided action of `C`
on itself to the action of the Deligne product on `M`. -/
def IsTwoSidedComparison (F : C.carrier ⥤ M)
    (iso : ∀ c d m : C.carrier,
      F.obj ((c ⊗ m) ⊗ d) ≅ T.functor.obj (c, mop d) ⊙ₗ F.obj m) : Prop :=
  (∀ {c c' : C.carrier} (f : c ⟶ c') (d m : C.carrier),
    F.map ((f ▷ m) ▷ d) ≫ (iso c' d m).hom =
      (iso c d m).hom ≫ T.functor.map (Prod.mkHom f (𝟙 (mop d))) ⊵ₗ F.obj m) ∧
  (∀ (c : C.carrier) {d d' : C.carrier} (g : d ⟶ d') (m : C.carrier),
    F.map ((c ⊗ m) ◁ g) ≫ (iso c d' m).hom =
      (iso c d m).hom ≫ T.functor.map (Prod.mkHom (𝟙 c) g.mop) ⊵ₗ F.obj m) ∧
  (∀ (c d : C.carrier) {m m' : C.carrier} (h : m ⟶ m'),
    F.map ((c ◁ h) ▷ d) ≫ (iso c d m').hom =
      (iso c d m).hom ≫ T.functor.obj (c, mop d) ⊴ₗ F.map h) ∧
  (∀ c c' d d' m : C.carrier,
    (iso (c ⊗ c') (d' ⊗ d) m).hom ≫ δ T.functor (c, mop d) (c', mop d') ⊵ₗ F.obj m ≫
        (αₗ (T.functor.obj (c, mop d)) (T.functor.obj (c', mop d')) (F.obj m)).hom =
      F.map ((α_ ((c ⊗ c') ⊗ m) d' d).inv ≫
          ((α_ c c' m).hom ▷ d' ≫ (α_ c (c' ⊗ m) d').hom) ▷ d) ≫
        (iso c d ((c' ⊗ m) ⊗ d')).hom ≫ T.functor.obj (c, mop d) ⊴ₗ (iso c' d' m).hom) ∧
  ∀ m : C.carrier,
    (iso (𝟙_ C.carrier) (𝟙_ C.carrier) m).hom ≫ η T.functor ⊵ₗ F.obj m ≫ (λₗ (F.obj m)).hom =
      F.map ((ρ_ (𝟙_ C.carrier ⊗ m)).hom ≫ (λ_ m).hom)

/-- Coherent isomorphisms `F ((c ⊗ m) ⊗ d) ≅ (c ⊠ d) ⊙ₗ F m` make `F` a module functor over the
objects `c ⊠ d` of the Deligne product. -/
noncomputable def comparisonLinearOver {F : C.carrier ⥤ M}
    {iso : ∀ c d m : C.carrier,
      F.obj ((c ⊗ m) ⊗ d) ≅ T.functor.obj (c, mop d) ⊙ₗ F.obj m}
    (h : IsTwoSidedComparison T F iso) :
    LeftLinearOver T.functor (FurtherProofs.TVRT.toEvaluation T ⋙ F) where
  iso x m := iso x.1 x.2.unmop m
  naturality_left {x x'} f m := by
    have e : f = Prod.mkHom f.1 (𝟙 x.2) ≫ Prod.mkHom (𝟙 x'.1) f.2 :=
      Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
    have e' : T.functor.map f ⊵ₗ F.obj m =
        T.functor.map (Prod.mkHom f.1 (𝟙 x.2)) ⊵ₗ F.obj m ≫
          T.functor.map (Prod.mkHom (𝟙 x'.1) f.2) ⊵ₗ F.obj m := by
      rw [← MonoidalLeftAction.comp_actionHomLeft, ← Functor.map_comp, ← e]
    change F.map ((f.1 ▷ m) ⊗ₘ f.2.unmop) ≫ (iso x'.1 x'.2.unmop m).hom =
      (iso x.1 x.2.unmop m).hom ≫ T.functor.map f ⊵ₗ F.obj m
    rw [MonoidalCategory.tensorHom_def, F.map_comp, Category.assoc, h.2.1 x'.1 f.2.unmop m,
      reassoc_of% (h.1 f.1 x.2.unmop m), e']
    rfl
  naturality_right x {m m'} g := h.2.2.1 x.1 x.2.unmop g
  associativity x x' m := h.2.2.2.1 x.1 x'.1 x.2.unmop x'.2.unmop m
  unitality m := h.2.2.2.2 m

/-- The action of a Deligne product on `C` restricts to the two-sided action of `C`, coherently. -/
theorem isTwoSidedComparison_evaluation :
    IsTwoSidedComparison T (M := T.evaluation.carrier) (FurtherProofs.TVRT.toEvaluation T)
      fun c d m => (T.evaluationIso (c, mop d) m).symm := by
  let g := FurtherProofs.TVRT.evaluationLinearOver T
  refine ⟨fun {c c'} f d m => ?_, fun c {d d'} f m => ?_,
    fun c d {m m'} f => g.naturality_right (c, mop d) f,
    fun c c' d d' m => g.associativity (c, mop d) (c', mop d') m, g.unitality⟩
  · refine Eq.trans ?_ (g.naturality_left (Prod.mkHom f (𝟙 (mop d))) m)
    exact congrArg (· ≫ (T.evaluationIso (c', mop d) m).inv) (tensorHom_id (f ▷ m) d).symm
  · refine Eq.trans ?_ (g.naturality_left (Prod.mkHom (𝟙 c) f.mop) m)
    refine congrArg (· ≫ (T.evaluationIso (c, mop d') m).inv) ?_
    change (c ⊗ m) ◁ f = (𝟙 c ▷ m) ⊗ₘ f
    rw [id_whiskerRight, id_tensorHom]

/-- Let `M` be a module category over a Deligne product `E` of `C` and its monoidal opposite, and
let an equivalence `C ≌ M` carry the two-sided action of `C` to the action of `E`. If `M` is a
retract of `E` as a module category, then `C` is separable. -/
theorem isSeparable_of_comparison [PerfectField k] (hC : IsSemisimple C.carrier)
    (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction E.carrier M))
    (e : C.carrier ≌ M)
    (g : LeftLinearOver T.functor (FurtherProofs.TVRT.toEvaluation T ⋙ e.functor))
    (R : LeftModuleRetract E.carrier M) : IsSeparable k C.carrier := by
  obtain ⟨ι, hι⟩ : ∃ ι : ∀ c : C.carrier, e.functor.obj ((c ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier) ≅
      T.functor.obj (c, 𝟙_ C.mop.carrier) ⊙ₗ e.functor.obj (𝟙_ C.carrier),
      ∀ {c c' : C.carrier} (f : c ⟶ c'),
        e.functor.map ((f ▷ 𝟙_ C.carrier) ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ι c').hom =
          (ι c).hom ≫ T.functor.map (Prod.mkHom f (𝟙 (𝟙_ C.mop.carrier))) ⊵ₗ
            e.functor.obj (𝟙_ C.carrier) :=
    ⟨fun c => g.iso (c, 𝟙_ C.mop.carrier) (𝟙_ C.carrier),
      fun f => g.naturality_left (Prod.mkHom f (𝟙 (𝟙_ C.mop.carrier))) (𝟙_ C.carrier)⟩
  have he : IsRightExactLinear k e.functor := by
    refine IsRightExactLinear.of_iso
      (F := (Functor.curry.obj T.functor).flip.obj (𝟙_ C.mop.carrier) ⋙
        (MonoidalLeftAction.curriedAction E.carrier M).flip.obj (e.functor.obj (𝟙_ C.carrier)))
      (NatIso.ofComponents (fun c => (ι c).symm ≪≫
        e.functor.mapIso (ρ_ (c ⊗ 𝟙_ C.carrier) ≪≫ ρ_ c)) fun {c c'} f => ?_)
      ((T.isDeligneTensorProduct.isRightExactBilinear.2 _).comp (hM.2 _))
    change T.functor.map (Prod.mkHom f (𝟙 (𝟙_ C.mop.carrier))) ⊵ₗ e.functor.obj (𝟙_ C.carrier) ≫
        (ι c').inv ≫ e.functor.map ((ρ_ (c' ⊗ 𝟙_ C.carrier)).hom ≫ (ρ_ c').hom) =
      ((ι c).inv ≫ e.functor.map ((ρ_ (c ⊗ 𝟙_ C.carrier)).hom ≫ (ρ_ c).hom)) ≫ e.functor.map f
    rw [← cancel_epi (ι c).hom, ← reassoc_of% (hι f), Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id_assoc, ← e.functor.map_comp, ← e.functor.map_comp]
    simp
  let Φ : T.evaluation.carrier ⥤ M := e.functor
  have hV : IsRexDense k (FurtherProofs.TVRT.toEvaluation T) :=
    isRexDense_id k (P := T.evaluation.carrier)
  obtain ⟨i, -⟩ := IsRexDense.exists_leftLinear (Φ := Φ) T.isRexDense hV hab
    T.isRightExactBilinear_evaluationActionFunctor hM he
    (FurtherProofs.TVRT.evaluationLinearOver T) g
  let e' : T.evaluation.carrier ≌ M := e
  let _ : e'.functor.LeftLinear E.carrier := i
  exact FurtherNotions.SeparableBimodule.isSeparable_of_leftModuleRetract hC T
    (FurtherNotions.SeparableBimodule.leftModuleRetractOfEquivalence R e')

end Comparison

section RightModule

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The two notions of a separable algebra agree. -/
theorem isSeparableAlgebraObject_iff (A : D) [MonObj A] :
    Canon.IsSeparableAlgebraObject A ↔ IsSeparableAlgebra A :=
  exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm

variable (A : D) [MonObj A]

/-- The functor from the right modules of `Canon.RightModule` to those of `TensorCat.RightMod`
commutes with tensoring on the left. -/
@[instance_reducible]
def functorLeftLinear : (RightModule.functor A).LeftLinear D :=
  FiniteModules.leftLinearOfLineator _ (fun _ _ => Iso.refl _)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c c' N => RightMod.hom_ext (by
      change 𝟙 _ ≫ (α_ c c' N.X).hom = (α_ c c' N.X).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _
      simp))
    (fun _ => (Category.id_comp _).symm)

/-- The functor from the right modules of `TensorCat.RightMod` to those of `Canon.RightModule`
commutes with tensoring on the left. -/
@[instance_reducible]
def inverseLeftLinear : (RightModule.inverse A).LeftLinear D :=
  FiniteModules.leftLinearOfLineator _ (fun _ _ => Iso.refl _)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c c' N => Canon.RightModule.Hom.ext (by
      change 𝟙 _ ≫ (α_ c c' N.X).hom = (α_ c c' N.X).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _
      simp))
    (fun _ => (Category.id_comp _).symm)

/-- A separable module category is a retract of the acting category. -/
theorem nonempty_leftModuleRetract {k : Type w} [Field k] [Preadditive D] [Linear k D]
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction D M]
    (h : Canon.IsSeparableLeftModuleCategory k D M) : Nonempty (LeftModuleRetract D M) := by
  obtain ⟨A, _, hA, E, _, -, -⟩ := h
  obtain ⟨R⟩ := FurtherNotions.SeparableBimodule.nonempty_leftModuleRetract_rightMod
    ((isSeparableAlgebraObject_iff A).1 hA)
  have : (RightModule.equivalence A).functor.LeftLinear D := functorLeftLinear A
  exact ⟨FurtherNotions.SeparableBimodule.leftModuleRetractOfEquivalence
    (FurtherNotions.SeparableBimodule.leftModuleRetractOfEquivalence R (RightModule.equivalence A)) E⟩

/-- A module category satisfies `Canon.IsSeparableLeftModuleCategory` exactly when it is equivalent,
as a linear module category, to the category `TensorCat.RightMod` of right modules over a separable
algebra. -/
theorem isSeparableLeftModuleCategory_iff {k : Type w} [Field k] [Preadditive D] [Linear k D]
    [MonoidalPreadditive D] [MonoidalLinear k D]
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction D M] :
    Canon.IsSeparableLeftModuleCategory k D M ↔
      ∃ A : Mon D, IsSeparableAlgebra A.X ∧ IsModuleEquivalent k D M (RightMod A.X) := by
  constructor
  · rintro ⟨A, _, hA, E, _, h₁, h₂⟩
    have := functorLeftLinear A
    refine ⟨Mon.mk A, (isSeparableAlgebraObject_iff A).1 hA, E.functor ⋙ RightModule.functor A,
      inferInstance, ⟨fun {_ _ f g} => RightMod.hom_ext h₁.map_add⟩,
      ⟨fun f r => RightMod.hom_ext (h₂.map_smul f r)⟩, ?_⟩
    exact (E.trans (RightModule.equivalence A)).isEquivalence_functor
  · rintro ⟨A, hA, F, _, h₁, h₂, _⟩
    have := inverseLeftLinear A.X
    refine ⟨A.X, A.mon, (isSeparableAlgebraObject_iff A.X).2 hA,
      F.asEquivalence.trans (RightModule.equivalence A.X).symm,
      inferInstanceAs ((F ⋙ RightModule.inverse A.X).LeftLinear D),
      ⟨fun {_ _ f g} => congrArg Subtype.val (h₁.map_add (f := f) (g := g))⟩,
      ⟨fun f r => congrArg Subtype.val (h₂.map_smul f r)⟩⟩

end RightModule

section Forward

variable {k : Type w} [Field k] {C P : Canon.FiniteTensorCat.{w, w, w + 1} k}

/-- A monoidal functor that is a Deligne product in the sense of `Canon.IsDeligneProduct` presents
its target as a product in the sense of `TensorCat.FinTensorCat.Product`. -/
noncomputable def productOfOther (box : C.carrier × C.carrierᴹᵒᵖ ⥤ P.carrier) (hbox : box.Monoidal)
    (h : Canon.IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor C.carrier) ⋙ box))) :
    FinTensorCat.Product (FinTensorCat.ofOther C) (FinTensorCat.ofOther C).mop
      (FinTensorCat.ofOther P) where
  functor := box
  monoidal := hbox
  isDeligneTensorProduct := by
    have h' := DeligneProduct.isDeligneTensorProduct_iff.{w, w, w + 1}.2 h
    have : (unmopFunctor C.carrier).IsEquivalence :=
      (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
    let _ := mopPreadditiveStructure C.carrier
    let _ := mopLinearStructure C.carrier k
    exact h'.precomp_of_isEquivalence (𝟭 C.carrier) ⟨inferInstance, inferInstance, inferInstance⟩
      (unmopFunctor C.carrier) (isRightExactLinear_unmopFunctor C.carrier)

/-- Over a perfect field, `Canon.IsSeparableTensorCategory` implies that the Drinfeld centre is
semisimple. -/
theorem isSeparable_of_isSeparableTensorCategory [PerfectField k]
    (h : Canon.IsSeparableTensorCategory C) : IsSeparable k C.carrier := by
  obtain ⟨hss, P, box, hbox, hP, M, ⟨e, iso, hiso⟩, hM, -⟩ := h
  obtain ⟨R⟩ := nonempty_leftModuleRetract hM
  exact isSeparable_of_comparison (productOfOther box hbox hP)
    ⟨fun X => Semisimple.isSemisimpleObject_iff.1 (hss.isSemisimpleObject X)⟩ ⟨inferInstance, rfl⟩
    ⟨fun c => isRightExactLinear_iff_other.2 (M.bimodule.left_actionLeft c),
      fun m => isRightExactLinear_iff_other.2 (M.bimodule.left_actionRight m)⟩ e
    (comparisonLinearOver (productOfOther box hbox hP) (iso := iso) hiso) R

end Forward

/-- An abelian category in which every object is semisimple satisfies
`Canon.IsSemisimpleCategory`. -/
theorem isSemisimpleCategory_of_isSemisimple {T : Type u} [Category.{v} T] [Abelian T]
    (h : IsSemisimple T) : Canon.IsSemisimpleCategory T :=
  ⟨fun X => Semisimple.isSemisimpleObject_iff.2 (h.isSemisimpleObject X),
    fun _ _ _ hf => isIso_of_hom_simple hf⟩

section Backward

variable {k : Type w} [Field k] {C : Canon.FiniteTensorCat.{w, w, w + 1} k}

/-- A semisimple finite tensor category `C` satisfies `Canon.IsSeparableTensorCategory` as soon as
the action on `C` of some Deligne product of `C` and its monoidal opposite is separable, and so is
the action of the vector spaces. -/
theorem isSeparableTensorCategory_of_evaluation (hss : Canon.IsSemisimpleCategory C.carrier)
    {E : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product (FinTensorCat.ofOther C) (FinTensorCat.ofOther C).mop E)
    (hl : Canon.IsSeparableLeftModuleCategory k E.carrier T.evaluation.carrier)
    (hr : Canon.IsSeparableRightModuleCategory k (FinTensorCat.vect k).carrier
      T.evaluation.carrier) : Canon.IsSeparableTensorCategory C := by
  refine ⟨hss, E.toOther, T.functor, T.monoidal, ?_, T.evaluation.toOther, ?_, hl, hr⟩
  · refine DeligneProduct.isDeligneTensorProduct_iff.{w, w, w + 1}.1 ?_
    have : (mopFunctor C.carrier).IsEquivalence :=
      (MonoidalOpposite.mopEquiv C.carrier).isEquivalence_functor
    exact @IsDeligneTensorProduct.precomp_of_isEquivalence k _ C.carrier _ _ _ C.carrier _ _ _
      C.carrier _ _ _ (FinTensorCat.ofOther C).mop.carrier _ _ _ E.carrier _ _ _ _
      T.isDeligneTensorProduct (𝟭 C.carrier) _ ⟨inferInstance, inferInstance, inferInstance⟩
      (mopFunctor C.carrier) this (isRightExactLinear_mopFunctor C.carrier)
  · exact ⟨CategoryTheory.Equivalence.refl, fun c d m => (T.evaluationIso (c, mop d) m).symm,
      isTwoSidedComparison_evaluation T⟩

attribute [local instance] mopPreadditiveStructure mopLinearStructure
  MonoidalLeftAction.monoidalOppositeLeftAction

omit C in
/-- A right module category over `D` is separable if it is separable as a left module category over
the monoidal opposite of `D`. -/
theorem isSeparableRightModuleCategory_of_mop {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction D M] (h : Canon.IsSeparableLeftModuleCategory k Dᴹᵒᵖ M) :
    Canon.IsSeparableRightModuleCategory k D M := by
  obtain ⟨A, hA, hs, e, he, h₁, h₂⟩ := h
  have := unmopFunctor_additive D
  have := unmopFunctor_linear D k
  exact ⟨A, hA, hs, e, he,
    ⟨fun {_ _ f g} => (congrArg (unmopFunctor D).map (h₁.map_add (f := f) (g := g))).trans
      (unmopFunctor D).map_add⟩,
    ⟨fun f r => (congrArg (unmopFunctor D).map (h₂.map_smul f r)).trans
      ((unmopFunctor D).map_smul r _)⟩⟩

omit C in
/-- A semisimple right module category over a separable tensor category is separable. -/
theorem isSeparableRightModuleCategory_of_isSeparable {D : Type u} [Category.{v} D]
    [MonoidalCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
    (hD : IsSeparable k D) [IsFiniteAbelian k M] [IsSemisimple M]
    (hact : IsRightExactBilinear k (MonoidalRightAction.curriedAction D M)) :
    Canon.IsSeparableRightModuleCategory k D M := by
  have := unmopFunctor_additive D
  have := unmopFunctor_linear D k
  have : MonoidalPreadditive Dᴹᵒᵖ := monoidalPreadditive_mop
  have : MonoidalLinear k Dᴹᵒᵖ := monoidalLinear_mop k
  exact isSeparableRightModuleCategory_of_mop (isSeparableLeftModuleCategory_iff.2
    (FurtherNotions.SeparableBimodule.exists_isSeparableAlgebra_isModuleEquivalent hD.mop
      ⟨fun d => hact.1 d.unmop, fun m => (isRightExactLinear_unmopFunctor D).comp (hact.2 m)⟩))

/-- A finite tensor category over a perfect field that is semisimple with its Drinfeld centre
satisfies `Canon.IsSeparableTensorCategory`. -/
theorem isSeparableTensorCategory_of_isSeparable (h : IsSeparable k C.carrier) :
    Canon.IsSeparableTensorCategory C := by
  have : PerfectField k := h.1
  have hss : IsSemisimple C.carrier := h.2.1.toIsSemisimple
  obtain ⟨E, ⟨T⟩⟩ := FinTensorCat.exists_product (FinTensorCat.ofOther C)
    (FinTensorCat.ofOther C).mop
  have : IsSemisimple T.evaluation.carrier := hss
  exact isSeparableTensorCategory_of_evaluation
    (isSemisimpleCategory_of_isSemisimple hss) T
    (isSeparableLeftModuleCategory_iff.2
      (FurtherNotions.SeparableBimodule.exists_isSeparableAlgebra_isModuleEquivalent
        (T.isSeparable h (FinTensorCat.isSeparable_mop (FinTensorCat.ofOther C) h))
        T.evaluation.leftAction_bilinear))
    (isSeparableRightModuleCategory_of_isSeparable FinTensorCat.isSeparable_vect
      T.evaluation.rightAction_bilinear)

end Backward

section ModuleObject

open MonoidalLeftAction MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalLeftAction C D] {A : C} [MonObj A]

/-- A separable algebra `A` acting on an object `X` of a module category: the action
`A ⊙ₗ X ⟶ X` has a section that commutes with the action of `A`. -/
theorem exists_section_smul (hA : IsSeparableAlgebra A) (X : D) [ModObj A X] :
    ∃ i : X ⟶ A ⊙ₗ X, i ≫ γ[A, X] = 𝟙 X ∧
      γ[A, X] ≫ i = A ⊴ₗ i ≫ (αₗ A A X).inv ≫ μ[A] ⊵ₗ X := by
  obtain ⟨s, hs, hl, hr⟩ := hA
  have hr' := unit_comp_section_mul_right hr
  have hl' := unit_comp_section_mul_left hl
  obtain ⟨t, ht⟩ : ∃ t, t = η[A] ≫ s := ⟨_, rfl⟩
  rw [← ht] at hr' hl'
  refine ⟨(λₗ X).inv ≫ t ⊵ₗ X ≫ (αₗ A A X).hom ≫ A ⊴ₗ γ[A, X], ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← ModObj.mul_smul, ← comp_actionHomLeft_assoc, ht, Category.assoc, hs, Category.comp_id,
      ModObj.one_smul, Iso.inv_hom_id]
  · trans s ⊵ₗ X ≫ (αₗ A A X).hom ≫ A ⊴ₗ γ[A, X]
    · have e : (λ_ A).inv ⊵ₗ X = (λₗ (A ⊙ₗ X)).inv ≫ (αₗ (𝟙_ C) A X).inv := by
        rw [← cancel_mono ((λ_ A).hom ⊵ₗ X), ← comp_actionHomLeft, Iso.inv_hom_id,
          id_actionHomLeft, leftUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id]
      conv_rhs => rw [← hr']
      rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, tensor_actionHomRight]
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
        Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp, e]
      simp
    · have e : (ρ_ A).inv ⊵ₗ X ≫ (αₗ A (𝟙_ C) X).hom = A ⊴ₗ (λₗ X).inv := by
        rw [← cancel_mono (A ⊴ₗ (λₗ X).hom), Category.assoc, ← rightUnitor_actionHom,
          ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft, ← actionHomRight_comp,
          Iso.inv_hom_id, actionHomRight_id]
      have e' : (α_ A A A).inv ⊵ₗ X ≫ (αₗ (A ⊗ A) A X).hom ≫ (αₗ A A (A ⊙ₗ X)).hom =
          (αₗ A (A ⊗ A) X).hom ≫ A ⊴ₗ (αₗ A A X).hom := by
        rw [← associator_actionHom, ← comp_actionHomLeft_assoc, Iso.inv_hom_id, id_actionHomLeft,
          Category.id_comp]
      have e'' : (μ[A] ▷ A) ⊵ₗ X ≫ (αₗ A A X).hom ≫ A ⊴ₗ γ[A, X] =
          (αₗ (A ⊗ A) A X).hom ≫ (αₗ A A (A ⊙ₗ X)).hom ≫
            A ⊴ₗ A ⊴ₗ γ[A, X] ≫ (αₗ A A X).inv ≫ μ[A] ⊵ₗ X := by
        rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
          ← action_exchange, tensor_actionHomRight, Category.assoc, Category.assoc]
      conv_lhs => rw [← hl']
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc, reassoc_of% e,
        actionHomRight_comp, e'', reassoc_of% e', Iso.inv_hom_id_assoc]

end ModuleObject

section Official

variable {k : Type w} [Field k]

/-- A finite tensor category is a finite linear category with duals. -/
theorem isFiniteTensorCategory_iff {T : Type u} [Category.{v} T] [Abelian T]
    [Linear k T] [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T] :
    IsFiniteTensorCategory k T ↔ TensorCat.IsFiniteAbelian k T ∧ Nonempty (RigidCategory T) :=
  ⟨fun h => ⟨(SharedLemmasB.isFiniteAbelian_iff k T).2 h.toIsFiniteAbelian,
    ⟨{ rightDual := fun X => (h.nonempty_hasRightDual X).some
       leftDual := fun X => (h.nonempty_hasLeftDual X).some }⟩⟩,
    fun ⟨h, ⟨_⟩⟩ =>
      { (SharedLemmasB.isFiniteAbelian_iff k T).1 h with
        nonempty_hasLeftDual := fun _ => ⟨inferInstance⟩
        nonempty_hasRightDual := fun _ => ⟨inferInstance⟩ }⟩

/-- A tensor category with a separable canonical algebra has a semisimple Drinfeld centre: the
separability turns a section of the universal map from the coend of the objects `U ⊗ Uᘁ` to the unit
into one that commutes with the half-braidings. -/
theorem isSeparable_of_canonicalAlgebra {T : Type u} [Category.{v} T] [Abelian T] [Linear k T]
    [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
    (h : CategoryTheory.IsSeparableTensorCategory k T) : IsSeparable k T := by
  obtain ⟨hk, hfin, hss, P, i₁, i₂, i₃, i₄, i₅, i₆, E, i₇, A, ⟨hE, H, rfl⟩, hsep⟩ := h
  obtain ⟨q, hq, hqA⟩ := @exists_section_smul _ _ _ _ _ _ _ _ hsep (𝟙_ T)
    ⟨H.ev, H.one_ev, H.mul_ev⟩
  obtain ⟨hfa, ⟨rig⟩⟩ := isFiniteTensorCategory_iff.1 hfin
  have hss' : IsSemisimple T := ⟨fun X => by
    obtain ⟨n, S, b, hS, hb, ⟨i⟩⟩ := hss.toIsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, b, hS, hb, ⟨i.symm⟩⟩⟩
  have hmf : IsMultifusion k T :=
    { hfa, hss' with
      rigid := ⟨rig⟩
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  refine hmf.isSeparable_of_regular_center fun φ => ?_
  obtain ⟨g, hg, hgs⟩ := IsFiniteAbelian.exists_separable_generator k T
  obtain ⟨D₀, hD₀⟩ := DinaturalCoend.exists_of_separable_generator (k := k) g gᘁ hg hgs
  obtain ⟨D₁, rfl⟩ := D₀.exists_centralCoend hD₀ (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    fun U => ⟨ᘁU, ⟨inferInstance⟩⟩
  have := D₁.epi_ε
  obtain ⟨⟨σ, hσ⟩⟩ := (hss'.isSplitEpi_of_epi D₁.ε).exists_splitEpi
  obtain ⟨s, hs, hsβ⟩ := E.exists_section_commutes_halfBraiding hE H q hq hqA D₁.β D₁.ε
    (fun U => D₁.ε_β U Uᘁ) σ hσ
  exact DrinfeldCenter.exists_comp_comp_eq_of_averagingDatum_functor (𝟭 T)
    { D₁ with s := s, s_ε := hs, s_β := hsβ }
    (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) (fun G _ => hD₀.isUniversalFor (𝟭 T ⋙ G))
    (fun e => ⟨e, 𝟙 e, 𝟙 e, Category.comp_id _⟩)
    (fun f => exists_comp_comp_eq_of_isSemisimple k f) φ

/-- A finite tensor category over a perfect field that is semisimple with its Drinfeld centre has a
separable canonical algebra. -/
theorem canonicalAlgebra_of_isSeparable {T : Type (w + 1)} [Category.{w} T] [Abelian T]
    [Linear k T] [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
    (h : IsSeparable k T) : CategoryTheory.IsSeparableTensorCategory k T := by
  have : PerfectField k := h.1
  have hT := h.2.1
  have : Limits.HasFiniteBiproducts T := Abelian.hasFiniteBiproducts
  obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, hsep, -⟩ :=
    FinTensorCat.exists_isCanonicalAlgebra
      ({ carrier := T, isFiniteAbelian := hT.toIsFiniteAbelian, rigid := hT.rigid
         tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k T hT.rigid } :
        FinTensorCat.{w, w, w + 1} k)
  exact ⟨h.1, isFiniteTensorCategory_iff.2 ⟨hT.toIsFiniteAbelian, hT.rigid⟩,
    Semisimple.isSemisimpleCategory_iff_of_hasFiniteBiproducts.2
      (isSemisimpleCategory_of_isSemisimple hT.toIsSemisimple),
    P, i₁, i₂, i₃, i₄, i₅, i₆, V, i₇, A, hA, hsep h⟩

end Official

section Main

variable {k : Type w} [Field k] {C : Canon.FiniteTensorCat.{w, w, w + 1} k}

/-- **The two notions of a separable tensor category agree over perfect fields**: a finite tensor
category satisfies `CategoryTheory.IsSeparableTensorCategory` exactly when the ground field is
perfect and `Canon.IsSeparableTensorCategory` holds. -/
theorem isSeparableTensorCategory_iff :
    CategoryTheory.IsSeparableTensorCategory k C.carrier ↔
      PerfectField k ∧ Canon.IsSeparableTensorCategory C :=
  ⟨fun h => ⟨h.1, isSeparableTensorCategory_of_isSeparable (isSeparable_of_canonicalAlgebra h)⟩,
    fun ⟨_, h⟩ =>
      canonicalAlgebra_of_isSeparable (isSeparable_of_isSeparableTensorCategory h)⟩

end Main

section Imperfect

variable {k : Type w} [Field k]

/-- A module category `M` over `D` with an object `x` for which `d ↦ d ⊙ₗ x` is an equivalence is
separable: it is the category of modules over the unit algebra. -/
theorem isSeparableLeftModuleCategory_of_isEquivalence {D : Type u} [Category.{v} D]
    [MonoidalCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction D M] (x : M)
    [(MonoidalLeftAction.actionRight D x).Additive] [(MonoidalLeftAction.actionRight D x).Linear k]
    [(MonoidalLeftAction.actionRight D x).IsEquivalence] :
    Canon.IsSeparableLeftModuleCategory k D M := by
  have hact (N : RightMod (𝟙_ D)) : N.act = (ρ_ N.X).hom := by simpa using N.act_one
  have : (RightMod.forget (𝟙_ D)).Full :=
    ⟨fun {N P} f => ⟨⟨f, by rw [hact, hact]; exact (rightUnitor_naturality f).symm⟩, rfl⟩⟩
  have : (RightMod.forget (𝟙_ D)).EssSurj :=
    ⟨fun X => ⟨⟨X, (ρ_ X).hom, by simp, by simp [unitors_equal]⟩, ⟨Iso.refl X⟩⟩⟩
  have : (RightMod.forget (𝟙_ D)).IsEquivalence := { }
  let _ : (RightMod.forget (𝟙_ D)).LeftLinear D := FurtherNotions.SeparableBimodule.forgetLeftLinear
  let _ : (MonoidalLeftAction.actionRight D x).LeftLinear D := actionRightLinear D x
  obtain ⟨e, h, h₁, h₂⟩ : ∃ (e : RightMod (𝟙_ D) ≌ M) (_ : e.functor.LeftLinear D),
      e.functor.Additive ∧ e.functor.Linear k :=
    ⟨(RightMod.forget (𝟙_ D) ⋙ MonoidalLeftAction.actionRight D x).asEquivalence,
      inferInstanceAs ((RightMod.forget (𝟙_ D) ⋙ MonoidalLeftAction.actionRight D x).LeftLinear D),
      inferInstanceAs (RightMod.forget (𝟙_ D) ⋙ MonoidalLeftAction.actionRight D x).Additive,
      inferInstanceAs ((RightMod.forget (𝟙_ D) ⋙ MonoidalLeftAction.actionRight D x).Linear k)⟩
  have hM : IsModuleEquivalent k D M (RightMod (𝟙_ D)) :=
    ⟨e.inverse, TensorCat.inverseLeftLinear e, Equivalence.inverse_additive _,
      Equivalence.inverseLinear k _, inferInstance⟩
  have hD : IsSeparableAlgebra (𝟙_ D) := by
    refine ⟨(λ_ (𝟙_ D)).inv, ?_, ?_, ?_⟩
    · simp
    · simp
      monoidal_coherence
    · simp
      monoidal_coherence
  exact isSeparableLeftModuleCategory_iff.2 ⟨Mon.trivial D, hD, hM⟩

/-- A right exact linear endofunctor of the finite-dimensional vector spaces that carries the
line to a line is an equivalence. -/
theorem isEquivalence_of_unit {F : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k}
    (hF : IsRightExactLinear k F)
    (i : F.obj (𝟙_ (FGModuleCat.{w} k)) ≅ 𝟙_ (FGModuleCat.{w} k)) : F.IsEquivalence := by
  have hid : IsRightExactLinear k (𝟭 (FGModuleCat.{w} k)) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨θ, hθ⟩ := FiniteModules.exists_natTrans_app_unit hF hid i.hom
  obtain ⟨_, -, _⟩ := hF
  have : IsIso (θ.app (FGModuleCat.of k k)) := by
    change IsIso (θ.app (𝟙_ (FGModuleCat.{w} k)))
    rw [hθ]
    infer_instance
  have := FiniteModules.isIso_of_isIso_app_ring θ
  exact Functor.isEquivalence_of_iso (asIso θ).symm

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- The finite-dimensional vector spaces are separable for every right exact bilinear action of
their monoidal opposite on them. -/
theorem isSeparableLeftModuleCategory_mop
    [MonoidalLeftAction (FGModuleCat.{w} k)ᴹᵒᵖ (FGModuleCat.{w} k)]
    (hact : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k)ᴹᵒᵖ (FGModuleCat.{w} k))) :
    Canon.IsSeparableLeftModuleCategory k (FGModuleCat.{w} k)ᴹᵒᵖ (FGModuleCat.{w} k) := by
  have := unmopFunctor_additive (FGModuleCat.{w} k)
  have := unmopFunctor_linear (FGModuleCat.{w} k) k
  have : MonoidalPreadditive (FGModuleCat.{w} k)ᴹᵒᵖ := monoidalPreadditive_mop
  have : MonoidalLinear k (FGModuleCat.{w} k)ᴹᵒᵖ := monoidalLinear_mop k
  let x : FGModuleCat.{w} k := 𝟙_ (FGModuleCat.{w} k)
  have h := hact.2 x
  have : (mopFunctor (FGModuleCat.{w} k)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv (FGModuleCat.{w} k)).isEquivalence_functor
  have : (mopFunctor (FGModuleCat.{w} k) ⋙
      MonoidalLeftAction.actionRight (FGModuleCat.{w} k)ᴹᵒᵖ x).IsEquivalence :=
    isEquivalence_of_unit ((isRightExactLinear_mopFunctor (FGModuleCat.{w} k)).comp h)
      (MonoidalLeftAction.actionUnitIso x)
  have := Functor.isEquivalence_of_comp_left (mopFunctor (FGModuleCat.{w} k))
    (MonoidalLeftAction.actionRight (FGModuleCat.{w} k)ᴹᵒᵖ x)
  obtain ⟨h₁, h₂, -⟩ := h
  have : (MonoidalLeftAction.actionRight (FGModuleCat.{w} k)ᴹᵒᵖ x).Additive := h₁
  have : (MonoidalLeftAction.actionRight (FGModuleCat.{w} k)ᴹᵒᵖ x).Linear k := h₂
  exact isSeparableLeftModuleCategory_of_isEquivalence x

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable (k) in
/-- The finite-dimensional vector spaces over any field satisfy
`Canon.IsSeparableTensorCategory`. -/
theorem isSeparableTensorCategory_vect :
    Canon.IsSeparableTensorCategory (Canon.FiniteTensorCat.vect.{w} k) := by
  let D : FinTensorCat.{w, w, w + 1} k := (FinTensorCat.ofOther (Canon.FiniteTensorCat.vect k)).mop
  let T : FinTensorCat.Product (FinTensorCat.ofOther (Canon.FiniteTensorCat.vect k)) D D :=
    D.leftUnitProduct
  have hr := T.evaluation.rightAction_bilinear
  exact isSeparableTensorCategory_of_evaluation
    (isSemisimpleCategory_of_isSemisimple fgModuleCat_isSemisimple) T
    (@isSeparableLeftModuleCategory_mop k _ T.evaluation.leftAction
      T.evaluation.leftAction_bilinear)
    (isSeparableRightModuleCategory_of_mop (@isSeparableLeftModuleCategory_mop k _
      (@MonoidalLeftAction.monoidalOppositeLeftAction _ _ _ _ _ T.evaluation.rightAction)
      ⟨fun d => hr.1 d.unmop,
        fun m => (isRightExactLinear_unmopFunctor (FGModuleCat.{w} k)).comp (hr.2 m)⟩))

/-- **The two notions differ over imperfect fields**: the finite-dimensional vector spaces over the
rational functions in one variable over the field with two elements satisfy
`Canon.IsSeparableTensorCategory` and not `CategoryTheory.IsSeparableTensorCategory`. -/
theorem isSeparableTensorCategory_vect_and_not :
    Canon.IsSeparableTensorCategory (Canon.FiniteTensorCat.vect.{0} (RatFunc (ZMod 2))) ∧
      ¬CategoryTheory.IsSeparableTensorCategory (RatFunc (ZMod 2))
        (Canon.FiniteTensorCat.vect.{0} (RatFunc (ZMod 2))).carrier :=
  ⟨isSeparableTensorCategory_vect _, fun h => RatFunc.not_perfectField_zmod 2 h.1⟩

end Imperfect

end Published.Links.SeparableTensor
