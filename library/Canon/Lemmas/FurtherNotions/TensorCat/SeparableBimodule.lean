/-
Separability of a tensor category as separability of its bimodule category over the enveloping
category and vector spaces.
-/
import Canon.Lemmas.DrinfeldCenter.RegularSeparable
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Natural
import Canon.Lemmas.Ostrik.MultifusionRight
import Canon.Lemmas.FurtherNotions.TensorCat.EvaluationCenter
import Canon.Lemmas.TensorCat.Dual.SeparableDuality
import Canon.Lemmas.TensorCat.RightModule.Separable
import Canon.Lemmas.TensorCat.TCSep.ModuleRetractRegular
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.RightModuleCategory

/-!
# Separable tensor categories and separable bimodule categories

A finite semisimple tensor category `C` over a perfect field `k` is called separable in
`TensorCat.IsSeparable` when its Drinfeld centre is semisimple. This file proves that the condition
agrees with the definition by bimodule categories: the category `C`, on which `C ⊠ Cᵐᵒᵖ` acts from
the left by tensoring on the two sides and the finite-dimensional vector spaces from the right
(`TensorCat.FinTensorCat.Product.evaluation`), is separable on both sides. A left module category
is separable when it is the category of right modules over a separable algebra of the acting
category, and a right one when it is that of left modules over such an algebra.

* `FurtherNotions.SeparableBimodule.isSeparable_iff_evaluation`: the two definitions agree, for every
  presentation of `C ⊠ Cᵐᵒᵖ`.
* `FurtherNotions.SeparableBimodule.exists_isSeparableAlgebra_isModuleEquivalent` and
  `FurtherNotions.SeparableBimodule.exists_isSeparableAlgebra_leftMod`: every finite semisimple module
  category over a separable tensor category is separable. Over the perfect field `k` the
  evaluations of the internal Homs out of a generator have natural sections, and averaging makes
  these compatible with the action.
* `FurtherNotions.SeparableBimodule.nonempty_leftModuleRetract_rightMod`: the right modules over a
  separable algebra `A` are, as a module category, a retract of the acting category, since the
  actions `N ⊗ A ⟶ N` have compatible sections.
* `FurtherNotions.SeparableBimodule.isSeparable_of_leftModuleRetract`: if `C` is a retract of
  `C ⊠ Cᵐᵒᵖ` in this sense, every morphism of the Drinfeld centre of `C` is von Neumann regular, so
  that the centre is semisimple.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

namespace FurtherNotions.SeparableBimodule

open TensorCat TensorCat.Ostrik

section Semisimple

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction D M]

/-- Over a perfect field the evaluations `Hom(m, n) ⊙ₗ m ⟶ n` of a finite semisimple module
category have sections natural in `n`, when every object is a retract of some `X ⊙ₗ m`. -/
theorem exists_natural_section_ev [PerfectField k] [IsFiniteAbelian k M] [IsSemisimple M]
    [ActionLinear k D M] {m : M} (ih : ∀ n : M, InternalHom D m n)
    (hgen : ∀ n : M, ∃ (X : D) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    ∃ q : ∀ n, n ⟶ (ih n).obj ⊙ₗ m,
      (∀ {n n' : M} (f : n ⟶ n'), f ≫ q n' = q n ≫ ihomMap ih f ⊵ₗ m) ∧
        ∀ n, q n ≫ (ih n).ev = 𝟙 n := by
  have := ihom_additive (k := k) ih
  have := ihom_linear (k := k) ih
  have := actionRight_additive k (C := D) m
  have := actionRight_linear k (C := D) m
  have : HasKernels M := IsLocallyFinite.hasKernels k M
  obtain ⟨G⟩ := FusionFieldTheory.Dualizable.nonempty_separableGenerator k M
  obtain ⟨q, hq⟩ := G.exists_regular (exists_comp_comp_eq_of_isSemisimple k)
    ({ app := fun n => (ih n).ev, naturality := fun _ _ f => ihomMap_ev ih f } :
      ihom ih ⋙ actionRight D m ⟶ 𝟭 M)
  refine ⟨fun n => q.app n, fun f => q.naturality f, fun n => ?_⟩
  obtain ⟨X, i, r, hir⟩ := hgen n
  have hs : (i ≫ (ih n).homEquiv X r ⊵ₗ m) ≫ (ih n).ev = 𝟙 n := by
    rw [Category.assoc, InternalHom.homEquiv_actionHomLeft_comp_ev, hir]
  have h : (ih n).ev ≫ q.app n ≫ (ih n).ev = (ih n).ev := congrArg (fun t => t.app n) hq
  calc q.app n ≫ (ih n).ev
      = (i ≫ (ih n).homEquiv X r ⊵ₗ m) ≫ (ih n).ev ≫ q.app n ≫ (ih n).ev := by
        rw [← Category.assoc _ (ih n).ev, hs, Category.id_comp]
    _ = 𝟙 n := by rw [h, hs]

/-- **A finite semisimple module category over a separable tensor category is separable**: it is
the category of right modules over a separable algebra. -/
theorem exists_isSeparableAlgebra_isModuleEquivalent [MonoidalPreadditive D] [MonoidalLinear k D]
    (hD : IsSeparable k D) [IsFiniteAbelian k M] [IsSemisimple M]
    (hact : IsRightExactBilinear k (curriedAction D M)) :
    ∃ A : Mon D, IsSeparableAlgebra A.X ∧ IsModuleEquivalent k D M (RightMod A.X) := by
  have : PerfectField k := hD.1
  have : IsMultifusion k D := hD.2.1
  have : ActionLinear k D M := actionLinear_of_isRightExactBilinear hact
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst hab
  obtain ⟨m, hgen⟩ := exists_generator_of_isFiniteAbelian k (C := D) (M := M)
  have ih : ∀ n : M, InternalHom D m n := fun n =>
    (nonempty_internalHom_of_isFiniteAbelian IsLocallyFinite.finite_hom hact m n).some
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k D).rigid
  obtain ⟨E, hE⟩ := hD.exists_averagingDatum
  obtain ⟨q, hqn, hq⟩ := exists_natural_section_ev (k := k) ih hgen
  have hsep := isSeparableAlgebra_endMon_of_natural_section k ih (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    E hE q hqn hq
  have hiso : ∀ (X : D) (n : M), IsIso (tau ih X n) := fun X n => isIso_tau ih X (Xᘁ) n
  have hadd := toRightModule_additive k ih
  exact ⟨endMon ih, hsep, toRightModule ih, toRightModuleLeftLinear ih hiso, hadd,
    toRightModule_linear k ih, toRightModule_isEquivalence ih (fun X => hiso X m) hgen hsep⟩

end Semisimple

section Right

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]

attribute [local instance] mopPreadditiveStructure mopLinearStructure
  MonoidalLeftAction.monoidalOppositeLeftAction Mod.rightAction

/-- A finite semisimple right module category over a separable tensor category is the category of
left modules over a separable algebra. -/
theorem exists_isSeparableAlgebra_leftMod (hD : IsSeparable k D) [IsFiniteAbelian k M]
    [IsSemisimple M] (hact : IsRightExactBilinear k (MonoidalRightAction.curriedAction D M)) :
    ∃ B : Mon D, IsSeparableAlgebra B.X ∧ IsRightModuleEquivalent k D M (Mod D B.X) := by
  have := unmopFunctor_additive D
  have := unmopFunctor_linear D k
  have : MonoidalPreadditive Dᴹᵒᵖ := monoidalPreadditive_mop
  have : MonoidalLinear k Dᴹᵒᵖ := monoidalLinear_mop k
  obtain ⟨R, hR, F, hF, hadd, hlin, heq⟩ :=
    exists_isSeparableAlgebra_isModuleEquivalent (k := k) (D := Dᴹᵒᵖ) (M := M) hD.mop
      ⟨fun d => hact.1 (MonoidalOpposite.unmop d),
        fun m => (isRightExactLinear_unmopFunctor D).comp (hact.2 m)⟩
  let _ := rightModMopToLeftModLeftLinear R
  let _ : (F ⋙ rightModMopToLeftMod R).LeftLinear Dᴹᵒᵖ := inferInstance
  have := rightModMopToLeftMod_isEquivalence R
  refine ⟨unmopAlgebra R, isSeparableAlgebra_unmopAlgebra hR, F ⋙ rightModMopToLeftMod R,
    rightLinearOfMop _, ⟨fun {X Y f g} => Mod.hom_ext _ _ ?_⟩,
    ⟨fun {X Y} f r => Mod.hom_ext _ _ ?_⟩, inferInstance⟩
  · change (F.map (f + g)).1.unmop = (F.map f).1.unmop + (F.map g).1.unmop
    rw [hadd.map_add]
    exact (unmopFunctor D).map_add
  · change (F.map (r • f)).1.unmop = r • (F.map f).1.unmop
    rw [hlin.map_smul]
    exact (unmopFunctor D).map_smul (R := k) _ _

end Right

section Retract

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- A module category equivalent to a retract of the acting category is a retract of it. -/
noncomputable def leftModuleRetractOfEquivalence {D : Type*} [Category D] [MonoidalCategory D]
    {M N : Type*} [Category M] [Category N] [MonoidalLeftAction D M] [MonoidalLeftAction D N]
    (R : LeftModuleRetract D N) (e : M ≌ N) [e.functor.LeftLinear D] : LeftModuleRetract D M :=
  letI := inverseLeftLinear (C := D) e
  { functor := e.functor ⋙ R.functor
    point := e.inverse.obj R.point
    incl := fun m => e.unit.app m ≫ e.inverse.map (R.incl (e.functor.obj m)) ≫
      δₗ e.inverse (R.functor.obj (e.functor.obj m)) R.point
    retr := fun m => μₗ e.inverse (R.functor.obj (e.functor.obj m)) R.point ≫
      e.inverse.map (R.retr (e.functor.obj m)) ≫ e.unitInv.app m
    incl_naturality := fun {m m'} f => by
      have h := δₗ_naturality_left e.inverse (R.functor.map (e.functor.map f)) R.point
      change f ≫ e.unit.app m' ≫ _ = _ ≫ R.functor.map (e.functor.map f) ⊵ₗ _
      simp only [Category.assoc]
      rw [← h, ← e.inverse.map_comp_assoc, ← R.incl_naturality, e.inverse.map_comp_assoc]
      exact (e.unit.naturality_assoc f _).symm ▸ rfl
    retr_naturality := fun {m m'} f => by
      have h := μₗ_naturality_left e.inverse (R.functor.map (e.functor.map f)) R.point
      change R.functor.map (e.functor.map f) ⊵ₗ _ ≫ _ = _
      rw [reassoc_of% h, ← e.inverse.map_comp_assoc, R.retr_naturality, e.inverse.map_comp_assoc]
      simp only [Category.assoc]
      congr 2
      exact e.unitInv.naturality f
    incl_retr := fun m => by
      simp only [Category.assoc, δₗ_comp_μₗ_assoc, ← e.inverse.map_comp_assoc, R.incl_retr]
      simp
    incl_linear := fun x m => by
      have hi : R.incl (e.functor.obj (x ⊙ₗ m)) ≫
          δₗ (e.functor ⋙ R.functor) x m ⊵ₗ R.point ≫
            (αₗ x (R.functor.obj (e.functor.obj m)) R.point).hom =
          δₗ e.functor x m ≫ x ⊴ₗ R.incl (e.functor.obj m) := by
        rw [← R.incl_linear, reassoc_of% (R.incl_naturality (δₗ e.functor x m)),
          ← comp_actionHomLeft_assoc]
        rfl
      have h := δₗ_naturality_left e.inverse (δₗ (e.functor ⋙ R.functor) x m) R.point
      have ha := δₗ_associativity e.inverse x (R.functor.obj (e.functor.obj m)) R.point
      have hr := δₗ_naturality_right e.inverse x (R.incl (e.functor.obj m))
      have hu := unit_comp_map_δₗ_comp_δₗ_inverse (C := D) e x m
      simp only [Category.assoc, actionHomRight_comp]
      erw [← reassoc_of% h, ha, ← e.inverse.map_comp_assoc, ← e.inverse.map_comp_assoc,
        Category.assoc, hi, e.inverse.map_comp_assoc, reassoc_of% hr, reassoc_of% hu]
    retr_linear := fun x m => by
      have hi : δₗ (e.functor ⋙ R.functor) x m ⊵ₗ R.point ≫
          (αₗ x (R.functor.obj (e.functor.obj m)) R.point).hom ≫
            x ⊴ₗ R.retr (e.functor.obj m) =
          R.retr (e.functor.obj (x ⊙ₗ m)) ≫ δₗ e.functor x m := by
        rw [← R.retr_naturality (δₗ e.functor x m), ← R.retr_linear, ← comp_actionHomLeft_assoc]
        rfl
      have h := μₗ_naturality_left e.inverse (δₗ (e.functor ⋙ R.functor) x m) R.point
      have ha : (αₗ x (R.functor.obj (e.functor.obj m)) (e.inverse.obj R.point)).hom ≫
          x ⊴ₗ μₗ e.inverse (R.functor.obj (e.functor.obj m)) R.point =
          μₗ e.inverse (x ⊗ R.functor.obj (e.functor.obj m)) R.point ≫
            e.inverse.map (αₗ x (R.functor.obj (e.functor.obj m)) R.point).hom ≫
              δₗ e.inverse x (R.functor.obj (e.functor.obj m) ⊙ₗ R.point) := by
        rw [μₗ_associativity_assoc, μₗ_comp_δₗ, Category.comp_id]
      have hr := δₗ_naturality_right e.inverse x (R.retr (e.functor.obj m))
      have hu : e.inverse.map (δₗ e.functor x m) ≫ δₗ e.inverse x (e.functor.obj m) ≫
          x ⊴ₗ e.unitInv.app m = e.unitInv.app (x ⊙ₗ m) := by
        rw [← cancel_epi (e.unit.app (x ⊙ₗ m)),
          reassoc_of% (unit_comp_map_δₗ_comp_δₗ_inverse (C := D) e x m), ← actionHomRight_comp]
        simp
      simp only [actionHomRight_comp]
      erw [reassoc_of% ha, reassoc_of% h, ← reassoc_of% hr, ← e.inverse.map_comp_assoc,
        ← e.inverse.map_comp_assoc, Category.assoc, hi, e.inverse.map_comp_assoc, hu] }

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {A : D} [MonObj A]

/-- Forgetting the action of the algebra commutes with tensoring on the left. -/
@[instance_reducible]
def forgetLeftLinear : (RightMod.forget A).LeftLinear D where
  μₗ c N := 𝟙 (c ⊗ N.X)
  δₗ c N := 𝟙 (c ⊗ N.X)
  μₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity c c' N := by
    change 𝟙 _ ≫ (α_ c c' N.X).hom = (α_ c c' N.X).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _
    simp
  μₗ_unitality _ := (Category.id_comp _).symm
  δₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity c c' N := by
    change 𝟙 _ ≫ (α_ c c' N.X).hom = (α_ c c' N.X).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _
    simp
  δₗ_unitality_inv _ := (Category.comp_id _).symm
  μₗ_comp_δₗ _ _ := Category.comp_id _
  δₗ_comp_μₗ _ _ := Category.comp_id _

/-- The right modules over a separable algebra form a retract of the acting category: the action
`N ⊗ A ⟶ N` of a module has a section that is a morphism of right modules, natural in `N` and
compatible with tensoring on the left. -/
theorem nonempty_leftModuleRetract_rightMod (hA : IsSeparableAlgebra A) :
    Nonempty (LeftModuleRetract D (RightMod A)) := by
  obtain ⟨t, ht, hl, hr⟩ := hA
  obtain ⟨s, hs⟩ : ∃ s : ∀ N : RightMod A, N.X ⟶ N.X ⊗ A, ∀ N, s N =
      (ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ t) ≫ (α_ N.X A A).inv ≫ N.act ▷ A := ⟨_, fun _ => rfl⟩
  have hact : ∀ N : RightMod A, N.act ≫ s N = s N ▷ A ≫ (α_ N.X A A).hom ≫ N.X ◁ μ[A] := by
    intro N
    have hN : N.act ▷ A ≫ N.act = (α_ N.X A A).hom ≫ N.X ◁ μ[A] ≫ N.act := by
      rw [N.act_mul, Iso.hom_inv_id_assoc]
    rw [hs]
    trans N.X ◁ t ≫ (α_ N.X A A).inv ≫ N.act ▷ A
    · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight, hN]
      conv_rhs => rw [← unit_comp_section_mul_left hl]
      monoidal
    · simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange]
      conv_lhs => rw [← unit_comp_section_mul_right hr]
      monoidal
  exact ⟨{
    functor := RightMod.forget A
    leftLinear := forgetLeftLinear
    point := RightMod.regular A
    incl := fun N => ⟨s N, hact N⟩
    retr := fun N => ⟨N.act, by
      change ((α_ N.X A A).hom ≫ N.X ◁ μ[A]) ≫ N.act = N.act ▷ A ≫ N.act
      rw [Category.assoc, N.act_mul, Iso.hom_inv_id_assoc]⟩
    incl_naturality := fun {N N'} f => RightMod.hom_ext (by
      change f.1 ≫ s N' = s N ≫ f.1 ▷ A
      rw [hs, hs, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← f.2, comp_whiskerRight]
      simp only [Category.assoc])
    retr_naturality := fun {N N'} f => RightMod.hom_ext f.2.symm
    incl_retr := fun N => RightMod.hom_ext (by
      change s N ≫ N.act = 𝟙 N.X
      rw [hs]
      simp only [Category.assoc]
      rw [← N.act_mul, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ht,
        Category.comp_id, N.act_one, Iso.inv_hom_id])
    incl_linear := fun x N => RightMod.hom_ext (by
      change s (x ⊙ₗ N) ≫ 𝟙 (x ⊗ N.X) ▷ A ≫ (α_ x N.X A).hom = x ◁ s N
      rw [hs, hs]
      change ((ρ_ (x ⊗ N.X)).inv ≫ (x ⊗ N.X) ◁ (η[A] ≫ t) ≫ (α_ (x ⊗ N.X) A A).inv ≫
        ((α_ x N.X A).hom ≫ x ◁ N.act) ▷ A) ≫ 𝟙 (x ⊗ N.X) ▷ A ≫ (α_ x N.X A).hom = _
      monoidal)
    retr_linear := fun x N => RightMod.hom_ext (by
      change 𝟙 (x ⊗ N.X) ▷ A ≫ (α_ x N.X A).hom ≫ x ◁ N.act = (α_ x N.X A).hom ≫ x ◁ N.act
      rw [id_whiskerRight, Category.id_comp]) }⟩

end Retract

section Main

open FinTensorCat

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

attribute [local instance] Mod.rightAction

/-- A finite semisimple tensor category `C` over a perfect field is separable when, as a module
category over `C ⊠ Cᵐᵒᵖ`, it is a retract of `C ⊠ Cᵐᵒᵖ`. -/
theorem isSeparable_of_leftModuleRetract [PerfectField k] (hC : IsSemisimple C.carrier)
    (P : Product C C.mop E) (R : LeftModuleRetract E.carrier P.evaluation.carrier) :
    IsSeparable k C.carrier := by
  have hev : IsSemisimple P.evaluation.carrier := hC
  have hm : IsMultifusion k C.carrier :=
    { C.isFiniteAbelian, hC with
      rigid := C.rigid
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  have hfull := EvaluationCenter.full_centerLift_comp_actCenter P
  have hfaith := EvaluationCenter.faithful_centerLift_comp_actCenter P
  refine hm.isSeparable_of_regular_center fun φ => ?_
  obtain ⟨ξ, hξ⟩ := FinBimodCat.exists_comp_comp_eq_of_leftModuleRetract R
    ((P.centerLift ⋙ P.evaluation.actCenter).map φ)
  exact ⟨(P.centerLift ⋙ P.evaluation.actCenter).preimage ξ,
    (P.centerLift ⋙ P.evaluation.actCenter).map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, hξ])⟩

/-- **Separability of a finite semisimple tensor category `C` over a perfect field is separability
of the bimodule category `C`** from `C ⊠ Cᵐᵒᵖ` to vector spaces: the Drinfeld centre of `C` is
semisimple exactly when `C` is, as a left module category over `C ⊠ Cᵐᵒᵖ`, the category of right
modules over a separable algebra of `C ⊠ Cᵐᵒᵖ` and, as a right module category over `Vect`, the
category of left modules over a separable algebra of `Vect`. -/
theorem isSeparable_iff_evaluation [PerfectField k] (hC : IsSemisimple C.carrier)
    (P : Product C C.mop E) :
    IsSeparable k C.carrier ↔
      (∃ A : Mon E.carrier, IsSeparableAlgebra A.X ∧
          IsModuleEquivalent k E.carrier P.evaluation.carrier (RightMod A.X)) ∧
        ∃ B : Mon (vect k).carrier, IsSeparableAlgebra B.X ∧
          IsRightModuleEquivalent k (vect k).carrier P.evaluation.carrier
            (Mod (vect k).carrier B.X) := by
  have hev : IsSemisimple P.evaluation.carrier := hC
  refine ⟨fun h => ⟨exists_isSeparableAlgebra_isModuleEquivalent
    (P.isSeparable h (isSeparable_mop C h)) P.evaluation.leftAction_bilinear,
    exists_isSeparableAlgebra_leftMod isSeparable_vect P.evaluation.rightAction_bilinear⟩, ?_⟩
  rintro ⟨⟨A, hA, F, hF, -, -, heq⟩, -⟩
  obtain ⟨R⟩ := nonempty_leftModuleRetract_rightMod hA
  let _ : F.asEquivalence.functor.LeftLinear E.carrier := hF
  exact isSeparable_of_leftModuleRetract hC P (leftModuleRetractOfEquivalence R F.asEquivalence)

end Main

end FurtherNotions.SeparableBimodule
