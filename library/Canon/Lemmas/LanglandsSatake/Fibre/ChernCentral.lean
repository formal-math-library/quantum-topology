import Canon.ClassicalLanglands.ChernClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization

/-!
# The Chern class is central among degree-zero classes

An endomorphism of `O_X` is multiplication by a function that commutes with all differential
operators, so it is the value of a natural endomorphism of the identity of D-modules. As the first
Chern class is a product of two classes of short exact sequences, natural transformations commute
with it.

## Main results

* `LanglandsSatake.chernClass_comp_end`: `c_1(L)` commutes with the endomorphisms of `O_X`.
* `LanglandsSatake.chernClass_comp_natTrans`: and with natural transformations to exact functors.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands CategoryTheory.Abelian

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

/-- A natural transformation to an exact functor commutes with the class of a short exact
sequence. -/
theorem extClass_comp_natTrans {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    {F : C ⥤ C} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (θ : 𝟭 C ⟶ F) {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass.comp (Ext.mk₀ (θ.app S.X₁)) (add_zero 1) =
      (Ext.mk₀ (θ.app S.X₃)).comp (hS.extClass.mapExactFunctor F) (zero_add 1) := by
  rw [Ext.mapExactFunctor_extClass]
  exact ShortComplex.ShortExact.extClass_naturality hS (hS.map_of_exact F)
    { τ₁ := θ.app S.X₁
      τ₂ := θ.app S.X₂
      τ₃ := θ.app S.X₃
      comm₁₂ := (θ.naturality S.f).symm
      comm₂₃ := (θ.naturality S.g).symm }

/-- Classes of degree one that commute with maps have a composite that commutes with them. -/
theorem comp_comp_mk₀ {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {a : Ext X₁ X₂ 1} {b : Ext X₂ X₃ 1} {a' : Ext Y₁ Y₂ 1} {b' : Ext Y₂ Y₃ 1} {t₁ : X₁ ⟶ Y₁}
    {t₂ : X₂ ⟶ Y₂} {t₃ : X₃ ⟶ Y₃}
    (ha : a.comp (Ext.mk₀ t₂) (add_zero 1) = (Ext.mk₀ t₁).comp a' (zero_add 1))
    (hb : b.comp (Ext.mk₀ t₃) (add_zero 1) = (Ext.mk₀ t₂).comp b' (zero_add 1)) :
    (a.comp b (rfl : 1 + 1 = 2)).comp (Ext.mk₀ t₃) (add_zero 2) =
      (Ext.mk₀ t₁).comp (a'.comp b' (rfl : 1 + 1 = 2)) (zero_add 2) := by
  rw [Ext.comp_assoc_of_third_deg_zero, hb, ← Ext.comp_assoc_of_second_deg_zero, ha,
    Ext.comp_assoc _ _ _ (zero_add 1) (rfl : 1 + 1 = 2) (by omega)]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Every endomorphism of `O_X` is the value of a natural endomorphism of the identity. -/
theorem exists_natTrans_app_structureModule (a : structureModule X ⟶ structureModule X) :
    ∃ θ : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ⟶ 𝟭 _,
      θ.app (structureModule X) = a := by
  let f : ∀ U : X.left.Opens, Γ(X.left, U) := fun U => (a.val.app (op U)).hom (1 : Γ(X.left, U))
  have happ : ∀ (U : X.left.Opens) (s : Γ(X.left, U)),
      ((a.val.app (op U)).hom s : Γ(X.left, U)) = f U * s := fun U s => by
    have h := (a.val.app (op U)).hom.map_smul (mulOn X U s) (1 : Γ(X.left, U))
    change _ = restrictSections X le_rfl s * f U at h
    rw [restrictSections_self, mul_comm] at h
    refine Eq.trans ?_ h
    congr 1
    exact ((mul_one _).trans (restrictSections_self X _ s)).symm
  have hres : ∀ {U V : X.left.Opens} (h : V ≤ U), restrictSections X h (f U) = f V := fun {U V} h =>
    (PresheafOfModules.naturality_apply a.val (homOfLE h).op (1 : Γ(X.left, U))).symm.trans
      (congrArg (fun s => (a.val.app (op V)).hom s) (map_one (restrictSections X h)))
  have hcomm : ∀ (U : X.left.Opens) (P : differentialOperatorsOn X U),
      P * mulOn X U (f U) = mulOn X U (f U) * P := fun U P =>
    Subtype.ext (funext fun T => LinearMap.ext fun (s : Γ(X.left, T.1)) => by
      show P.1 T (restrictSections X T.2 (f U) * s) = restrictSections X T.2 (f U) * P.1 T s
      rw [hres T.2, ← happ, ← happ]
      exact ((a.val.app (op T.1)).hom.map_smul (restrictOperators X T.2 P) s).symm)
  refine ⟨
    { app := fun M => ⟨PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom
            (AddMonoidHom.mk' (fun s : M.val.obj U => HSMul.hSMul
              (α := (differentialOperatorSheaf X).obj.obj U) (mulOn X U.unop (f U.unop)) s)
              (smul_add _))
          naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => by
            refine Eq.trans ?_ (PresheafOfModules.map_smul M.val i _ s).symm
            exact congrArg (fun z => HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj V) z
              ((M.val.map i).hom s)) ((restrictOperators_mulOn i.unop.le (f U.unop)).trans
                (congrArg (mulOn X V.unop) (hres i.unop.le))).symm) }
        fun U (P : (differentialOperatorSheaf X).obj.obj U) (s : M.val.obj U) => by
          let z : (differentialOperatorSheaf X).obj.obj U := mulOn X U.unop (f U.unop)
          show z • (P • s) = P • (z • s)
          rw [smul_smul, smul_smul]
          exact congrArg (· • s) (hcomm U.unop P).symm⟩
      naturality := fun M N φ => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
        ModuleCat.hom_ext (LinearMap.ext fun s =>
          ((φ.val.app U).hom.map_smul (mulOn X U.unop (f U.unop)) s).symm)) },
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun (s : Γ(X.left, U.unop)) => ?_))⟩
  show restrictSections X le_rfl (f U.unop) * s = _
  rw [restrictSections_self, ← happ]

variable [CharZero k] (L : X.left.Modules) (hL : HasFrames L)

/-- The Chern class commutes with a natural transformation to an exact functor. -/
theorem chernClass_comp_natTrans
    {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (θ : 𝟭 _ ⟶ F) :
    (chernClass X L hL).comp (Ext.mk₀ (θ.app (structureModule X))) (add_zero 2) =
      (Ext.mk₀ (θ.app (structureModule X))).comp ((chernClass X L hL).mapExactFunctor F)
        (zero_add 2) :=
  (comp_comp_mk₀ (extClass_comp_natTrans θ (augmentationSequence_shortExact X))
    (extClass_comp_natTrans θ (logSequence_shortExact X L hL))).trans
      (congrArg (fun z => (Ext.mk₀ (θ.app (structureModule X))).comp z (zero_add 2))
        (Ext.mapExactFunctor_comp F _ _ _).symm)

/-- **The Chern class commutes with endomorphisms of `O_X`.** -/
theorem chernClass_comp_end (a : structureModule X ⟶ structureModule X) :
    (chernClass X L hL).comp (Ext.mk₀ a) (add_zero 2) =
      (Ext.mk₀ a).comp (chernClass X L hL) (zero_add 2) := by
  obtain ⟨θ, rfl⟩ := exists_natTrans_app_structureModule a
  have h : ∀ {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}
      (hS : S.ShortExact), hS.extClass.comp (Ext.mk₀ (θ.app S.X₁)) (add_zero 1) =
        (Ext.mk₀ (θ.app S.X₃)).comp hS.extClass (zero_add 1) := fun {S} hS =>
    ShortComplex.ShortExact.extClass_naturality hS hS
      { τ₁ := θ.app S.X₁
        τ₂ := θ.app S.X₂
        τ₃ := θ.app S.X₃
        comm₁₂ := (θ.naturality S.f).symm
        comm₂₃ := (θ.naturality S.g).symm }
  exact comp_comp_mk₀ (h (augmentationSequence_shortExact X))
    (h (logSequence_shortExact X L hL))

end LanglandsSatake

end
