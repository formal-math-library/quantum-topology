import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.LanglandsSatake.Pinning.InverseImageDegreeZero
import Canon.Lemmas.LanglandsSatake.Pinning.LogExtensionPullback
import Canon.Lemmas.LanglandsSatake.Pinning.SingleDelta
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The first Chern class under inverse images

Let `f : X ⟶ Y` be a morphism of smooth schemes over a field of characteristic zero, `L` and `L'`
line bundles on `Y` and `X` and `φ : L ⟶ f_* L'` a map that takes frames to frames. Then the first
Chern class of `L` goes to that of `L'` under the derived inverse image, and under the inverse
image of modules when that is exact, through `Lf^* O_Y ≅ O_X`.

## Main definitions

* `LanglandsSatake.derivedInverseImageStructureModuleIso`: `Lf^* O_Y ≅ O_X`.

## Main results

* `LanglandsSatake.map_chernClass_comp`: naturality in the derived category.
* `LanglandsSatake.mapExactFunctor_chernClass_comp`: naturality in `Ext` for exact inverse images.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits TopologicalSpace Opposite
  DerivedGeometry ClassicalLanglands LanglandsStatement DerivedCategory

namespace LanglandsSatake

section Generic

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {O N O₀ N₀ : C}

/-- Two composable classes transported along a map of the middle and an isomorphism of the ends. -/
theorem ext_comp_comp_iso (i : O₀ ≅ O) {θ : N ⟶ N₀} {a : Ext O N 1} {b : Ext N O 1}
    {a₀ : Ext O₀ N₀ 1} {b₀ : Ext N₀ O₀ 1}
    (ea : a.comp (Ext.mk₀ θ) (add_zero 1) = (Ext.mk₀ i.inv).comp a₀ (zero_add 1))
    (eb : b.comp (Ext.mk₀ i.inv) (add_zero 1) = (Ext.mk₀ θ).comp b₀ (zero_add 1)) :
    (a₀.comp b₀ (rfl : 1 + 1 = 2)).comp (Ext.mk₀ i.hom) (add_zero 2) =
      (Ext.mk₀ i.hom).comp (a.comp b rfl) (zero_add 2) := by
  have key : (a.comp b rfl).comp (Ext.mk₀ i.inv) (add_zero 2) =
      (Ext.mk₀ i.inv).comp (a₀.comp b₀ rfl) (zero_add 2) := by
    rw [Ext.comp_assoc _ _ _ (rfl : 1 + 1 = 2) (add_zero 1) (by lia), eb,
      ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by lia), ea,
      Ext.comp_assoc _ _ _ (zero_add 1) rfl (by lia)]
  calc (a₀.comp b₀ (rfl : 1 + 1 = 2)).comp (Ext.mk₀ i.hom) (add_zero 2)
      = ((Ext.mk₀ i.hom).comp ((Ext.mk₀ i.inv).comp (a₀.comp b₀ rfl) (zero_add 2))
          (zero_add 2)).comp (Ext.mk₀ i.hom) (add_zero 2) := by
        rw [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
    _ = _ := by
        rw [← key, Ext.comp_assoc _ _ _ (zero_add 2) (add_zero 2) (by lia),
          Ext.comp_assoc _ _ _ (add_zero 2) (add_zero 0) (by lia), Ext.mk₀_comp_mk₀,
          Iso.inv_hom_id, Ext.comp_mk₀_id]

variable [HasDerivedCategory.{w'} C]

/-- A class followed by a map, in the derived category. -/
theorem ext_comp_mk₀_hom {X Y Z : C} {n : ℕ} (α : Ext X Y n) (g : Y ⟶ Z) :
    (α.comp (Ext.mk₀ g) (add_zero n)).hom = α.hom ≫ ((singleFunctor C 0).map g)⟦(n : ℤ)⟧' := by
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]

/-- A map followed by a class, in the derived category. -/
theorem ext_mk₀_comp_hom {X Y Z : C} {n : ℕ} (g : X ⟶ Y) (α : Ext Y Z n) :
    ((Ext.mk₀ g).comp α (zero_add n)).hom = (singleFunctor C 0).map g ≫ α.hom := by
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

end Generic

/-- Squares with shifted maps compose. -/
theorem map_comp_comm {C D M : Type*} [Category* C] [Category* D] [AddMonoid M] [HasShift C M]
    [HasShift D M] (L : C ⥤ D) [L.CommShift M] {A₀ A₁ A₂ : C} {B₀ B₁ B₂ : D} {m n p : M}
    {a : ShiftedHom A₀ A₁ m} {b : ShiftedHom A₁ A₂ n} {a' : ShiftedHom B₀ B₁ m}
    {b' : ShiftedHom B₁ B₂ n} {t₀ : L.obj A₀ ⟶ B₀} {t₁ : L.obj A₁ ⟶ B₁} {t₂ : L.obj A₂ ⟶ B₂}
    (ea : ShiftedHom.map a L ≫ t₁⟦m⟧' = t₀ ≫ a') (eb : ShiftedHom.map b L ≫ t₂⟦n⟧' = t₁ ≫ b')
    (h : n + m = p) :
    ShiftedHom.map (a.comp b h) L ≫ t₂⟦p⟧' = t₀ ≫ a'.comp b' h := by
  rw [ShiftedHom.map_comp, ← ShiftedHom.comp_mk₀ _ (0 : M) rfl t₂,
    ShiftedHom.comp_assoc _ _ _ h (zero_add n) (by rw [zero_add, h]), ShiftedHom.comp_mk₀, eb,
    ← ShiftedHom.mk₀_comp (0 : M) rfl t₁,
    ← ShiftedHom.comp_assoc _ _ _ (zero_add m) (add_zero n) (by rw [add_zero, h]),
    ShiftedHom.comp_mk₀, ea, ← ShiftedHom.mk₀_comp (0 : M) rfl t₀,
    ShiftedHom.comp_assoc _ _ _ (add_zero m) h (by rw [add_zero, h]), ShiftedHom.mk₀_comp]

/-- A triangulated functor with a map to a functor of modules in degree zero takes the product of
the classes of two short exact sequences to that of their images. -/
theorem map_extClass_comp_extClass {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [HasExt.{w} A] [HasExt.{w'} B] [HasDerivedCategory A] [HasDerivedCategory B]
    (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ] [L.IsTriangulated]
    (F : A ⥤ B) [F.PreservesZeroMorphisms]
    (τ : singleFunctor A 0 ⋙ L ⟶ F ⋙ singleFunctor B 0)
    [∀ M, (L.obj ((singleFunctor A 0).obj M)).IsLE 0] {Z N U O E : A} {i : N ⟶ U} {p : U ⟶ O}
    {j : Z ⟶ E} {q : E ⟶ N} {hip : i ≫ p = 0} {hjq : j ≫ q = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (hT : (ShortComplex.mk j q hjq).ShortExact)
    (hS' : ((ShortComplex.mk i p hip).map F).ShortExact)
    (hT' : ((ShortComplex.mk j q hjq).map F).ShortExact) :
    ShiftedHom.map (Ext.comp hS.extClass hT.extClass (rfl : 1 + 1 = 2)).hom L ≫
        (τ.app Z)⟦((2 : ℕ) : ℤ)⟧' =
      τ.app O ≫ (Ext.comp hS'.extClass hT'.extClass (rfl : 1 + 1 = 2)).hom := by
  refine (congrArg (fun z => ShiftedHom.map z L ≫ _)
    (Ext.comp_hom hS.extClass hT.extClass rfl)).trans (Eq.trans ?_
      (congrArg (τ.app O ≫ ·) (Ext.comp_hom hS'.extClass hT'.extClass rfl)).symm)
  exact map_comp_comm L (t₁ := τ.app N)
    ((congrArg (fun z => ShiftedHom.map z L ≫ _) hS.extClass_hom).trans
      ((map_singleδ_comp L F τ hS hS').trans (congrArg (τ.app O ≫ ·) hS'.extClass_hom.symm)))
    ((congrArg (fun z => ShiftedHom.map z L ≫ _) hT.extClass_hom).trans
      ((map_singleδ_comp L F τ hT hT').trans (congrArg (τ.app N ≫ ·) hT'.extClass_hom.symm))) _

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth X.hom] [Smooth Y.hom] {L : Y.left.Modules} {L' : X.left.Modules} (hL : HasFrames L)
  (hL' : HasFrames L') (φ : L ⟶ (Scheme.Modules.pushforward f.left).obj L')
  (hφ : ∀ (U : Y.left.Opens) (e : Γ(L, U)), IsFrame L e →
    IsFrame L' (V := f.left ⁻¹ᵁ U) (φ.app U e))

set_option synthInstance.maxHeartbeats 400000

include hφ in
/-- The two extensions of `L` under inverse image in degree zero give the class of `L'`. -/
theorem map_extClass_comp_transferPullbackEval :
    (((shortExact_map_augmentationSequence f).extClass).comp
        (shortExact_map_logSequence f hL).extClass rfl).comp
          (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero 2) =
      (Ext.mk₀ (transferPullbackEvalIso f).hom).comp (chernClass X L' hL') (zero_add 2) := by
  obtain ⟨G, h₁, h₂⟩ := exists_logSequence_hom f φ hL hL' hφ
  let ψ : logSequence X L' ⟶ (logSequence Y L).map (transferBimodule f).sheafTensorOnSheaves :=
    ShortComplex.homMk (transferPullbackEvalIso f).inv G (augmentationPullback f) h₁.symm h₂
  exact ext_comp_comp_iso (transferPullbackEvalIso f)
    (ShortComplex.ShortExact.extClass_naturality (augmentationSequence_shortExact X)
      (shortExact_map_augmentationSequence f) (augmentationPullbackHom f))
    (ShortComplex.ShortExact.extClass_naturality (logSequence_shortExact X L' hL')
      (shortExact_map_logSequence f hL) ψ)

include hφ in
/-- **The first Chern class is natural for exact inverse images of modules.** -/
theorem mapExactFunctor_chernClass_comp
    [PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves]
    [PreservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves] :
    ((chernClass Y L hL).mapExactFunctor (transferBimodule f).sheafTensorOnSheaves).comp
        (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero 2) =
      (Ext.mk₀ (transferPullbackEvalIso f).hom).comp (chernClass X L' hL') (zero_add 2) := by
  refine Eq.trans ?_ (map_extClass_comp_transferPullbackEval f hL hL' φ hφ)
  refine congrArg (fun z => Ext.comp z (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero 2)) ?_
  exact (Ext.mapExactFunctor_comp _ (augmentationSequence_shortExact Y).extClass
      (logSequence_shortExact Y L hL).extClass rfl).trans
    (congrArg₂ (fun a b => Ext.comp a b rfl)
      (Ext.mapExactFunctor_extClass _ (augmentationSequence_shortExact Y))
      (Ext.mapExactFunctor_extClass _ (logSequence_shortExact Y L hL)))

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [Smooth X.hom] in
/-- The derived inverse image of the functions is the functions. -/
def derivedInverseImageStructureModuleIso :
    (derivedInverseImage f).obj ((singleFunctor _ 0).obj (structureModule Y)) ≅
      (singleFunctor _ 0).obj (structureModule X) :=
  @asIso _ _ _ _ ((inverseImageToDegreeZero f).app (structureModule Y))
      (isIso_inverseImageToDegreeZero_structureModule f) ≪≫
    (singleFunctor _ 0).mapIso (transferPullbackEvalIso f)

include hφ in
/-- **The first Chern class is natural for derived inverse images.** -/
theorem map_chernClass_comp :
    ShiftedHom.map (chernClass Y L hL).hom (derivedInverseImage f) ≫
        (derivedInverseImageStructureModuleIso f).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso f).hom ≫ (chernClass X L' hL').hom := by
  have : ((transferBimodule f).sheafTensorOnSheaves).IsLeftAdjoint :=
    (transferBimodule f).sheafTensorAdjunction.isLeftAdjoint
  let τ := inverseImageToDegreeZero f
  have h₂ := map_extClass_comp_extClass (derivedInverseImage f)
    (transferBimodule f).sheafTensorOnSheaves τ (augmentationSequence_shortExact Y)
    (logSequence_shortExact Y L hL) (shortExact_map_augmentationSequence f)
    (shortExact_map_logSequence f hL)
  have ee := (ext_comp_mk₀_hom _ (transferPullbackEvalIso f).hom).symm.trans
    ((congrArg Ext.hom (map_extClass_comp_transferPullbackEval f hL hL' φ hφ)).trans
      (ext_mk₀_comp_hom _ (chernClass X L' hL')))
  change _ ≫ (τ.app (structureModule Y) ≫ (singleFunctor _ 0).map
    (transferPullbackEvalIso f).hom)⟦((2 : ℕ) : ℤ)⟧' = (τ.app (structureModule Y) ≫
      (singleFunctor _ 0).map (transferPullbackEvalIso f).hom) ≫ _
  rw [Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ee).trans (Category.assoc _ _ _).symm)

end LanglandsSatake
