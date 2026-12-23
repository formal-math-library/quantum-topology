/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ProductFactorFibre
import Canon.Lemmas.LanglandsSatake.Fibre.BottomBijective
import Canon.Lemmas.LanglandsSatake.Fibre.SwapUnits
import Canon.Lemmas.LanglandsSatake.Fibre.WeightPairDetection

/-!
# Readings at the origin as classes of a level

The fibre at the origin of the module of the product reads a family of classes as classes of a
window of level zero. Through the inverse of the lattice of a graph these are the classes of the
level, and the same family is read along the projection of the product with the line as these,
with a class of the source whose Gysin maps are injective at the functions of each dimension.

## Main results

* `LanglandsSatake.gysinClass_transport`: Gysin maps transported along an equivalence.
* `LanglandsSatake.exists_originReading`: the reading at the level.
* `LanglandsSatake.injective_gysinClass_fst_inverseLattice_structureModuleOfDim`: the injectivity
  it asks, at the origin of the line.
-/

noncomputable section

universe w w₁ w₂ u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped Polynomial
open Polynomial (X C)

namespace LanglandsSatake

/-- Following by an isomorphism is injective on classes. -/
theorem injective_comp_mk₀_of_isIso {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {O A B : C}
    {n : ℕ} (f : A ⟶ B) [IsIso f] :
    Function.Injective fun x : Ext O A n => x.comp (Ext.mk₀ f) (add_zero n) :=
  Function.LeftInverse.injective (g := fun y => y.comp (Ext.mk₀ (inv f)) (add_zero n))
    fun x => by simp

/-- **Gysin maps transported along an equivalence of the fibre.** -/
theorem gysinClass_transport {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    [EnoughInjectives C]
    {C' : Type*} [Category C'] [Abelian C'] [HasExt.{w₁} C'] [EnoughInjectives C'] {D : Type*}
    [Category D] [Abelian D] [HasExt.{w₂} D] (J : C ⥤ D) [J.Additive] [PreservesFiniteLimits J]
    [PreservesFiniteColimits J] (J' : C' ⥤ D) [J'.Additive] [PreservesFiniteLimits J']
    [PreservesFiniteColimits J'] (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : C' ⥤ C) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : J ≅ F ⋙ J') (ε : G ⋙ F ≅ 𝟭 C') {Z : C} {A B : C'} {N : C}
    (κ : Z ⟶ G.obj A) (θ : G.obj B ≅ N) {O : D} {c n m : ℕ} (γ : Ext O (J.obj Z) c)
    (h : c + n = m) (w : Ext A B n) :
    gysinClass J' (γ.comp (Ext.mk₀ (e.hom.app Z ≫ J'.map (F.map κ ≫ ε.hom.app A))) (add_zero c))
        h w =
      (gysinClass J γ h ((Ext.mk₀ κ).comp
        ((w.mapExactFunctor G).comp (Ext.mk₀ θ.hom) (add_zero n)) (zero_add n))).comp
          (Ext.mk₀ (e.hom.app N ≫ J'.map (F.map θ.inv ≫ ε.hom.app B))) (add_zero m) := by
  have := comp_preservesFiniteLimits F J'
  have := comp_preservesFiniteColimits F J'
  have := comp_preservesFiniteLimits G F
  have := comp_preservesFiniteColimits G F
  let z := (Ext.mk₀ κ).comp ((w.mapExactFunctor G).comp (Ext.mk₀ θ.hom) (add_zero n)) (zero_add n)
  have h₁ : (z.mapExactFunctor F).comp (Ext.mk₀ (F.map θ.inv ≫ ε.hom.app B)) (add_zero n) =
      (Ext.mk₀ (F.map κ ≫ ε.hom.app A)).comp w (zero_add n) := by
    have hn := ExtExternal.mapExactFunctor_naturality ε.hom w
    rw [ExtAction.mapExactFunctor_comp_functor, mapExactFunctor_id_of_enoughInjectives] at hn
    simp only [z, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_second_deg_zero,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← F.map_comp_assoc, θ.hom_inv_id, F.map_id]
    erw [Category.id_comp, hn, Ext.mk₀_comp_mk₀_assoc]
  have h₂ := ExtExternal.mapExactFunctor_naturality e.hom z
  rw [ExtAction.mapExactFunctor_comp_functor] at h₂
  change _ = (γ.comp (z.mapExactFunctor J) h).comp _ _
  have h₃ : (z.mapExactFunctor J).comp
      (Ext.mk₀ (e.hom.app N ≫ J'.map (F.map θ.inv ≫ ε.hom.app B))) (add_zero n) =
      (Ext.mk₀ (e.hom.app Z ≫ J'.map (F.map κ ≫ ε.hom.app A))).comp (w.mapExactFunctor J')
        (zero_add n) := by
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, h₂,
      Ext.comp_assoc_of_third_deg_zero, ← Ext.mk₀_comp_mk₀_assoc]
    refine congrArg (fun y => (Ext.mk₀ (e.hom.app Z)).comp y (zero_add n)) ?_
    erw [← Ext.mapExactFunctor_mk₀ J' (F.map θ.inv ≫ ε.hom.app B), ← Ext.mapExactFunctor_comp, h₁,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero, h₃, gysinClass, Ext.comp_assoc_of_second_deg_zero]

section Generic

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {C' : Type*} [Category C'] [Abelian C'] [HasExt.{w₁} C'] [EnoughInjectives C'] {D : Type*}
  [Category D] [Abelian D] [HasExt.{w₂} D] (J : C ⥤ D) [J.Additive] [PreservesFiniteLimits J]
  [PreservesFiniteColimits J] (J' : C' ⥤ D) [J'.Additive] [PreservesFiniteLimits J']
  [PreservesFiniteColimits J'] (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] (G : C' ⥤ C) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] (e : J ≅ F ⋙ J') (ε : G ⋙ F ≅ 𝟭 C') {Z : C} {A : C'}
  (κ : Z ⟶ G.obj A) {O : D} {c : ℕ} (γ : Ext O (J.obj Z) c)

/-- The transported Gysin map is injective where the Gysin map of the image is. -/
theorem injective_gysinClass_transport [G.IsEquivalence] [IsIso κ] {B : C'} {n m : ℕ}
    (h : c + n = m) (hJ : Function.Injective (gysinClass J γ (N := G.obj B) h)) :
    Function.Injective (gysinClass J'
      (γ.comp (Ext.mk₀ (e.hom.app Z ≫ J'.map (F.map κ ≫ ε.hom.app A))) (add_zero c))
        (N := B) h) := fun w w' hw => by
  rw [gysinClass_transport J J' F G e ε κ (Iso.refl _) γ h w,
    gysinClass_transport J J' F G e ε κ (Iso.refl _) γ h w'] at hw
  exact (bijective_comp_mapExactFunctor G κ (Iso.refl (G.obj B)).hom n).1
    (hJ (injective_comp_mk₀_of_isIso _ hw))

/-- The reading transported. -/
theorem gysinClass_transport_of_reading {B : C'} {N : C} (θ : G.obj B ≅ N) {L K K' : D} {n m : ℕ}
    (h : c + n = m) (w : Ext A B n) {z : Ext Z N n}
    (hz : z = (Ext.mk₀ κ).comp ((w.mapExactFunctor G).comp (Ext.mk₀ θ.hom) (add_zero n))
      (zero_add n)) (ξ : Ext O L n) (l : Ext L K c) (π : K ⟶ K') (θ₁ : K' ⟶ J.obj N)
    (hm : n + c = m)
    (hξ : gysinClass J γ h z =
      ξ.comp ((l.comp (Ext.mk₀ π) (add_zero c)).comp (Ext.mk₀ θ₁) (add_zero c)) hm) :
    gysinClass J' (γ.comp (Ext.mk₀ (e.hom.app Z ≫ J'.map (F.map κ ≫ ε.hom.app A))) (add_zero c))
        h w =
      ξ.comp (l.comp (Ext.mk₀ (π ≫ θ₁ ≫ e.hom.app N ≫ J'.map (F.map θ.inv ≫ ε.hom.app B)))
        (add_zero c)) hm := by
  rw [gysinClass_transport J J' F G e ε κ θ γ h w, ← hz, hξ]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc]

include e ε κ γ in
/-- The transported class and reading. -/
theorem exists_reading_transport [G.IsEquivalence] [IsIso κ] {B : C'} {N : C} (θ : G.obj B ≅ N)
    {L K K' : D} (l : Ext L K c) (π : K ⟶ K') (θ₁ : K' ⟶ J.obj N) (cls : Ext L K' c)
    (hcls : cls = l.comp (Ext.mk₀ π) (add_zero c)) :
    ∃ γ₀ : Ext O (J'.obj A) c,
      (∀ (B₁ : C') (r : ℕ),
        Function.Injective (gysinClass J γ (N := G.obj B₁) (rfl : c + r = c + r)) →
        Function.Injective (gysinClass J' γ₀ (N := B₁) (rfl : c + r = c + r))) ∧
      ∃ δ : K ⟶ J'.obj B, ∀ (n : ℕ) (w : Ext A B n) (z : Ext Z N n) (ξ : Ext O L n),
        z = (Ext.mk₀ κ).comp ((w.mapExactFunctor G).comp (Ext.mk₀ θ.hom) (add_zero n))
          (zero_add n) →
        gysinClass J γ (add_comm c n) z = ξ.comp (cls.comp (Ext.mk₀ θ₁) (add_zero c)) rfl →
        gysinClass J' γ₀ (add_comm c n) w = ξ.comp (l.comp (Ext.mk₀ δ) (add_zero c)) rfl := by
  subst hcls
  exact ⟨γ.comp (Ext.mk₀ (e.hom.app Z ≫ J'.map (F.map κ ≫ ε.hom.app A))) (add_zero c),
    fun B₁ r hr => injective_gysinClass_transport J J' F G e ε κ γ rfl hr,
    π ≫ θ₁ ≫ e.hom.app N ≫ J'.map (F.map θ.inv ≫ ε.hom.app B), fun n w z ξ hz hξ =>
      gysinClass_transport_of_reading J J' F G e ε κ γ θ (add_comm c n) w hz ξ l π θ₁ rfl hξ⟩

end Generic

attribute [local instance] SheafOfModules.hasExt

section Varieties

variable {k : Type u} [Field k] [CharZero k] {T W V : Over (Spec (CommRingCat.of k))}
  [Smooth T.hom] [Smooth W.hom] [Smooth V.hom] (p : T ⟶ W) (s : Γ(T.left, ⊤)) (g : V ⟶ W)
  [IsIso g.left] (q : W ⟶ V) (hqg : q ≫ g = 𝟙 W)
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  [PreservesFiniteLimits (modulePullback q)] [PreservesFiniteColimits (modulePullback q)]
  [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)] [(sliceImage (p ≫ q) s).Additive]
  [PreservesFiniteLimits (sliceImage (p ≫ q) s)] [PreservesFiniteColimits (sliceImage (p ≫ q) s)]
  (κ : structureModule V ⟶ (modulePullback g).obj (structureModule W)) [IsIso κ]

include hqg κ in
set_option maxHeartbeats 1000000 in
-- the composite slices are compared by unfolding
/-- **A reading along a projection followed by an isomorphism is one along the projection.** -/
theorem exists_reading_comp_inverse {M : SheafOfModules.{u} (differentialOperatorSheaf W)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf V)} (θM : (modulePullback g).obj M ≅ N)
    {L : SheafOfModules.{u} (differentialOperatorSheaf T)}
    (θ₁ : (cutTarget s).obj L ⟶ (sliceImage (p ≫ q) s).obj N) :
    ∃ γ₀ : Ext (structureModule T) ((sliceImage p s).obj (structureModule W)) 1,
      (∀ (N₁ : SheafOfModules.{u} (differentialOperatorSheaf W)) (r : ℕ),
        Function.Injective (gysinClass (sliceImage (p ≫ q) s) (sliceClass (p ≫ q) s)
          (N := (modulePullback g).obj N₁) (rfl : 1 + r = 1 + r)) →
        Function.Injective (gysinClass (sliceImage p s) γ₀ (N := N₁) (rfl : 1 + r = 1 + r))) ∧
      ∃ ε : (localisation s).obj L ⟶ (sliceImage p s).obj M,
        ∀ (n : ℕ) (w : Ext (structureModule W) M n) (z : Ext (structureModule V) N n)
          (ξ : Ext (structureModule T) L n),
          z = (Ext.mk₀ κ).comp ((w.mapExactFunctor (modulePullback g)).comp (Ext.mk₀ θM.hom)
            (add_zero n)) (zero_add n) →
          gysinClass (sliceImage (p ≫ q) s) (sliceClass (p ≫ q) s) (add_comm 1 n) z =
            ξ.comp ((cut s L).comp (Ext.mk₀ θ₁) (add_zero 1)) rfl →
          gysinClass (sliceImage p s) γ₀ (add_comm 1 n) w =
            ξ.comp ((localCut s L).comp (Ext.mk₀ ε) (add_zero 1)) rfl := by
  have := isEquivalence_modulePullback_of_isIso g
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf W)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf V)
  let e : sliceImage (p ≫ q) s ≅ modulePullback q ⋙ sliceImage p s :=
    Functor.isoWhiskerRight (transferPullbackCompareIso p q rfl) _ ≪≫ Functor.associator _ _ _
  let ε₀ : modulePullback g ⋙ modulePullback q ≅ 𝟭 _ :=
    (transferPullbackCompareIso q g hqg).symm ≪≫ sheafTensorTransferIdIso W
  exact exists_reading_transport (sliceImage (p ≫ q) s) (sliceImage p s) (modulePullback q)
    (modulePullback g) e ε₀ κ (sliceClass (p ≫ q) s) θM (localCut s L) ((cutProjection s).app L)
    θ₁ (cut s L) (cut_eq s L)

end Varieties

attribute [local instance] smooth_baseOver smooth_line smooth_graphAmbient smooth_latticeAmbient
  isProper_latticeAmbient smooth_latticeAmbient_baseOver

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {b : ℕ}

section Level

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {B : HopfAlgebra.BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b)
  (κ : structureModule (graphAmbient ρ 0 b) ⟶
    (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k))) [IsIso κ]
  {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] (p : T ⟶ ρ.latticeAmbient b k)
  (s : Γ(T.left, ⊤)) [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)] [(sliceImage (p ≫ inverseLattice ρ b) s).Additive]
  [PreservesFiniteLimits (sliceImage (p ≫ inverseLattice ρ b) s)]
  [PreservesFiniteColimits (sliceImage (p ≫ inverseLattice ρ b) s)]

set_option maxHeartbeats 1000000 in
-- the slices on windows are compared with those of the levels by unfolding
include hγ θ κ in
/-- **A family read at a slice as bottom classes is read there as the classes of the level**, as
at the origin of the line, where the Gysin maps of the slice along the windows are injective. -/
theorem exists_originReading (A : ρ.SatakeCategory B)
    (hA : StableSystem.start ((ρ.IsSatakeSystem B).ι.obj A) ≤ b)
    (hM : supportedModules ρ b (StableSystem.obj A.obj b))
    {L : SheafOfModules.{u} (differentialOperatorSheaf T)}
    (θ₁ : (cutTarget s).obj L ⟶
      (sliceImage (p ≫ inverseLattice ρ b) s).obj (windowObj ρ B A 0 b))
    (hinj : ∀ n r, Function.Injective (gysinClass (sliceImage (p ≫ inverseLattice ρ b) s)
      (sliceClass (p ≫ inverseLattice ρ b) s) (N := (modulePullback (graphLattice ρ 0 b)).obj
        (structureModuleOfDim (ρ.latticeAmbient b k) n)) (rfl : 1 + r = 1 + r))) :
    ∃ γ₀ : Ext (structureModule T)
        ((sliceImage p s).obj (structureModule (ρ.latticeAmbient b k))) 1,
      (∀ n r, Function.Injective (gysinClass (sliceImage p s) γ₀
        (N := structureModuleOfDim (ρ.latticeAmbient b k) n) (rfl : 1 + r = 1 + r))) ∧
      ∃ ε : (localisation s).obj L ⟶ (sliceImage p s).obj (StableSystem.obj A.obj b),
        ∀ (y : (totalPointPushforward (ρ.latticeAmbient b k)).obj
            (StableSystem.obj ((ρ.IsSatakeSystem B).ι.obj A) b)) (n : ℕ)
          (ξ : Ext (structureModule T) L n),
          gysinClass (sliceImage (p ≫ inverseLattice ρ b) s)
              (sliceClass (p ≫ inverseLattice ρ b) s) (add_comm 1 n)
              (bottomClasses ρ θ κ γ hγ A (cohomologyLevel γ A hA y) n) =
            ξ.comp ((cut s L).comp (Ext.mk₀ θ₁) (add_zero 1)) rfl →
          gysinClass (sliceImage p s) γ₀ (add_comm 1 n)
              (levelClasses (k := k) (ρ.latticeAmbient b k) y n) =
            ξ.comp ((localCut s L).comp (Ext.mk₀ ε) (add_zero 1)) rfl := by
  have := isIso_graphLattice_zero ρ b
  have hgi : IsIso (graphLattice ρ 0 b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (graphLattice ρ 0 b)))
  have : IsIso (inverseLattice ρ b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (inv (graphLattice ρ 0 b))))
  have : Smooth (graphLattice ρ 0 b).left := smooth_left_of_isIso _
  have : Smooth (inverseLattice ρ b).left := smooth_left_of_isIso _
  have := preservesFiniteLimits_transferPullback (graphLattice ρ 0 b)
  have := preservesFiniteColimits_transferPullback (graphLattice ρ 0 b)
  have := preservesFiniteLimits_transferPullback (inverseLattice ρ b)
  have := preservesFiniteColimits_transferPullback (inverseLattice ρ b)
  obtain ⟨γ₀, hγ₀, ε, hε⟩ := exists_reading_comp_inverse p s (graphLattice ρ 0 b)
    (inverseLattice ρ b) (IsIso.inv_hom_id _) κ
    ((θ b).app ⟨StableSystem.obj A.obj b, hM⟩) θ₁
  exact ⟨γ₀, fun n r => hγ₀ _ r (hinj n r), ε, fun y n ξ hξ => hε n _ _ ξ
    (congrFun (bottomClasses_cohomologyLevel ρ θ κ γ hγ A hA hM y) n) hξ⟩

end Level

variable [Algebra.Smooth k k[X]] [hl : PreservesFiniteLimits (sliceImage
    ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
    (parameterFunction (ambientVariety ρ b).obj (X : k[X])))]
  [hr : PreservesFiniteColimits (sliceImage
    ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
    (parameterFunction (ambientVariety ρ b).obj (X : k[X])))]
  [ha : (sliceImage
    ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
    (parameterFunction (ambientVariety ρ b).obj (X : k[X]))).Additive]

/-- The Gysin maps of the slice along the windows are injective at the functions of each
dimension, as `exists_originReading` asks at the origin of the line. -/
theorem injective_gysinClass_fst_inverseLattice_structureModuleOfDim (n r : ℕ) :
    Function.Injective (gysinClass (sliceImage
    ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
    (parameterFunction (ambientVariety ρ b).obj (X : k[X])))
      (sliceClass ((prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫
        inverseLattice ρ b) (parameterFunction (ambientVariety ρ b).obj (X : k[X])))
      (N := (modulePullback (graphLattice ρ 0 b)).obj
        (structureModuleOfDim (ρ.latticeAmbient b k) n)) (rfl : 1 + r = 1 + r)) := by
  have := isIso_graphLattice_zero ρ b
  have : Smooth (graphLattice ρ 0 b).left := smooth_left_of_isIso _
  have hhol := isHolonomicDModule_transferPullback (graphLattice ρ 0 b)
    (isHolonomicDModule_structureModuleOfDim (X := ρ.latticeAmbient b k) n)
  have : Smooth (graphVariety ρ 0 b).obj.hom := smooth_graphAmbient ρ 0 b
  have := isIso_inverseLattice ρ b
  let i : ambientVariety ρ b ⟶ graphVariety ρ 0 b := ObjectProperty.homMk (inverseLattice ρ b)
  exact (bijective_gysinClass_of_eq (Y := (graphVariety ρ 0 b).obj) (Y' := graphAmbient ρ 0 b)
    (p := (prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ i.hom)
    (p' := (prod.fst : (ambientVariety ρ b).obj ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b)
    rfl HEq.rfl (parameterFunction (ambientVariety ρ b).obj (X : k[X]))
    (M := (modulePullback (graphLattice ρ 0 b)).obj
      (structureModuleOfDim (ρ.latticeAmbient b k) n)) HEq.rfl r
    fun _ _ _ => bijective_gysinClass_fst_comp (ambientVariety ρ b) i hhol r).1

end LanglandsSatake
