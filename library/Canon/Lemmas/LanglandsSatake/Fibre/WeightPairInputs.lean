/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.Fibre.BottomBijective
import Canon.Lemmas.LanglandsSatake.Fibre.FlagSumDisjoint
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalFamily
import Canon.Lemmas.LanglandsSatake.Fibre.GenericGysin
import Canon.Lemmas.LanglandsSatake.Fibre.PairClassesKunneth
import Canon.Lemmas.LanglandsSatake.Fibre.WeightFamily
import Canon.Lemmas.LanglandsSatake.Semisimple.PointPushforwardExact

/-!
# The fibres of a family of sums read the products of weights

The products of the classes of two Satake modules are all the classes of their product, and a
fundamental family of a closed immersion carries them bijectively to the classes of its image. The
fibres of a family of sums of lattices send the products of two semi-infinite closures off the flag
closures of the other cocharacters of at least the degree of the sum.

## Main results

* `LanglandsSatake.bijective_tensorClasses_levelClasses`
* `LanglandsSatake.disjoint_flagClosure_image_rationalSlice`
* `LanglandsSatake.exists_fundamentalFamily_externalProduct`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison HopfAlgebra
  LanglandsStatement
open scoped TensorProduct DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

section Fundamental

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y T : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth (X ⨯ Y).hom]
  [QuasiCompact (X ⨯ Y).hom] [Smooth T.hom] [QuasiCompact T.hom] (g : X ⨯ Y ⟶ T)
  [IsClosedImmersion g.left] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)]

omit [Smooth Y.hom] [Smooth (X ⨯ Y).hom] [QuasiCompact (X ⨯ Y).hom] [IsClosedImmersion g.left]
  [QuasiCompact T.hom] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] [CharZero k] [IsAlgClosed k] in
/-- The degree of the parts of a family after projections is kept by a map commuting with them. -/
theorem gradedPost_map_mem_degreeClasses {C : Type*} [Category C]
    (F : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf T)) {P Q : C}
    {A : SheafOfModules.{u} (differentialOperatorSheaf T)} {γ : ∀ n, Ext A (F.obj P) n}
    {u : P ⟶ Q} {p : P ⟶ P} {p' : Q ⟶ Q} {d : ℤ}
    (hγ : gradedPost γ (F.map p) ∈ degreeClasses d A (F.obj P)) (h : u ≫ p' = p ≫ u) :
    gradedPost (gradedPost γ (F.map u)) (F.map p') ∈ degreeClasses d A (F.obj Q) := by
  rw [gradedPost_gradedPost, ← Functor.map_comp, h, Functor.map_comp, ← gradedPost_gradedPost,
    mem_degreeClasses_iff, degreeProjection_gradedPost, mem_degreeClasses_iff.1 hγ]

/-- **A fundamental family of a closed immersion of a product, out of the product of the
functions**: composition with it is bijective on families of classes, and its parts over the
dimensions have their degrees. -/
theorem exists_fundamentalFamily_externalProduct :
    ∃ γ : ∀ d, Ext (structureModule T) ((pushforwardDModule g).obj
        (((externalProduct X Y).obj (structureModule X)).obj (structureModule Y))) d,
      (∀ M, Function.Bijective fun x : ∀ i, Ext (((externalProduct X Y).obj
        (structureModule X)).obj (structureModule Y)) M i =>
          gradedComp γ (gradedMap (pushforwardDModule g) x)) ∧
      ∀ m : ℕ, gradedPost γ ((pushforwardDModule g).map ((clopenProjection
          (differentialOperatorSheaf (X ⨯ Y)) (isClosed_dimensionLocus' (X ⨯ Y) m)).app
            (((externalProduct X Y).obj (structureModule X)).obj (structureModule Y)))) ∈
        degreeClasses (-(m : ℤ)) (structureModule T) ((pushforwardDModule g).obj
          (((externalProduct X Y).obj (structureModule X)).obj (structureModule Y))) := by
  obtain ⟨γ, hγ, hdeg⟩ := exists_fundamentalFamily g
  let e := externalProductStructureIso X Y (structureModule X) ≪≫
    transferPullbackEvalIso (prod.fst : X ⨯ Y ⟶ X)
  refine ⟨gradedPost γ ((pushforwardDModule g).map e.inv), fun M => ?_, fun m => ?_⟩
  swap
  · have : CompactSpace (X ⨯ Y).left := (quasiCompact_iff_compactSpace _).1 ‹_›
    have hn := (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
      (isClosed_dimensionLocus' (X ⨯ Y) m)).naturality e.inv
    simp only [Functor.id_map] at hn
    exact gradedPost_map_mem_degreeClasses (pushforwardDModule g) (hdeg m)
      (hn.trans (congrArg (· ≫ e.inv) (clopenProjection_app_structureModule m)))
  have h : (fun x : ∀ i, Ext (((externalProduct X Y).obj (structureModule X)).obj
      (structureModule Y)) M i => gradedComp (gradedPost γ ((pushforwardDModule g).map e.inv))
        (gradedMap (pushforwardDModule g) x)) =
      (fun x => gradedComp γ (gradedMap (pushforwardDModule g) x)) ∘ gradedPreEquiv k e.symm :=
    funext fun x => (gradedPost_gradedComp γ _ _).trans
      (congrArg (gradedComp γ) (gradedMap_gradedPre _ _ _).symm)
  rw [h]
  exact (hγ M).comp (gradedPreEquiv k e.symm).bijective

end Fundamental

section Components

/-- A map onto a direct sum of finite dimension, read in the components, is bijective. -/
theorem bijective_pi_component_comp {k : Type*} [Field k] {E : ℕ → Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module k (E n)] {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (e : V ≃ₗ[k] ⨁ n, E n) :
    Function.Bijective (LinearMap.pi fun n => DirectSum.component k ℕ E n ∘ₗ e.toLinearMap) :=
  have : Module.Finite k (⨁ n, E n) := Module.Finite.equiv e
  Function.Bijective.comp (g := LinearMap.pi fun n => DirectSum.component k ℕ E n)
    (bijective_pi_component_of_finite (k := k) (E := E)) e.bijective

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom]

/-- The classes of a module whose cohomology has finite dimension. -/
theorem bijective_levelClasses (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    [Module.Finite k ((totalPointPushforward X).obj M)] :
    Function.Bijective (levelClasses (k := k) X (M := M)) :=
  bijective_pi_component_comp (classesEquiv X M)

variable [Smooth (X ⨯ Y).hom] {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y)}

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] in
set_option maxHeartbeats 600000 in
-- the instances of the classes of a product are found at the underlying schemes
/-- The products of families of classes on two varieties. -/
theorem bijective_lift_productClasses_of_smoothSeparated (hX : smoothSeparated k X)
    (hY : smoothSeparated k Y) (hA : isQuasicoherentDModule X A)
    (hB : isQuasicoherentDModule Y B) :
    Function.Bijective (TensorProduct.lift (productClasses k (externalProduct X Y)
      (structureModule X) A (structureModule Y) B)) := by
  obtain ⟨V, rfl⟩ : ∃ V : SmoothVariety k, V.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W : SmoothVariety k, W.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  exact bijective_lift_productClasses (X := V) (Y := W) (A := A) (B := B) hA hB

end Components

section Tensor

universe t w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {X X' : C₁} {Y Y' : C₂} {U V : Type*}
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

/-- The products of the values of two bijective maps into classes are bijective. -/
theorem bijective_tensorClasses (f : U →ₗ[k] ∀ n, Ext.{w} X X' n)
    (g : V →ₗ[k] ∀ n, Ext.{w} Y Y' n)
    (h : Function.Bijective (TensorProduct.lift (productClasses.{t, w} k B X X' Y Y')))
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (tensorClasses B f g) :=
  h.comp (TensorProduct.congr (LinearEquiv.ofBijective f hf)
    (LinearEquiv.ofBijective g hg)).bijective

end Tensor

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  {P : BorelTorus k H X} {a b c : ℕ}

include hG in
/-- **The products of the classes of two levels are all the classes of the product.** -/
theorem bijective_tensorClasses_levelClasses
    [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (hA : ρ.IsSatakeModule P a A) (hB : ρ.IsSatakeModule P c B) :
    Function.Bijective (tensorClasses
      (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
      (levelClasses (ρ.latticeAmbient a k) (M := A))
      (levelClasses (ρ.latticeAmbient c k) (M := B))) := by
  have := finite_totalPointPushforward hG P ρ a hA
  have := finite_totalPointPushforward hG P ρ c hB
  exact bijective_tensorClasses _ _ _ (bijective_lift_productClasses_of_smoothSeparated
    (smoothSeparated_latticeAmbient ρ a) (smoothSeparated_latticeAmbient ρ c) hA.1.1.1 hB.1.1.1)
    (bijective_levelClasses A) (bijective_levelClasses B)

variable (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {R : Type u} [CommRing R]
  [Algebra k R] [Algebra.FiniteType k R]
  (C : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hC : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, C j * D = 1)

include hG in
/-- **A fibre of a family of sums misses with the products of two closures the flag closures of
the other cocharacters of at least the degree of the sum.** -/
theorem disjoint_flagClosure_image_rationalSlice (hab : a + c = b) (hrow : ∀ j, IsRowwise (C j))
    (f : R →ₐ[k] k) {l m v : X →+ ℤ} (hne : l + m ≠ v)
    (hdeg : (l + m) P.twoRho ≤ v P.twoRho) :
    Disjoint (flagClosure F b v)
      ((rationalSlice f (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ≫
          familySumAmbient ρ C hC ≫ prod.fst).left ''
        ((prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹'
            ρ.semiInfiniteClosure P a l ∩
          (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹'
            ρ.semiInfiniteClosure P c m)) := by
  refine Set.disjoint_right.2 ?_
  rintro _ ⟨z, ⟨h₁, h₂⟩, rfl⟩
  have hs : rationalSlice f (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ≫ prod.fst = 𝟙 _ :=
    prod.lift_fst _ _
  rw [Over.comp_left, Scheme.Hom.comp_apply]
  exact familySumAmbient_fst_notMem_flagClosure F hG C hC hab hrow hne hdeg _
    (by rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Category.assoc, hs, Category.id_comp])
    (by rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Category.assoc, hs, Category.id_comp])

end LanglandsSatake

end
