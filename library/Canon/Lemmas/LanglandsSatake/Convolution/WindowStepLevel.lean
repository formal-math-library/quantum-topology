/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.NormalisedPointStep
import Canon.Lemmas.LanglandsSatake.Convolution.StepFunctors
import Canon.Lemmas.LanglandsSatake.Convolution.StepPointProducts
import Canon.Lemmas.LanglandsSatake.Fibre.FunctionsAction
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalRaise
import Canon.Lemmas.LanglandsSatake.Fibre.PartRetractionClass
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionProductUnits
import Canon.Lemmas.LanglandsSatake.Fibre.PushforwardClasses

/-!
# The normalised step at one level

At one level the pairs of graphs of the windows `(c, c + 1)` and `(0, c)` carry universal classes
of the product with delta on the left.  One natural isomorphism of that product with the inclusion
of windows makes them, followed by the restriction of the jets to their unit, move a raised class
to the product of one class of the point and the class.

## Main results

* `LanglandsSatake.exists_windowStep_level`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace LanglandsSatake

/-- An identity is a closed immersion. -/
theorem isClosedImmersion_id_left {S : Scheme.{u}} (Z : Over S) :
    IsClosedImmersion (𝟙 Z : Z ⟶ Z).left :=
  inferInstanceAs (IsClosedImmersion (𝟙 Z.left))

section Generic

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {V W : SmoothVariety k}
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  (hV : V.obj = X) (hW : W.obj = Y) (f : X ⟶ Y) [IsClosedImmersion f.left]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

include hV hW in
/-- A direct image along a closed immersion has finitely many endomorphisms with the module. -/
theorem finiteDimensional_hom_pushforward_over (hM : IsHolonomicDModule M)
    [FiniteDimensional k (M ⟶ M)] :
    FiniteDimensional k ((pushforwardDModule f).obj M ⟶ (pushforwardDModule f).obj M) := by
  subst hV hW
  obtain ⟨g, rfl⟩ : ∃ g : V ⟶ W, g.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  have : IsClosedImmersion (toSchemeHom g) := ‹IsClosedImmersion g.hom.left›
  exact finiteDimensional_hom_pushforward g hM

include hV hW in
/-- Direct image along a closed immersion is full on holonomic modules. -/
theorem surjective_map_pushforward_over (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) :
    Function.Surjective fun a : M ⟶ N => (pushforwardDModule f).map a := by
  subst hV hW
  obtain ⟨g, rfl⟩ : ∃ g : V ⟶ W, g.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨inp⟩ := nonempty_holonomicInputs (P := Q)
  have : IsClosedImmersion (toSchemeHom g) := ‹IsClosedImmersion g.hom.left›
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g.hom
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g.hom
  intro a
  obtain ⟨y, hy⟩ := (bijective_mapExactFunctor_pushforward inp g hM hN 0).2 (Ext.mk₀ a)
  obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective M N).2 y
  exact ⟨y, (Ext.mk₀_bijective _ _).1
    ((Ext.mapExactFunctor_mk₀ (pushforwardDModule g.hom) y).symm.trans hy)⟩

end Generic

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod
  smooth_graphAmbient SheafOfModules.hasExt smooth_rationalPoint smooth_graphLattice
  smooth_graphComp comp_preservesFiniteLimits comp_preservesFiniteColimits
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (c : ℕ)

/-- The inclusion of windows, read on the graphs of level zero. -/
abbrev stepPush : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 (c + 1))) :=
  pushforwardDModule (ρ.ambientInclusion c k) ⋙ modulePullback (graphLattice ρ 0 (c + 1))

/-- A module times the functions of the graphs of the windows `(c, c + 1)`. -/
abbrev stepUnitProduct : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)) ⥤
    SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)) :=
  modulePullback (graphLattice ρ 0 c) ⋙
    (externalProduct _ _).obj (structureModule (graphAmbient ρ c (c + 1)))

/-- A module times the delta at the unit of the jets. -/
abbrev stepPointProduct : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)) ⥤
    SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)) :=
  modulePullback (graphLattice ρ 0 c) ⋙ (externalProduct _ _).obj (stepPointModule ρ c)

variable [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))]

omit [IsAlgClosed k] [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] in
/-- On the graphs of level zero the inclusion of windows is a direct image. -/
theorem nonempty_stepPush_iso :
    haveI := isIso_graphLattice_zero ρ (c + 1)
    Nonempty (stepPush ρ c ≅
      pushforwardDModule (ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1)))) := by
  have := isIso_graphLattice_zero ρ (c + 1)
  have := ρ.isClosedImmersion_ambientInclusion c k
  have : IsIso (inv (graphLattice ρ 0 (c + 1))).left := isIso_over_left _
  have : IsClosedImmersion (inv (graphLattice ρ 0 (c + 1))).left := inferInstance
  obtain ⟨i₁⟩ := nonempty_pullback_iso_pushforward_inv (graphLattice ρ 0 (c + 1))
  obtain ⟨c₁⟩ := nonempty_pushforwardDModule_comp_iso (ρ.ambientInclusion c k)
    (inv (graphLattice ρ 0 (c + 1)))
  exact ⟨Functor.isoWhiskerLeft _ i₁ ≪≫ c₁⟩

/-- The retraction classes of the composition of graphs at the section at the unit. -/
theorem exists_stepPushClasses :
    ∃ τ : ∀ M, Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj ((stepPush ρ c).obj M))
        ((pushforwardDModule (stepPoint ρ c)).obj M) (stepDimension ρ c),
      (∀ {M N} (f : M ⟶ N), (Ext.mk₀ ((modulePullback (graphComp ρ 0 c (c + 1))).map
          ((stepPush ρ c).map f))).comp (τ N) (zero_add _) =
        (τ M).comp (Ext.mk₀ ((pushforwardDModule (stepPoint ρ c)).map f)) (add_zero _)) ∧
      (∀ {S : ShortComplex _} (hS : S.ShortExact),
        ((hS.extClass.mapExactFunctor (stepPush ρ c)).mapExactFunctor
            (modulePullback (graphComp ρ 0 c (c + 1)))).comp (τ S.X₁) (add_comm 1 _) =
          ((-1 : ℤ) ^ stepDimension ρ c) •
            (τ S.X₃).comp (hS.extClass.mapExactFunctor (pushforwardDModule (stepPoint ρ c))) rfl) ∧
      (∀ M W, Function.Bijective fun g : W ⟶ (stepPush ρ c).obj M =>
        (Ext.mk₀ ((modulePullback (graphComp ρ 0 c (c + 1))).map g)).comp (τ M) (zero_add _)) ∧
      ∀ O M (m l : ℕ) (hl : m + stepDimension ρ c = l), Function.Bijective
        fun y : Ext O ((stepPush ρ c).obj M) m =>
          (y.mapExactFunctor (modulePullback (graphComp ρ 0 c (c + 1)))).comp (τ M) hl := by
  have := isIso_graphLattice_zero ρ (c + 1)
  let q' := graphLattice ρ 0 (c + 1)
  let G := modulePullback (graphComp ρ 0 c (c + 1))
  let incl := ρ.ambientInclusion c k
  let h' : ρ.latticeAmbient c k ⟶ graphAmbient ρ 0 (c + 1) := incl ≫ inv q'
  have := ρ.isClosedImmersion_ambientInclusion c k
  have : IsIso (inv q').left := isIso_over_left (inv q')
  have hqc : IsClosedImmersion (inv q').left := inferInstance
  have : IsClosedImmersion h'.left :=
    @IsClosedImmersion.comp _ _ _ incl.left (inv q').left ‹_› hqc
  have := isClosedImmersion_stepPoint ρ c
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion h'
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion h'
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient c k))
  refine (nonempty_stepPush_iso ρ c).elim fun e₁ => ?_
  exact exists_pushClasses (transferBimodule (graphComp ρ 0 c (c + 1))).sheafTensorOnSheaves (pushforwardDModule h') (pushforwardDModule (stepPoint ρ c)) e₁
    (exists_retractionClass_of_part (stepPoint ρ c) (graphComp ρ 0 c (c + 1)) h'
      (stepDimension ρ c) (stepPoint_graphComp ρ c) (isClosed_stepPart ρ c)
      (range_stepPoint_subset ρ c) (smoothOfRelativeDimension_stepPart_graphComp ρ c))

omit [IsAlgClosed k] [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] [CharZero k] in
/-- The projection to the lattices of the second window is smooth. -/
theorem smooth_snd_lattice :
    Smooth ((prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _) ≫
      graphLattice ρ 0 c).left := by
  have : Smooth (prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  rw [Over.comp_left]
  exact MorphismProperty.comp_mem _ _ _ this (smooth_graphLattice ρ 0 c)

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] in
/-- The products with the functions are inverse images from the lattices. -/
theorem nonempty_stepUnitProduct_iso :
    Nonempty (stepUnitProduct ρ c ≅ pushforwardDModule (𝟙 (ρ.latticeAmbient c k)) ⋙
      modulePullback ((prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _) ≫
        graphLattice ρ 0 c)) := by
  have : Smooth (prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  have := smooth_snd_lattice ρ c
  obtain ⟨lam, -⟩ := exists_sndProductIso (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)
    (Iso.refl (structureModule (graphAmbient ρ c (c + 1))))
  obtain ⟨i₀⟩ := nonempty_pushforwardDModule_id_iso (ρ.latticeAmbient c k)
  exact ⟨Functor.isoWhiskerLeft _ lam.symm ≪≫ transferPullbackCompIso _ _ ≪≫
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight i₀.symm _⟩

omit [IsAlgClosed k] [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] [CharZero k] in
/-- On the part of the step the projection to the lattices has one relative dimension. -/
theorem smoothOfRelativeDimension_stepPart_snd_lattice :
    SmoothOfRelativeDimension (stepDimension ρ c + stepCodimension ρ c) ((stepPart ρ c).ι ≫
      ((prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _) ≫
        graphLattice ρ 0 c).left) := by
  have := isIso_graphLattice_zero ρ c
  have := smoothOfRelativeDimension_stepPart_snd ρ c
  have hq : SmoothOfRelativeDimension 0 (graphLattice ρ 0 c).left :=
    haveI : IsIso (graphLattice ρ 0 c).left := isIso_over_left _
    inferInstance
  have h := smoothOfRelativeDimension_comp (n := stepDimension ρ c + stepCodimension ρ c)
    (m := 0) ((stepPart ρ c).ι ≫
      (prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _).left)
    (graphLattice ρ 0 c).left
  rw [Category.assoc, Nat.add_zero] at h
  exact h

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] in
/-- The retraction classes of the second projection at the section at the unit. -/
theorem exists_stepUnitClasses :
    ∃ σ : ∀ M, Ext ((stepUnitProduct ρ c).obj M)
        ((pushforwardDModule (stepPoint ρ c)).obj M) (stepDimension ρ c + stepCodimension ρ c),
      (∀ {M N} (f : M ⟶ N), (Ext.mk₀ ((stepUnitProduct ρ c).map f)).comp (σ N) (zero_add _) =
        (σ M).comp (Ext.mk₀ ((pushforwardDModule (stepPoint ρ c)).map f)) (add_zero _)) ∧
      (∀ {S : ShortComplex _} (hS : S.ShortExact),
        (hS.extClass.mapExactFunctor (stepUnitProduct ρ c)).comp (σ S.X₁) (add_comm 1 _) =
          ((-1 : ℤ) ^ (stepDimension ρ c + stepCodimension ρ c)) •
            (σ S.X₃).comp (hS.extClass.mapExactFunctor (pushforwardDModule (stepPoint ρ c))) rfl) ∧
      ∀ M N, Function.Bijective fun g : M ⟶ N =>
        (Ext.mk₀ ((stepUnitProduct ρ c).map g)).comp (σ N) (zero_add _) := by
  have := isIso_graphLattice_zero ρ c
  let V := graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c
  let q := graphLattice ρ 0 c
  let p := (prod.snd : V ⟶ _) ≫ q
  have : Smooth p.left := smooth_snd_lattice ρ c
  have := isClosedImmersion_stepPoint ρ c
  have := isClosedImmersion_id_left (ρ.latticeAmbient c k)
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
    (𝟙 (ρ.latticeAmbient c k))
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion
    (𝟙 (ρ.latticeAmbient c k))
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient c k))
  refine (nonempty_pushforwardDModule_id_iso (ρ.latticeAmbient c k)).elim fun i₀ => ?_
  refine (nonempty_stepUnitProduct_iso ρ c).elim fun e₂ => ?_
  exact exists_unitClasses (transferBimodule p).sheafTensorOnSheaves (pushforwardDModule (𝟙 (ρ.latticeAmbient c k)))
    (pushforwardDModule (stepPoint ρ c)) e₂
    (exists_retractionClass_of_part (stepPoint ρ c) p (𝟙 (ρ.latticeAmbient c k))
      (stepDimension ρ c + stepCodimension ρ c) (stepPoint_snd_lattice ρ c)
      (isClosed_stepPart ρ c) (range_stepPoint_subset ρ c)
      (smoothOfRelativeDimension_stepPart_snd_lattice ρ c))
    ((Functor.FullyFaithful.id _).ofIso i₀.symm)

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] in
/-- An isomorphism of level zero preserves finite dimensional spaces of maps. -/
theorem finiteDimensional_hom_pullback_lattice [CharZero k]
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    [FiniteDimensional k (M ⟶ M)] :
    FiniteDimensional k ((modulePullback (graphLattice ρ 0 c)).obj M ⟶
      (modulePullback (graphLattice ρ 0 c)).obj M) := by
  have := isIso_graphLattice_zero ρ c
  let q' := graphLattice ρ 0 c
  have : IsIso q'.left := isIso_over_left q'
  have := isIso_unit_restrictDModulesAdjunction q' (Scheme.Hom.opensRange_of_isIso _)
  have : (restrictDModules q').IsEquivalence :=
    (restrictDModulesAdjunction q').toEquivalence.isEquivalence_functor
  have : (modulePullback q').IsEquivalence :=
    Functor.isEquivalence_of_iso (sheafTensorTransferIso q').symm
  have := linear_transferPullback q'
  exact Module.Finite.of_surjective ((modulePullback q').mapLinearMap k (X := M) (Y := M))
    (modulePullback q').map_surjective

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] in
include hG in
/-- The product with the lift of delta lives on the part of one codimension. -/
theorem isZeroOn_deltaProductLeft (A : (windowModules ρ P 0 c).FullSubcategory) {n : ℕ}
    (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c) :
    IsZeroOn (deltaProductLeft ρ c A.obj)
      ⟨(codimensionLocus (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c)) n :
          Set (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c).left)ᶜ,
        (isClosed_codimensionLocus (graphComp ρ 0 c (c + 1))
          (jetsDimension k H (2 * c)) n).isOpen_compl⟩ := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * c)) := JetAlgebra.smooth k H (2 * c)
  have := (smoothSeparated_familySource ρ (JetAlgebra k H (2 * c)) c).1
  have := quasiCompact_graphAmbient ρ c (c + 1)
  have := quasiCompact_graphAmbient ρ 0 c
  obtain ⟨eL⟩ := nonempty_deltaProductLeft_iso hG P ρ c A.property
  have := isClosedImmersion_jetsWindowMap_pair ρ c
  have hn' : n = stepDimension ρ c - jetsDimension k H (2 * c) := by omega
  exact IsZeroOn.of_iso eL.symm fun U hU => isZeroOn_pushforwardDModule_compl_range _ _ U
    (hU.trans fun y hy hy' => hy (hn' ▸ stepPart_le_codimensionLocus ρ c (by
      obtain ⟨z, rfl⟩ := hy'
      exact range_jetsGraphPair_subset_stepPart ρ c ⟨_, rfl⟩)))

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] in
include hG in
/-- Every class in the degree of the step comes from the universal one. -/
theorem surjective_step_universal
    (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (A : (windowModules ρ P 0 c).FullSubcategory)
    (ψ : ∀ n : ℕ, Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A))) (deltaProductLeft ρ c A.obj) n)
    (huniv : ∀ Z, Set.BijOn
      (fun f : Z ⟶ T.obj A => gradedPre ((modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) ψ)
      Set.univ (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z) (deltaProductLeft ρ c A.obj) : Set _))
    (l₁ : (windowModules ρ P 0 (c + 1)).ι ⋙ graphLift ρ 0 (c + 1) ≅
      (windowModules ρ P 0 (c + 1)).ι ⋙ modulePullback (graphLattice ρ 0 (c + 1)))
    {n : ℕ} (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c) :
    Function.Surjective fun g : (stepPush ρ c).obj A.obj ⟶
        (moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A) =>
      (Ext.mk₀ ((modulePullback (graphComp ρ 0 c (c + 1))).map g)).comp (ψ n) (zero_add n) := by
  classical
  intro x
  let G := modulePullback (graphComp ρ 0 c (c + 1))
  let Z : (windowModules ρ P 0 (c + 1)).FullSubcategory :=
    ⟨_, windowModules_pushforward hG P ρ c A.property⟩
  let l := l₁.app Z
  let Y : ∀ i, Ext (G.obj ((moduleWindowLift ρ P 0 (c + 1)).obj Z))
      (deltaProductLeft ρ c A.obj) i :=
    Pi.single n ((Ext.mk₀ (G.map l.hom)).comp x (zero_add n))
  have hY : Y ∈ codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
      ((moduleWindowLift ρ P 0 (c + 1)).obj Z) (deltaProductLeft ρ c A.obj) :=
    (mem_codimensionClasses_iff_of_isZeroOn n (isZeroOn_deltaProductLeft ρ c hG P A hn)).2
      fun i hi => Pi.single_eq_of_ne hi _
  obtain ⟨v, -, hv⟩ := (huniv Z).surjOn hY
  refine ⟨l.inv ≫ (moduleWindowLift ρ P 0 (c + 1)).map v, ?_⟩
  have hv' := congrFun hv n
  simp only [gradedPre, Y, Pi.single_eq_same] at hv'
  dsimp only
  rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc, hv', Ext.mk₀_comp_mk₀_assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] in
include hG in
/-- Each product is the included module, read on the graphs of level zero. -/
theorem nonempty_step_universal_iso
    (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (A : (windowModules ρ P 0 c).FullSubcategory)
    (ψ : ∀ n : ℕ, Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A))) (deltaProductLeft ρ c A.obj) n)
    (huniv : ∀ Z, Set.BijOn
      (fun f : Z ⟶ T.obj A => gradedPre ((modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) ψ)
      Set.univ (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z) (deltaProductLeft ρ c A.obj) : Set _))
    (l₁ : (windowModules ρ P 0 (c + 1)).ι ⋙ graphLift ρ 0 (c + 1) ≅
      (windowModules ρ P 0 (c + 1)).ι ⋙ modulePullback (graphLattice ρ 0 (c + 1))) :
    Nonempty ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A) ≅
      (stepPush ρ c).obj A.obj) := by
  obtain ⟨e⟩ := nonempty_iso_pushforward_of_universal hG P ρ c A.property huniv
  refine ⟨Iso.trans (Y := (modulePullback (graphLattice ρ 0 (c + 1))).obj (T.obj A).obj) ?_ ?_⟩
  · exact l₁.app (T.obj A)
  · exact (modulePullback (graphLattice ρ 0 (c + 1))).mapIso e

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))] in
include hG in
/-- The raised modules have finitely many endomorphisms. -/
theorem finiteDimensional_hom_stepPush (A : (windowModules ρ P 0 c).FullSubcategory) :
    FiniteDimensional k ((stepPush ρ c).obj A.obj ⟶ (stepPush ρ c).obj A.obj) := by
  have := ρ.isClosedImmersion_ambientInclusion c k
  have := finiteDimensional_hom_of_isSatakeModule hG P ρ c A.property.1 A.property.1
  have := finiteDimensional_hom_pushforward_over (V := ambientVariety ρ c)
    (W := ambientVariety ρ (c + 1)) (X := ρ.latticeAmbient c k)
    (Y := ρ.latticeAmbient (c + 1) k) rfl rfl (ρ.ambientInclusion c k) A.property.1.1
  exact finiteDimensional_hom_pullback_lattice ρ (c + 1)
    (M := (pushforwardDModule (ρ.ambientInclusion c k)).obj A.obj)

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (stepPoint ρ c))]
  [PreservesFiniteColimits (pushforwardDModule (stepPoint ρ c))]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- Direct image along the section is full on the windows. -/
theorem surjective_map_pushforward_stepPoint (A B : (windowModules ρ P 0 c).FullSubcategory) :
    Function.Surjective fun f : A.obj ⟶ B.obj => (pushforwardDModule (stepPoint ρ c)).map f := by
  have := isClosedImmersion_stepPoint ρ c
  exact surjective_map_pushforward_over (V := ambientVariety ρ c) (W := stepPairVariety ρ c)
    (X := ρ.latticeAmbient c k) (Y := graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c) rfl rfl
    (stepPoint ρ c) A.property.1.1 B.property.1.1

include hG in
/-- **The normalised step at one level.** -/
theorem exists_windowStep_level
    (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (ψ : ∀ (A : (windowModules ρ P 0 c).FullSubcategory) (n : ℕ),
      Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A))) (((externalProduct _ _).obj (stepDeltaModule ρ c)).obj
          ((moduleWindowLift ρ P 0 c).obj A)) n)
    (huniv : ∀ A Z, Set.BijOn
      (fun f : Z ⟶ T.obj A => gradedPre ((modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) (ψ A))
      Set.univ (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z) (((externalProduct _ _).obj (stepDeltaModule ρ c)).obj
          ((moduleWindowLift ρ P 0 c).obj A)) : Set _))
    {n : ℕ} (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c)
    (hnat : ∀ {A B : (windowModules ρ P 0 c).FullSubcategory} (g : A ⟶ B),
      (Ext.mk₀ ((modulePullback (graphComp ρ 0 c (c + 1))).map
          ((T ⋙ moduleWindowLift ρ P 0 (c + 1)).map g))).comp (ψ B n) (zero_add n) =
        (ψ A n).comp (Ext.mk₀ (((externalProduct _ _).obj (stepDeltaModule ρ c)).map
          ((moduleWindowLift ρ P 0 c).map g))) (add_zero n))
    -- the restriction of the jets to their unit
    (κ : Ext (stepDeltaModule ρ c) (stepPointModule ρ c) (jetsDimension k H (2 * c)))
    (l₀ : moduleWindowLift ρ P 0 c ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c))
    (l₁ : (windowModules ρ P 0 (c + 1)).ι ⋙ graphLift ρ 0 (c + 1) ≅
      (windowModules ρ P 0 (c + 1)).ι ⋙ modulePullback (graphLattice ρ 0 (c + 1)))
    (hlift : ∀ (A : (windowModules ρ P 0 c).FullSubcategory)
      (χ : Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj ((stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)))
        ((stepPointProduct ρ c).obj ((windowModules ρ P 0 c).ι.obj A)) (stepDimension ρ c)),
      ∃ φ : Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj ((stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)))
          (((externalProduct _ _).obj (stepDeltaModule ρ c)).obj
          ((moduleWindowLift ρ P 0 c).obj A)) n,
        φ.comp ((κ.mapExactFunctor
            ((externalProduct _ _).flip.obj ((moduleWindowLift ρ P 0 c).obj A))).comp
          (Ext.mk₀ (((externalProduct _ _).obj (stepPointModule ρ c)).map (l₀.hom.app A)))
            (add_zero _)) hn = χ)
    -- the classes of the point
    (w : Ext (structureModule (graphAmbient ρ c (c + 1))) (stepPointModule ρ c)
      (stepDimension ρ c + stepCodimension ρ c))
    (hcinj : ∀ A : (windowModules ρ P 0 c).FullSubcategory, Function.Injective
      fun f : (windowModules ρ P 0 c).ι.obj A ⟶ (windowModules ρ P 0 c).ι.obj A => (Ext.mk₀ ((stepUnitProduct ρ c).map f)).comp
        (w.mapExactFunctor
          ((externalProduct _ _).flip.obj ((modulePullback (graphLattice ρ 0 c)).obj ((windowModules ρ P 0 c).ι.obj A))))
            (zero_add _))
    (θ : ∀ A : (windowModules ρ P 0 c).FullSubcategory,
      (stepPointProduct ρ c).obj ((windowModules ρ P 0 c).ι.obj A) ≅ (pushforwardDModule (stepPoint ρ c)).obj ((windowModules ρ P 0 c).ι.obj A))
    -- the fundamental class
    (γ : Ext (structureModule (graphAmbient ρ 0 (c + 1)))
      ((stepPush ρ c).obj (structureModule (ρ.latticeAmbient c k))) (stepCodimension ρ c))
    (hγ : Function.Bijective fun f : structureModule (ρ.latticeAmbient c k) ⟶
        structureModule (ρ.latticeAmbient c k) =>
      γ.comp (Ext.mk₀ ((stepPush ρ c).map f)) (add_zero _))
    (u : (modulePullback (graphComp ρ 0 c (c + 1))).obj
        (structureModule (graphAmbient ρ 0 (c + 1))) ≅
      (stepUnitProduct ρ c).obj (structureModule (ρ.latticeAmbient c k))) :
    ∃ ε : T ⋙ moduleWindowLift ρ P 0 (c + 1) ≅ (windowModules ρ P 0 c).ι ⋙ stepPush ρ c,
      ∀ (A : (windowModules ρ P 0 c).FullSubcategory) {l r q : ℕ}
        (z : Ext (structureModule (ρ.latticeAmbient c k)) ((windowModules ρ P 0 c).ι.obj A) l)
        (hr : stepCodimension ρ c + l = r) (hq : r + stepDimension ρ c = q),
        ((γ.comp (z.mapExactFunctor (stepPush ρ c)) hr).mapExactFunctor
            (modulePullback (graphComp ρ 0 c (c + 1)))).comp
          ((Ext.mk₀ ((modulePullback (graphComp ρ 0 c (c + 1))).map (ε.inv.app A))).comp
            ((ψ A n).comp ((κ.mapExactFunctor
                ((externalProduct _ _).flip.obj ((moduleWindowLift ρ P 0 c).obj A))).comp
              (Ext.mk₀ (((externalProduct _ _).obj (stepPointModule ρ c)).map (l₀.hom.app A)))
                (add_zero _)) hn) (zero_add _)) hq =
        (Ext.mk₀ u.hom).comp
          ((w.mapExactFunctor ((externalProduct _ _).flip.obj
              ((modulePullback (graphLattice ρ 0 c)).obj
                (structureModule (ρ.latticeAmbient c k))))).comp
            (z.mapExactFunctor (stepPointProduct ρ c)) rfl)
          (show 0 + (stepDimension ρ c + stepCodimension ρ c + l) = q by omega) := by
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient c k))
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (graphAmbient ρ c (c + 1)))
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (graphAmbient ρ 0 c))
  refine (exists_stepPushClasses ρ c).elim fun τ hτ => ?_
  refine (exists_stepUnitClasses ρ c).elim fun σ hσ => ?_
  have : ∀ A : (windowModules ρ P 0 c).FullSubcategory, FiniteDimensional k
      ((windowModules ρ P 0 c).ι.obj A ⟶ (windowModules ρ P 0 c).ι.obj A) :=
    fun A => finiteDimensional_hom_of_isSatakeModule hG P ρ c A.property.1 A.property.1
  have : ∀ A : (windowModules ρ P 0 c).FullSubcategory, FiniteDimensional k
      ((stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A) ⟶
        (stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)) :=
    finiteDimensional_hom_stepPush ρ c hG P
  have hiso : ∀ A : (windowModules ρ P 0 c).FullSubcategory,
      Nonempty ((T ⋙ moduleWindowLift ρ P 0 (c + 1)).obj A ≅
        (stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)) :=
    fun A => nonempty_step_universal_iso ρ c hG P T A (ψ A) (huniv A) l₁
  refine (exists_normalised_point_step
    (G := modulePullback (graphComp ρ 0 c (c + 1))) (H := stepPush ρ c)
    (I := pushforwardDModule (stepPoint ρ c))
    (B := externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
    (Q := modulePullback (graphLattice ρ 0 c)) (k := k) (Φ := (windowModules ρ P 0 c).ι)
    (L := moduleWindowLift ρ P 0 c)
    (P := T ⋙ moduleWindowLift ρ P 0 (c + 1))
    (U := structureModule (graphAmbient ρ c (c + 1))) (D := stepPointModule ρ c)
    (Δ := stepDeltaModule ρ c) (OW := structureModule (graphAmbient ρ 0 (c + 1)))
    (O := structureModule (ρ.latticeAmbient c k))
    (fun A => ψ A n) (fun A => surjective_step_universal ρ c hG P T A (ψ A) (huniv A) l₁ hn)
    hnat κ l₀ hn hlift hiso (even_stepDimension ρ c) τ hτ.1 hτ.2.1
    hτ.2.2.1 σ hσ.1 hσ.2.1 hσ.2.2 w hcinj θ (surjective_map_pushforward_stepPoint ρ c P) u γ (add_comm _ _)
    (hτ.2.2.2 _ _ _ _ (add_comm _ _)) hγ exists_natIso_app_structureModule).elim fun ε hε => ?_
  exact ⟨ε, fun A {_ _ _} z hr hq => hε A z hr hq⟩

end LanglandsSatake

end
