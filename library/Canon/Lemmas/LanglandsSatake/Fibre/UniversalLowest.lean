/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ConvolutionMembers
import Canon.Lemmas.LanglandsSatake.Fibre.ConvolutionWindows

/-!
# The lowest direct image of the lifts of a universal pairing

From some gap between the levels on, the classes of a universal pairing at the windows from level
zero make the member of `A ⊗ B` the degree-zero part of the convolution of the members.  So the
lowest direct image of `L A ⊠ L B` along the composition of graphs is `L (A ⊗ B)`, and each family
of classes by codimension out of it is the even part of the pairing preceded by an endomorphism.

## Main results

* `LanglandsSatake.exists_lowest_liftPair`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory
open LanglandsStatement (MatrixRealisation)
open AlgebraicGeometry (JetAlgebra)

namespace LanglandsSatake

attribute [local instance] smooth_ambientPair smooth_graph_prod_lattice smooth_graph_prod_graph
  MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt smooth_graphAmbient_prod
  smooth_graphAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X}

/-- On a category with at most one map between any two objects and one object, each family of
classes between the values of two functors is natural. -/
theorem gradedPre_map_eq_gradedPost_map_of_subsingleton {C : Type*} [Category C] [Subsingleton C]
    [∀ x y : C, Subsingleton (x ⟶ y)] {A B D : Type*} [Category A] [Category B] [Category D]
    [Abelian D] [HasExt D] (T : C ⥤ A) (L : A ⥤ B) (Q : B ⥤ D) (G : C ⥤ D)
    (φ : ∀ x n, Abelian.Ext (Q.obj (L.obj (T.obj x))) (G.obj x) n) {x y : C} (g : x ⟶ y) :
    gradedPre (Q.map (L.map (T.map g))) (φ y) = gradedPost (φ x) (G.map g) := by
  obtain rfl : x = y := Subsingleton.elim _ _
  rw [Subsingleton.elim g (𝟙 x), T.map_id, L.map_id, Q.map_id, G.map_id, gradedPre_id,
    gradedPost_id]

section Window

variable {a c : ℕ} (hac : a ≤ c) (M : (windowModules ρ P a c).FullSubcategory)
  (N : (windowModules ρ P 0 a).FullSubcategory) (T : (windowModules ρ P 0 c).FullSubcategory)
  (φ : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ 0 a c)).obj ((graphLift ρ 0 c).obj T.obj))
    (((externalProduct (graphAmbient ρ a c) (graphAmbient ρ 0 a)).obj
      ((graphLift ρ a c).obj M.obj)).obj ((graphLift ρ 0 a).obj N.obj)) n)
  (hφ : ∀ Z : (windowModules ρ P 0 c).FullSubcategory, Set.BijOn
    (fun f : Z.obj ⟶ T.obj => gradedPre
      ((modulePullback (graphComp ρ 0 a c)).map ((graphLift ρ 0 c).map f)) φ)
    Set.univ (codimensionClasses (graphComp ρ 0 a c) (jetsDimension k H (2 * a))
      ((graphLift ρ 0 c).obj Z.obj)
      (((externalProduct (graphAmbient ρ a c) (graphAmbient ρ 0 a)).obj
        ((graphLift ρ a c).obj M.obj)).obj ((graphLift ρ 0 a).obj N.obj)) : Set _))

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The exterior product of the lifts of modules of two windows is holonomic. -/
theorem isHolonomicDModule_windowsProduct :
    IsHolonomicDModule (((externalProduct (graphAmbient ρ a c) (graphAmbient ρ 0 a)).obj
      ((graphLift ρ a c).obj M.obj)).obj ((graphLift ρ 0 a).obj N.obj)) :=
  isHolonomicDModule_externalProduct (smooth_graphAmbient_prod ρ a c 0 a)
    (isHolonomicDModule_graphLift ρ M.property.1.1) (isHolonomicDModule_graphLift ρ N.property.1.1)

include hG hac in
/-- The direct image of the lifts of modules of two windows starts in degree minus the dimension
of the middle jets. -/
theorem isGE_push_windowsProduct :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ((directImage (graphComp ρ 0 a c)).obj ((singleFunctor _ 0).obj
      (((externalProduct (graphAmbient ρ a c) (graphAmbient ρ 0 a)).obj
        ((graphLift ρ a c).obj M.obj)).obj ((graphLift ρ 0 a).obj N.obj)))).IsGE
      (-(jetsDimension k H (2 * a) : ℤ)) := by
  have : Algebra.Smooth k H := hG.1
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (affineJetScheme k H (2 * a)).hom := smoothOfRelativeDimension_jets hG (2 * a)
  let GA : Discrete PUnit.{1} ⥤ (windowModules ρ P a c).FullSubcategory := (Functor.const _).obj M
  let GB : Discrete PUnit.{1} ⥤ (windowModules ρ P 0 a).FullSubcategory := (Functor.const _).obj N
  exact (bounds_push_liftLiftTimes ρ (GA ⋙ (windowModules ρ P a c).ι)
    (GB ⋙ (windowModules ρ P 0 a).ι) hG P
    (J := ⟨affineJetScheme k H (2 * a), haveI := JetAlgebra.smooth k H (2 * a)
      smoothSeparated_baseOver (JetAlgebra k H (2 * a))⟩)
    (isHolonomicDModule_liftTimes GA GB) (hasPairCharts_liftTimes hG hac GA GB)
    (fun x => (GB.obj x).property.2.1.isZeroOn_compl) ⟨PUnit.unit⟩).1

section Family

variable {C : Type} [SmallCategory C] [Subsingleton C] [∀ x y : C, Subsingleton (x ⟶ y)]
  (GA : C ⥤ (windowModules ρ P a c).FullSubcategory)
  (GB : C ⥤ (windowModules ρ P 0 a).FullSubcategory)
  (GT : C ⥤ (windowModules ρ P 0 c).FullSubcategory)

include hG hac in
/-- The lowest direct images of the lifts of families of modules of two windows with universal
classes, on a category with at most one map between any two objects and one object. -/
theorem nonempty_lowest_family_iso
    (ψ : ∀ x n, Abelian.Ext
      ((modulePullback (graphComp ρ 0 a c)).obj ((moduleWindowLift ρ P 0 c).obj (GT.obj x)))
      ((liftLiftTimes ρ (GA ⋙ (windowModules ρ P a c).ι)
        (GB ⋙ (windowModules ρ P 0 a).ι)).obj x) n)
    (huniv : ∀ x Z, Set.BijOn
      (fun f : Z ⟶ GT.obj x => gradedPre
        ((modulePullback (graphComp ρ 0 a c)).map ((moduleWindowLift ρ P 0 c).map f)) (ψ x))
      Set.univ (codimensionClasses (graphComp ρ 0 a c) (jetsDimension k H (2 * a))
        ((moduleWindowLift ρ P 0 c).obj Z) ((liftLiftTimes ρ (GA ⋙ (windowModules ρ P a c).ι)
          (GB ⋙ (windowModules ρ P 0 a).ι)).obj x) : Set _)) (x : C) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((directImage (graphComp ρ 0 a c)).obj ((singleFunctor _ 0).obj
          (((externalProduct (graphAmbient ρ a c) (graphAmbient ρ 0 a)).obj
            ((graphLift ρ a c).obj (GA.obj x).obj)).obj ((graphLift ρ 0 a).obj (GB.obj x).obj)))) ≅
      (graphLift ρ 0 c).obj (GT.obj x).obj) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have : Algebra.Smooth k H := hG.1
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (affineJetScheme k H (2 * a)).hom := smoothOfRelativeDimension_jets hG (2 * a)
  obtain ⟨e⟩ := nonempty_graphLift_homology_convolution_iso ρ (GA ⋙ (windowModules ρ P a c).ι)
    (GB ⋙ (windowModules ρ P 0 a).ι) hG P
    (J := ⟨affineJetScheme k H (2 * a), haveI := JetAlgebra.smooth k H (2 * a)
      smoothSeparated_baseOver (JetAlgebra k H (2 * a))⟩)
    (isHolonomicDModule_liftTimes GA GB) (hasPairCharts_liftTimes hG hac GA GB)
    (fun x => (GB.obj x).property.2.1.isZeroOn_compl)
    (isSatakeModule_homology_convolution hG hac GA GB)
  obtain ⟨t⟩ := nonempty_windowProduct_iso_homology_convolution hG hac GA GB GT ψ huniv
    fun g => gradedPre_map_eq_gradedPost_map_of_subsingleton GT (moduleWindowLift ρ P 0 c)
      (modulePullback (graphComp ρ 0 a c)) _ ψ g
  exact ⟨(e.app x).symm ≪≫ (graphLift ρ 0 c).mapIso (t.app x).symm⟩

end Family

include hG hac hφ in
/-- The lowest direct image of the lifts is the lift of a module with universal classes. -/
theorem nonempty_lowest_windowsProduct_iso :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((directImage (graphComp ρ 0 a c)).obj ((singleFunctor _ 0).obj
          (((externalProduct (graphAmbient ρ a c) (graphAmbient ρ 0 a)).obj
            ((graphLift ρ a c).obj M.obj)).obj ((graphLift ρ 0 a).obj N.obj)))) ≅
      (graphLift ρ 0 c).obj T.obj) :=
  nonempty_lowest_family_iso hG hac ((Functor.const (Discrete PUnit.{1})).obj M)
    ((Functor.const _).obj N) ((Functor.const _).obj T) (fun _ => φ)
    (fun _ Z => bijOn_gradedPre_of_bijective_map (G := (windowModules ρ P 0 c).ι)
      (F' := graphLift ρ 0 c ⋙ modulePullback (graphComp ρ 0 a c))
      (hφ Z) ((windowModules ρ P 0 c).fullyFaithfulι.map_bijective Z T)) ⟨PUnit.unit⟩

end Window

variable [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

set_option maxHeartbeats 400000 in
-- the members are compared with modules of windows
include hG in
/-- **The lowest direct image of the lifts of a universal pairing**, with the classes by
codimension out of it: the inputs of the class of a fibre at a universal pairing. -/
theorem exists_lowest_liftPair (h : IsUniversalPairing ρ P ψ) (A B : ρ.SatakeCategory P) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ∃ n₀, ∀ a c, n₀ ≤ a → a + n₀ ≤ c →
      IsHolonomicDModule (liftPair ρ P A B 0 a c) ∧
      ((directImage (graphComp ρ 0 a c)).obj ((singleFunctor _ 0).obj
        (liftPair ρ P A B 0 a c))).IsGE (-(jetsDimension k H (2 * a) : ℤ)) ∧
      Nonempty ((homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))).obj
          ((directImage (graphComp ρ 0 a c)).obj ((singleFunctor _ 0).obj
            (liftPair ρ P A B 0 a c))) ≅ windowObj ρ P (A ⊗ B) 0 c) ∧
      ∀ φ ∈ codimensionClasses (graphComp ρ 0 a c) (jetsDimension k H (2 * a))
        (windowObj ρ P (A ⊗ B) 0 c) (liftPair ρ P A B 0 a c),
        ∃ g : windowObj ρ P (A ⊗ B) 0 c ⟶ windowObj ρ P (A ⊗ B) 0 c,
          gradedPre ((modulePullback (graphComp ρ 0 a c)).map g)
            (evenPairing ψ A B 0 a c) = φ := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨n₁, h₁⟩ := h.exists_bijOn A B
  obtain ⟨n₂, h₂⟩ := exists_evenPairing_eq h A B
  refine ⟨n₁ + n₂ + satakeLevel ρ P A + satakeLevel ρ P B + satakeLevel ρ P (A ⊗ B),
    fun a c ha hc => ?_⟩
  have hac : a ≤ c := by omega
  let M : (windowModules ρ P a c).FullSubcategory :=
    ⟨_, windowModules_member hac (A := A) (by omega)⟩
  let N : (windowModules ρ P 0 a).FullSubcategory :=
    ⟨_, windowModules_member (Nat.zero_le a) (A := B) (by omega)⟩
  let T : (windowModules ρ P 0 c).FullSubcategory :=
    ⟨_, windowModules_member (Nat.zero_le c) (A := A ⊗ B) (by omega)⟩
  have hu := h₁ 0 a c (by omega) (by omega)
  refine ⟨isHolonomicDModule_windowsProduct M N, isGE_push_windowsProduct hG hac M N,
    nonempty_lowest_windowsProduct_iso hG hac M N T (ψ A B 0 a c)
      (fun Z => hu Z.obj Z.property.1 Z.property.2.1), fun φ hφ => ?_⟩
  obtain ⟨f, -, hf⟩ := (hu _ T.property.1 T.property.2.1).surjOn hφ
  exact ⟨(graphLift ρ 0 c).map f,
    (congrArg (gradedPre _) (h₂ 0 a c (by omega) (by omega))).trans hf⟩

end LanglandsSatake
