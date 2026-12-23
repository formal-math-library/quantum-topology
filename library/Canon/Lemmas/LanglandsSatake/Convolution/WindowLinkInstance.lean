import Canon.Lemmas.LanglandsSatake.Convolution.WindowLinkMember
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionExact

/-!
# Products of windows from level zero are the convolutions

For functorial pairs `(A x, B x)` of modules of the windows `(b, c)` and `(0, b)` the twisted
exterior products have pair charts and the convolutions are modules of the Satake category in
degree zero. So a natural universal product in the window `(0, c)` is naturally `H^0 (A x ⋆ B x)`.

## Main results

* `LanglandsSatake.hasPairCharts_liftTimes`
* `LanglandsSatake.isSatakeModule_homology_convolution`
* `LanglandsSatake.exists_convolution_iso_single_windows`
* `LanglandsSatake.exists_natural_universal_windows`
* `LanglandsSatake.nonempty_windowProduct_iso_homology_convolution`
-/

universe u v' u'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory
open LanglandsStatement (MatrixRealisation)
open AlgebraicGeometry (JetAlgebra)

noncomputable section

namespace LanglandsSatake

attribute [local instance] smooth_ambientPair smooth_graph_prod_lattice smooth_graph_prod_graph
  MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X} {b c : ℕ} (hbc : b ≤ c) {C : Type u'} [Category.{v'} C]
  (GA : C ⥤ (windowModules ρ P b c).FullSubcategory)
  (GB : C ⥤ (windowModules ρ P 0 b).FullSubcategory)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The twisted exterior products of modules of two windows are holonomic. -/
theorem isHolonomicDModule_liftTimes (x : C) :
    IsHolonomicDModule ((liftTimes ρ b c (GA ⋙ (windowModules ρ P b c).ι)
      (GB ⋙ (windowModules ρ P 0 b).ι)).obj x) :=
  isHolonomicDModule_pairModule_graphLift ρ P (GA.obj x).property.1 (GB.obj x).property.1

include hG hbc in
/-- **The twisted exterior products of modules of two windows have pair charts.** -/
theorem hasPairCharts_liftTimes (x : C) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    HasPairCharts ρ P (pairVarietyHom ρ b c : graphPairs ρ b c ⟶ ambientPair ρ c c)
      ⟨affineJetScheme k H (2 * b), haveI : Algebra.Smooth k H := hG.1
        haveI := JetAlgebra.smooth k H (2 * b)
        smoothSeparated_baseOver (JetAlgebra k H (2 * b))⟩
      (jetsDimension k H (2 * b)) b
      ((liftTimes ρ b c (GA ⋙ (windowModules ρ P b c).ι)
        (GB ⋙ (windowModules ρ P 0 b).ι)).obj x) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * b)
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  obtain ⟨N, rfl⟩ : ∃ N, c = b + N := ⟨c - b, by omega⟩
  obtain ⟨hA, hA₀, -⟩ := (GA.obj x).property
  rw [Nat.add_sub_cancel_left] at hA₀
  obtain ⟨hB, -, -⟩ := (GB.obj x).property
  obtain ⟨S, hS⟩ := hA.2.1
  obtain ⟨S', hS'⟩ := hB.2.1
  have hcl : ∀ (n : ℕ) (T : Finset (X →+ ℤ)), IsClosed (⋃ l ∈ T, ρ.schubertVariety P n l) :=
    fun n T => T.finite_toSet.isClosed_biUnion fun l _ => isClosed_closure
  exact ⟨_, isHolonomicDModule_externalProduct (ambientPair ρ (b + N) b).property.1 hA.1 hB.1,
    isInvariantAlong_jets_externalProduct ρ P hA hB,
    ⟨S, S', fun V hV => isZeroOn_externalProduct (hcl (b + N) S) (hcl b S') hS hS' V hV⟩,
    hasTwistedCharts_externalProduct ρ hG P I hA.1
      hA₀.isZeroOn_boundedPoints_compl
      hB.1 hB.2.2⟩

include hG hbc in
/-- **The convolutions of modules of two windows are modules of the Satake category.** -/
theorem isSatakeModule_homology_convolution (x : C) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ρ.IsSatakeModule P c
      ((Functor.prod' (GA ⋙ (windowModules ρ P b c).ι) (GB ⋙ (windowModules ρ P 0 b).ι) ⋙
        Functor.uncurry.obj (convolution ρ b c) ⋙ homologyFunctor _ 0).obj x) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨N, rfl⟩ : ∃ N, c = b + N := ⟨c - b, by omega⟩
  obtain ⟨hA, hA₀, -⟩ := (GA.obj x).property
  rw [Nat.add_sub_cancel_left] at hA₀
  obtain ⟨C', ⟨e⟩⟩ := exists_convolution_iso_single_of_vanishesOffLevel hG ρ P
    ⟨(GA.obj x).obj, hA⟩ ⟨(GB.obj x).obj, (GB.obj x).property.1⟩
    hA₀
  exact MatrixRealisation.IsSatakeModule.of_iso
    (((homologyFunctor _ 0).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app C'.obj).symm) C'.property

include hG hbc in
/-- **The convolutions of modules of two windows represent the classes, naturally.** -/
theorem exists_natural_universal_windows :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    let FA := GA ⋙ (windowModules ρ P b c).ι
    let FB := GB ⋙ (windowModules ρ P 0 b).ι
    let Q := Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙ homologyFunctor _ 0
    ∃ ψ : ∀ x n, Abelian.Ext
        ((modulePullback (graphComp ρ 0 b c)).obj ((graphLift ρ 0 c).obj (Q.obj x)))
        ((liftLiftTimes ρ FA FB).obj x) n,
      (∀ x Y, ρ.IsSatakeModule P c Y → Set.BijOn
        (fun f : Y ⟶ Q.obj x => gradedPre
          ((modulePullback (graphComp ρ 0 b c)).map ((graphLift ρ 0 c).map f)) (ψ x))
        Set.univ (codimensionClasses (graphComp ρ 0 b c) (jetsDimension k H (2 * b))
          ((graphLift ρ 0 c).obj Y) ((liftLiftTimes ρ FA FB).obj x) : Set _)) ∧
      ∀ {x y : C} (g : x ⟶ y), gradedPre
        ((modulePullback (graphComp ρ 0 b c)).map ((graphLift ρ 0 c).map (Q.map g))) (ψ y) =
        gradedPost (ψ x) ((liftLiftTimes ρ FA FB).map g) := by
  have : Algebra.Smooth k H := hG.1
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * b))
      (affineJetScheme k H (2 * b)).hom := smoothOfRelativeDimension_jets hG (2 * b)
  exact exists_natural_universal_homology_convolution ρ _ _ hG P
    (J := ⟨affineJetScheme k H (2 * b), haveI := JetAlgebra.smooth k H (2 * b)
      smoothSeparated_baseOver (JetAlgebra k H (2 * b))⟩)
    (isHolonomicDModule_liftTimes GA GB) (hasPairCharts_liftTimes hG hbc GA GB)
    (fun x => (GB.obj x).property.2.1.isZeroOn_compl)
    (isSatakeModule_homology_convolution hG hbc GA GB)

include hG hbc in
/-- **The convolutions of modules of two windows are in degree zero, naturally.** -/
theorem exists_convolution_iso_single_windows :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ∃ R : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)),
      Nonempty (Functor.prod' (GA ⋙ (windowModules ρ P b c).ι) (GB ⋙ (windowModules ρ P 0 b).ι) ⋙
        Functor.uncurry.obj (convolution ρ b c) ≅ R ⋙ singleFunctor _ 0) := by
  have : Algebra.Smooth k H := hG.1
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * b))
      (affineJetScheme k H (2 * b)).hom := smoothOfRelativeDimension_jets hG (2 * b)
  exact ⟨_, nonempty_convolution_iso_action ρ b c _ _ hG P
    (J := ⟨affineJetScheme k H (2 * b), haveI := JetAlgebra.smooth k H (2 * b)
      smoothSeparated_baseOver (JetAlgebra k H (2 * b))⟩)
    (isHolonomicDModule_liftTimes GA GB) (hasPairCharts_liftTimes hG hbc GA GB)⟩

include hG hbc in
/-- **A natural universal product of windows from level zero is the convolution.** -/
theorem nonempty_windowProduct_iso_homology_convolution
    (T : C ⥤ (windowModules ρ P 0 c).FullSubcategory)
    (ψ : ∀ x n, Abelian.Ext
      ((modulePullback (graphComp ρ 0 b c)).obj ((moduleWindowLift ρ P 0 c).obj (T.obj x)))
      ((liftLiftTimes ρ (GA ⋙ (windowModules ρ P b c).ι)
        (GB ⋙ (windowModules ρ P 0 b).ι)).obj x) n)
    (huniv : ∀ x Z, Set.BijOn
      (fun f : Z ⟶ T.obj x => gradedPre
        ((modulePullback (graphComp ρ 0 b c)).map ((moduleWindowLift ρ P 0 c).map f)) (ψ x))
      Set.univ (codimensionClasses (graphComp ρ 0 b c) (jetsDimension k H (2 * b))
        ((moduleWindowLift ρ P 0 c).obj Z) ((liftLiftTimes ρ (GA ⋙ (windowModules ρ P b c).ι)
          (GB ⋙ (windowModules ρ P 0 b).ι)).obj x) : Set _))
    (hnat : ∀ {x y : C} (g : x ⟶ y), gradedPre
        ((modulePullback (graphComp ρ 0 b c)).map ((moduleWindowLift ρ P 0 c).map (T.map g)))
        (ψ y) = gradedPost (ψ x) ((liftLiftTimes ρ (GA ⋙ (windowModules ρ P b c).ι)
          (GB ⋙ (windowModules ρ P 0 b).ι)).map g)) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty (T ⋙ (windowModules ρ P 0 c).ι ≅
      Functor.prod' (GA ⋙ (windowModules ρ P b c).ι) (GB ⋙ (windowModules ρ P 0 b).ι) ⋙
        Functor.uncurry.obj (convolution ρ b c) ⋙ homologyFunctor _ 0) := by
  have : Algebra.Smooth k H := hG.1
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * b))
      (affineJetScheme k H (2 * b)).hom := smoothOfRelativeDimension_jets hG (2 * b)
  exact nonempty_member_iso_homology_convolution ρ _ _ hG P
    (J := ⟨affineJetScheme k H (2 * b), haveI := JetAlgebra.smooth k H (2 * b)
      smoothSeparated_baseOver (JetAlgebra k H (2 * b))⟩)
    (isHolonomicDModule_liftTimes GA GB) (hasPairCharts_liftTimes hG hbc GA GB)
    (fun x => (GB.obj x).property.2.1.isZeroOn_compl)
    (isSatakeModule_homology_convolution hG hbc GA GB) T ψ huniv hnat

end LanglandsSatake

end
