import Canon.Lemmas.LanglandsSatake.Convolution.ThreefoldComposite

/-!
# Universal classes on the product of three torsors of loops

For a connected reductive group let `A`, `B`, `C` be modules of the windows `(c, e)`, `(b, c)` and
`(a, b)`.  Universal classes of a product of `A` and `B` and of the product of the result with `C`
have a composite on the product of the three torsors of loops, and it is universal among the classes
graded by codimension, for all modules on the graphs of `(a, e)`.  The lowest direct image of the
product of the three lifts has such a universal class too.

## Main results

* `LanglandsSatake.IsLeftComposite.bijOn_windows`: the composite is universal.
* `LanglandsSatake.exists_universal_windows`: the class of the direct image.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement SatakeTheory

namespace LanglandsSatake

section Windows

attribute [local instance] smooth_prod MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod smooth_graphComp

/-- `exists_universal_codimensionClasses` for a module in another spelling. -/
private theorem exists_universal_of_eq {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
    [CompactSpace X.left]
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    (f : X ⟶ Y) [Smooth f.left] (δ : ℕ) {i : ℤ}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hge : ((directImage f).obj ((singleFunctor _ 0).obj N)).IsGE i) (hi : i = -(δ : ℤ))
    (hle : ∃ b : ℤ, ((directImage f).obj ((singleFunctor _ 0).obj N)).IsLE b) (hN : N = N') :
    ∃ ψ : ∀ n, Abelian.Ext ((modulePullback f).obj ((homologyFunctor _ (-(δ : ℤ))).obj
        ((directImage f).obj ((singleFunctor _ 0).obj N')))) N' n, ∀ W,
      Set.BijOn (fun g : W ⟶ (homologyFunctor _ (-(δ : ℤ))).obj
          ((directImage f).obj ((singleFunctor _ 0).obj N')) =>
        gradedPre ((modulePullback f).map g) ψ) Set.univ
        (codimensionClasses f δ W N' : Set _) := by
  subst hN hi
  obtain ⟨b, hb⟩ := hle
  obtain ⟨ψ, -, h⟩ := exists_universal_codimensionClasses f δ N _ (b := b) (Iso.refl _)
  exact ⟨ψ, h⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H Λ} (hG : HopfAlgebra.IsReductive k H)

variable {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}

/-- Bounds of an object with a second spelling. -/
private theorem isGE_of_eq {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A A' : DerivedCategory C} {n : ℤ} (h : A.IsGE n) (hA : A' = A) : A'.IsGE n := by
  subst hA
  exact h

omit [IsAlgClosed k] [CharZero k] in
/-- A product of a smooth map with an identity is smooth. -/
theorem smooth_prod_map_id {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [Smooth f.left]
    (Z : Over (Spec (CommRingCat.of k))) : Smooth (prod.map f (𝟙 Z)).left :=
  MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_prod_map_id_right _ _).map (Over.forget _)).flip ‹Smooth f.left›

omit [IsAlgClosed k] [CharZero k] in
/-- A product of an identity with a smooth map is smooth. -/
theorem smooth_prod_id_map {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [Smooth f.left]
    (Z : Over (Spec (CommRingCat.of k))) : Smooth (prod.map (𝟙 Z) f).left :=
  MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_prod_map_id _ _).map (Over.forget _)).flip ‹Smooth f.left›

attribute [local instance] smooth_prod_map_id smooth_prod_id_map

set_option maxHeartbeats 4000000 in
-- products of lifts are compared by unfolding
include hG hab hbc hce in
/-- The composite of universal classes of windows is universal. -/
theorem IsLeftComposite.bijOn_windows
    (hA : windowModules ρ P c e A) (hB : windowModules ρ P b c B) (hC : windowModules ρ P a b C)
    {AB : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k))}
    (hAB : windowModules ρ P b e AB)
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k))}
    (hT : windowModules ρ P a e T)
    {x : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ b c e)).obj ((graphLift ρ b e).obj AB))
      (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ b c)).obj
        ((graphLift ρ c e).obj A)).obj ((graphLift ρ b c).obj B)) n}
    {y : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b e)).obj ((graphLift ρ a e).obj T))
      (((externalProduct (graphAmbient ρ b e) (graphAmbient ρ a b)).obj
        ((graphLift ρ b e).obj AB)).obj ((graphLift ρ a b).obj C)) n}
    (hx : ∀ Y, windowModules ρ P b e Y →
      Set.BijOn (fun f : Y ⟶ AB =>
        gradedPre ((modulePullback (graphComp ρ b c e)).map ((graphLift ρ b e).map f)) x) Set.univ
      (codimensionClasses (graphComp ρ b c e) (jetsDimension k H (2 * c)) ((graphLift ρ b e).obj Y)
        (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ b c)).obj
          ((graphLift ρ c e).obj A)).obj ((graphLift ρ b c).obj B)) : Set _))
    (hy : ∀ Y, windowModules ρ P a e Y →
      Set.BijOn (fun f : Y ⟶ T =>
        gradedPre ((modulePullback (graphComp ρ a b e)).map ((graphLift ρ a e).map f)) y) Set.univ
      (codimensionClasses (graphComp ρ a b e) (jetsDimension k H (2 * b)) ((graphLift ρ a e).obj Y)
        (((externalProduct (graphAmbient ρ b e) (graphAmbient ρ a b)).obj
          ((graphLift ρ b e).obj AB)).obj ((graphLift ρ a b).obj C)) : Set _))
    {u : ∀ n, Abelian.Ext ((modulePullback (prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)) ≫
        graphComp ρ a b e)).obj ((graphLift ρ a e).obj T))
      (tripleProduct ((graphLift ρ c e).obj A) ((graphLift ρ b c).obj B)
        ((graphLift ρ a b).obj C)) n} (hu : IsLeftComposite x y u)
    (N : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a e))) :
    Set.BijOn (fun h : N ⟶ (graphLift ρ a e).obj T =>
        gradedPre ((modulePullback (prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)) ≫
          graphComp ρ a b e)).map h) u) Set.univ
      (codimensionClasses (prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)) ≫
          graphComp ρ a b e) (jetsDimension k H (2 * c) + jetsDimension k H (2 * b)) N
        (tripleProduct ((graphLift ρ c e).obj A) ((graphLift ρ b c).obj B)
          ((graphLift ρ a b).obj C)) : Set _) := by
  let _ := fun T : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf T))
  have : ∀ T : Over (Spec (CommRingCat.of k)),
      (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint :=
    fun T => by
      have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T)
      exact isLeftAdjoint_Qh_sheafOfModules _
  have hqC := ClassicalLanglands.IsHolonomicDModule.isQuasicoherent
    (isHolonomicDModule_graphLift (a := a) ρ hC.1.1)
  have hqAB := ClassicalLanglands.IsHolonomicDModule.isQuasicoherent
    (isHolonomicDModule_liftProduct (a := b) ρ hA.1.1 hB.1.1)
  have hs := smoothSeparated_prod (smoothSeparated_graphAmbient ρ c e)
    (smoothSeparated_graphAmbient ρ b c)
  obtain ⟨hx', hxu⟩ := bijOn_gradedPre_of_windowModules hG hbc hce hA hB hAB hx
  obtain ⟨-, hyu⟩ := bijOn_gradedPre_of_windowModules hG hab (hbc.trans hce) hAB hC hT hy
  refine hu.bijOn hs (smoothSeparated_graphAmbient ρ b e) (smoothSeparated_graphAmbient ρ a b)
    hqC hqAB (jetsDimension k H (2 * b)) (jetsDimension k H (2 * c)) ?_
    (exists_isLE_directImage_liftProduct hA.1.1 hB.1.1) hx' hxu (fun q => ?_) hyu N
  · exact isGE_directImage_graphComp_windows hG hbc hce hA hB
  · exact isGE_of_eq (isGE_directImage_homology_windows_left hG hab hbc hce hA hB hC
      (SatakeTheory.nonempty_homology_parts_map_id hs
        (smoothSeparated_graphAmbient ρ b e) (smoothSeparated_graphAmbient ρ a b)
        (graphComp ρ b c e) hqAB hqC) q)
      (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

set_option maxHeartbeats 4000000 in
-- products of lifts are compared by unfolding
include hG hab hbc hce in
/-- **The lowest direct image of three windows represents the classes by codimension.** -/
theorem exists_universal_windows
    [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    (hA : windowModules ρ P c e A) (hB : windowModules ρ P b c B) (hC : windowModules ρ P a b C) :
    let f := prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b e
    let δ := jetsDimension k H (2 * c) + jetsDimension k H (2 * b)
    let N := tripleProduct ((graphLift ρ c e).obj A) ((graphLift ρ b c).obj B)
      ((graphLift ρ a b).obj C)
    ∃ ψ : ∀ n, Abelian.Ext ((modulePullback f).obj ((homologyFunctor _ (-(δ : ℤ))).obj
        ((directImage f).obj ((singleFunctor _ 0).obj N)))) N n, ∀ W,
      Set.BijOn (fun g : W ⟶ (homologyFunctor _ (-(δ : ℤ))).obj
          ((directImage f).obj ((singleFunctor _ 0).obj N)) =>
        gradedPre ((modulePullback f).map g) ψ) Set.univ
        (codimensionClasses f δ W N : Set _) := by
  intro f δ N
  have : ∀ T : Over (Spec (CommRingCat.of k)),
      (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint :=
    fun T => by
      have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T)
      exact isLeftAdjoint_Qh_sheafOfModules _
  have hqC := ClassicalLanglands.IsHolonomicDModule.isQuasicoherent
    (isHolonomicDModule_graphLift (a := a) ρ hC.1.1)
  have hqAB := ClassicalLanglands.IsHolonomicDModule.isQuasicoherent
    (isHolonomicDModule_liftProduct (a := b) ρ hA.1.1 hB.1.1)
  have hs := smoothSeparated_prod (smoothSeparated_graphAmbient ρ c e)
    (smoothSeparated_graphAmbient ρ b c)
  have hs' := smoothSeparated_prod hs (smoothSeparated_graphAmbient ρ a b)
  have := compactSpace_of_smoothSeparated hs'
  have : Smooth f.left := by
    change Smooth (_ ≫ _)
    infer_instance
  refine exists_universal_of_eq f δ (isGE_directImage_composite_windows hG hab hbc hce hA hB hC
      (SatakeTheory.nonempty_homology_parts_map_id hs
        (smoothSeparated_graphAmbient ρ b e) (smoothSeparated_graphAmbient ρ a b)
        (graphComp ρ b c e) hqAB hqC)) (by push_cast [δ]; ring)
    (exists_isLE_directImage_single f hs' (smoothSeparated_graphAmbient ρ a e)
      (isHolonomicDModule_externalProduct inferInstance
        (isHolonomicDModule_liftProduct ρ hA.1.1 hB.1.1) (isHolonomicDModule_graphLift ρ hC.1.1)))
    (congr rfl rfl)

end Windows

end LanglandsSatake
