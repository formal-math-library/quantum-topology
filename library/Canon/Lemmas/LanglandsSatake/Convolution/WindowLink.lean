import Canon.Lemmas.LanglandsSatake.Convolution.CompositionBound
import Canon.Lemmas.LanglandsSatake.Convolution.LatticeLevelZero
import Canon.Lemmas.LanglandsSatake.Convolution.PairLink
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws

/-!
# Convolution is the lowest direct image along the composition of graphs

For the window `(0, b, c)` the composition of graphs is, through the isomorphisms of the graphs of
level zero with lattices, the action of graphs on lattices, which is the map to pairs followed by
the second projection.  So on modules with pair charts the convolution through pairs is in degree
zero and, pulled back to the graphs of level zero, it is the lowest cohomology of the direct image
along the composition of graphs, naturally.

## Main results

* `LanglandsSatake.isIso_levelZeroHom`, `LanglandsSatake.isIso_levelZeroPairs`
* `LanglandsSatake.compositionHom_levelZero`
* `LanglandsSatake.nonempty_pairs_push_iso_action`
* `LanglandsSatake.nonempty_convolution_iso_composition`
-/

universe w u v' u'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory
open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace LanglandsSatake

attribute [local instance] smooth_ambientPair

section Maps

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (b c : ℕ)

/-- A map of varieties that is an isomorphism over the base is an isomorphism. -/
theorem isIso_of_isIso_hom {S S' : SmoothVariety k} (g : S' ⟶ S) [IsIso g.hom] : IsIso g :=
  ⟨⟨ObjectProperty.homMk (inv g.hom), ObjectProperty.hom_ext _ (IsIso.hom_inv_id g.hom),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id g.hom)⟩⟩

/-- The pairs of a graph and a lattice are smooth. -/
theorem smooth_graph_prod_lattice :
    Smooth (graphAmbient ρ b c ⨯ ρ.latticeAmbient b k).hom :=
  (graphPairs ρ b c).property.1

/-- The pairs of composable graphs are smooth. -/
theorem smooth_graph_prod_graph (a : ℕ) :
    Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ a b).hom :=
  (compositionPairs ρ a b c).property.1

/-- The lattice of a graph of level zero, as a map of varieties. -/
abbrev levelZeroHom :
    (⟨graphAmbient ρ 0 c, smoothSeparated_graphAmbient ρ 0 c⟩ : SmoothVariety k) ⟶
      ambientVariety ρ c :=
  ObjectProperty.homMk (graphLattice ρ 0 c)

/-- The pairs of composable graphs of levels `0, b, c` go to the pairs of a graph and a lattice. -/
abbrev levelZeroPairs : compositionPairs ρ 0 b c ⟶ graphPairs ρ b c :=
  ObjectProperty.homMk (prod.map (𝟙 (graphAmbient ρ b c)) (graphLattice ρ 0 b))

/-- The lattice of a graph of level zero is an isomorphism of varieties. -/
theorem isIso_levelZeroHom : IsIso (levelZeroHom ρ c) := by
  have : IsIso (levelZeroHom ρ c).hom := isIso_graphLattice_zero ρ c
  exact isIso_of_isIso_hom _

/-- The pairs of level zero are the pairs of a graph and a lattice. -/
theorem isIso_levelZeroPairs : IsIso (levelZeroPairs ρ b c) := by
  have := isIso_graphLattice_zero ρ b
  have : IsIso (levelZeroPairs ρ b c).hom :=
    inferInstanceAs (IsIso (prod.map (𝟙 (graphAmbient ρ b c)) (graphLattice ρ 0 b)))
  exact isIso_of_isIso_hom _

/-- The composition of graphs from level zero is the map to pairs followed by the second
projection. -/
theorem compositionHom_levelZero :
    compositionHom ρ 0 b c ≫ levelZeroHom ρ c =
      levelZeroPairs ρ b c ≫ pairVarietyHom ρ b c ≫ pairSnd ρ c c :=
  ObjectProperty.hom_ext _ ((graphComp_lattice ρ 0 b c).trans
    (congrArg (prod.map (𝟙 (graphAmbient ρ b c)) (graphLattice ρ 0 b) ≫ ·)
      (prod.lift_snd (prod.fst ≫ graphLattice ρ b c) (graphAct ρ b c)).symm))

end Maps

attribute [local instance] smooth_graph_prod_lattice smooth_graph_prod_graph

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {b c : ℕ} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (B : HopfAlgebra.BorelTorus k H X)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {P : HolonomicPreservation.{w} k} {J : SmoothVariety k} {d : ℕ}
  [SmoothOfRelativeDimension d J.obj.hom]
  {C : Type u'} [Category.{v'} C]
  (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (graphPairs ρ b c).obj))
  (hΦ : ∀ x, IsHolonomicDModule (Φ.obj x))
  (hc : ∀ x, HasPairCharts ρ B (pairVarietyHom ρ b c : graphPairs ρ b c ⟶ ambientPair ρ c c)
    J d b (Φ.obj x))

include hG P hΦ hc in
/-- **The convolution through pairs is in degree zero the action's lowest direct image.** -/
theorem nonempty_pairs_push_iso_action :
    Nonempty ((Φ ⋙ singleFunctor _ 0 ⋙
          directImage (pairVarietyHom ρ b c : graphPairs ρ b c ⟶ ambientPair ρ c c).hom ⋙
            homologyFunctor _ (-(d : ℤ))) ⋙
        singleFunctor _ 0 ⋙ directImage (pairSnd ρ c c).hom ≅
      (Φ ⋙ singleFunctor _ 0 ⋙
          directImage (pairVarietyHom ρ b c ≫ pairSnd ρ c c).hom ⋙
            homologyFunctor _ (-(d : ℤ))) ⋙ singleFunctor _ 0) :=
  nonempty_pairSnd_lowest_push_iso (P := P) ρ B hG Φ hΦ hc

include hG P hΦ hc in
/-- **Convolution is the lowest direct image along the composition of graphs.** Its cohomology in
degree zero, pulled back to the graphs of level zero, is naturally that of degree `-d` along the
composition of the modules pulled back to composable graphs. -/
theorem nonempty_convolution_iso_composition :
    Nonempty (((Φ ⋙ singleFunctor _ 0 ⋙
          directImage (pairVarietyHom ρ b c : graphPairs ρ b c ⟶ ambientPair ρ c c).hom ⋙
            homologyFunctor _ (-(d : ℤ))) ⋙
        singleFunctor _ 0 ⋙ directImage (pairSnd ρ c c).hom ⋙ homologyFunctor _ 0) ⋙
          modulePullback (levelZeroHom ρ c).hom ≅
      (Φ ⋙ modulePullback (levelZeroPairs ρ b c).hom) ⋙ singleFunctor _ 0 ⋙
        directImage (compositionHom ρ 0 b c).hom ⋙ homologyFunctor _ (-(d : ℤ))) := by
  have := isIso_levelZeroHom ρ c
  have := isIso_levelZeroPairs ρ b c
  obtain ⟨e⟩ := nonempty_pairs_push_iso_action (P := P) hG ρ B Φ hΦ hc
  obtain ⟨s⟩ := nonempty_lowest_push_square_iso (P := P) Φ hΦ (levelZeroPairs ρ b c)
    (levelZeroHom ρ c) (pairVarietyHom ρ b c ≫ pairSnd ρ c c) (compositionHom ρ 0 b c)
    (compositionHom_levelZero ρ b c) (-(d : ℤ))
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerRight e (homologyFunctor _ 0) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (singleFunctorCompHomologyFunctorIso _ 0) ≪≫
      Functor.rightUnitor _) _ ≪≫ s.symm⟩

end LanglandsSatake

end
