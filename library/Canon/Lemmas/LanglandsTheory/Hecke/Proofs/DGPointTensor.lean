import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.Hecke.KeepsTensorCriterion
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours

/-!
# Universal arrows on dg points in squares up to homotopy

Let a prestack map to the fibre product by paths of a universally left adjointable map and another
map by a pointwise equivalence.  Then on dg points the change given by the two composites with the
projections and the paths keeps universal arrows, also after tensoring: base change with the
projection formula.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main definitions and results

* `LanglandsTheory.Hecke.dgPointsChange`: the change of such a square.
* `LanglandsTheory.Hecke.isUniversalArrowTo_dgPointsChange`: base change.
* `LanglandsTheory.Hecke.isUniversalArrowTo_whiskerRight_dgPointsMap`: the projection formula.
* `LanglandsTheory.Hecke.keepsTensor_dgPointsChange`: both.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k] {T X U V : Prestack k}

omit [CharZero k] in
/-- The start of the homotopy of dg points. -/
theorem ι₀_dgPointsHomotopy (f : X ⟶ V) {h : X.points ⊗ (Δ[1] : SSet.{u + 1}) ⟶ V.points}
    (hh : h ≫ V.proj = fst _ _ ≫ X.proj) (h₀ : ι₀ ≫ h = Prestack.Hom.points f) :
    ι₀ ≫ Prestack.dgPointsHomotopy h hh = Prestack.dgPointsMap f :=
  Prestack.lift_id_const_dgPointsHomotopy f h hh _ h₀

omit [CharZero k] in
/-- The end of the homotopy of dg points. -/
theorem ι₁_dgPointsHomotopy (f : X ⟶ V) {h : X.points ⊗ (Δ[1] : SSet.{u + 1}) ⟶ V.points}
    (hh : h ≫ V.proj = fst _ _ ≫ X.proj) (h₁ : ι₁ ≫ h = Prestack.Hom.points f) :
    ι₁ ≫ Prestack.dgPointsHomotopy h hh = Prestack.dgPointsMap f :=
  Prestack.lift_id_const_dgPointsHomotopy f h hh _ h₁

variable {f : X ⟶ V} {g : U ⟶ V} (φ : T ⟶ Prestack.fibreProduct f g)

omit [CharZero k] in
/-- The paths of a map to a fibre product lie over constant paths. -/
theorem points_homotopy_proj :
    (Prestack.Hom.points φ ▷ Δ[1] ≫ pathFibreProduct.homotopy f.hom g.hom) ≫ V.proj =
      fst _ _ ≫ T.proj := by
  rw [Category.assoc, Prestack.fibreProduct.homotopy_proj, whiskerRight_fst_assoc,
    Prestack.Hom.points_proj]

omit [CharZero k] in
/-- The paths start at the composite through the first factor. -/
theorem ι₀_points_homotopy :
    ι₀ ≫ Prestack.Hom.points φ ▷ Δ[1] ≫ pathFibreProduct.homotopy f.hom g.hom =
      Prestack.Hom.points ((φ ≫ Prestack.fibreProduct.fst f g) ≫ f) := by
  rw [ι₀_comp_assoc, pathFibreProduct.ι₀_homotopy]
  rfl

omit [CharZero k] in
/-- The paths end at the composite through the second factor. -/
theorem ι₁_points_homotopy :
    ι₁ ≫ Prestack.Hom.points φ ▷ Δ[1] ≫ pathFibreProduct.homotopy f.hom g.hom =
      Prestack.Hom.points ((φ ≫ Prestack.fibreProduct.snd f g) ≫ g) := by
  rw [ι₁_comp_assoc, pathFibreProduct.ι₁_homotopy]
  rfl

/-- The change of spaces of dg points of a square of prestacks up to homotopy. -/
def dgPointsChange :
    ChangeFamily (Prestack.dgPoints.algebra T) (Prestack.dgPoints.algebra U) 1 where
  src _ := Prestack.dgPoints X
  srcBase _ := Prestack.dgPoints.algebra X
  tgt _ := Prestack.dgPoints V
  tgtBase _ := Prestack.dgPoints.algebra V
  base := Prestack.dgPointsMap (φ ≫ Prestack.fibreProduct.snd f g)
  base_over := Prestack.dgPointsMap_algebra _
  left _ := Prestack.dgPointsMap (φ ≫ Prestack.fibreProduct.fst f g)
  left_over _ := Prestack.dgPointsMap_algebra _
  push _ := Prestack.dgPointsMap f
  push_over _ := Prestack.dgPointsMap_algebra _
  right _ := Prestack.dgPointsMap g
  right_over _ := Prestack.dgPointsMap_algebra _
  path _ := Prestack.dgPointsHomotopy
    (Prestack.Hom.points φ ▷ Δ[1] ≫ pathFibreProduct.homotopy f.hom g.hom)
    (points_homotopy_proj φ)
  path_over _ := Prestack.dgPointsHomotopy_algebra _ _
  ι₀_path _ := (ι₀_dgPointsHomotopy _ _ (ι₀_points_homotopy φ)).trans
    (Prestack.dgPointsMap_comp _ _)
  ι₁_path _ := (ι₁_dgPointsHomotopy _ _ (ι₁_points_homotopy φ)).trans
    (Prestack.dgPointsMap_comp _ _)

section Colours

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- Pullback of sheaves as a map of categories of operators of sections on dg points. -/
theorem sectionsOperatorMap_dgPointsMap (a : X ⟶ V) :
    sectionsOperatorMap hq (Prestack.dgPointsMap a) (Prestack.dgPointsMap_algebra a) =
      ofSymMon (Prestack.isSymmetricMonoidalFunctor_pullback hq a) := by
  have key : ∀ (F : sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra V) ⟶
      sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra X))
      (hF : IsSymmetricMonoidalFunctor (sectionsCategory hq (Prestack.dgPoints.algebra V))
        (sectionsCategory hq (Prestack.dgPoints.algebra X)) F),
      F = Prestack.pullback a →
        ofSymMon hF = ofSymMon (Prestack.isSymmetricMonoidalFunctor_pullback hq a) := by
    rintro F hF rfl
    rfl
  exact key _ _ (sectionsPullback_dgPointsMap a)

variable [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]

omit [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] in
/-- Pullback of colours along a map with equivalent underlying sheaves is an equivalence. -/
theorem isEquivalence_colourSections_dgPointsMap {a : X ⟶ V}
    (ha : InfinityCat.IsEquivalence (Prestack.underlyingPullback a)) :
    (colourSections hq (Prestack.dgPointsMap a)
      (Prestack.dgPointsMap_algebra a)).IsEquivalence := by
  have key : ∀ R : OperatorMap
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)),
      R = ofSymMon (Prestack.isSymmetricMonoidalFunctor_pullback hq a) →
        (colourFunctor (isOperatorCategory_sectionsIndex hq _)
          (isOperatorCategory_sectionsIndex hq _) R).IsEquivalence := by
    rintro R rfl
    exact isEquivalence_colourMap (Prestack.isSymmetricMonoidalFunctor_pullback hq a) ha
  exact key _ (sectionsOperatorMap_dgPointsMap hq a)

omit [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] in
/-- **The projection formula on dg points** for universally left adjointable maps. -/
theorem isUniversalArrowTo_whiskerRight_dgPointsMap {a : X ⟶ V}
    (ha : Prestack.IsUniversallyLeftAdjointable a)
    {A : Colours (isOperatorCategory_sectionsIndex hq (Prestack.dgPoints.algebra X))}
    {R : Colours (isOperatorCategory_sectionsIndex hq (Prestack.dgPoints.algebra V))}
    {v : A ⟶ (colourSections hq (Prestack.dgPointsMap a) (Prestack.dgPointsMap_algebra a)).obj R}
    (hv : (colourSections hq (Prestack.dgPointsMap a)
      (Prestack.dgPointsMap_algebra a)).IsUniversalArrowTo v)
    (W : Colours (isOperatorCategory_sectionsIndex hq (Prestack.dgPoints.algebra V))) :
    (colourSections hq (Prestack.dgPointsMap a)
      (Prestack.dgPointsMap_algebra a)).IsUniversalArrowTo
        (v ▷ (colourSections hq (Prestack.dgPointsMap a) (Prestack.dgPointsMap_algebra a)).obj W ≫
          Functor.LaxMonoidal.μ
            (colourSections hq (Prestack.dgPointsMap a) (Prestack.dgPointsMap_algebra a)) R W) := by
  have key : ∀ (S : OperatorMap
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X))),
      S = ofSymMon (Prestack.isSymmetricMonoidalFunctor_pullback hq a) →
      ∀ v : A ⟶ (colourFunctor (isOperatorCategory_sectionsIndex hq _)
          (isOperatorCategory_sectionsIndex hq _) S).obj R,
        (colourFunctor (isOperatorCategory_sectionsIndex hq _)
          (isOperatorCategory_sectionsIndex hq _) S).IsUniversalArrowTo v →
        (colourFunctor (isOperatorCategory_sectionsIndex hq _)
          (isOperatorCategory_sectionsIndex hq _) S).IsUniversalArrowTo
            (v ▷ (colourFunctor (isOperatorCategory_sectionsIndex hq _)
              (isOperatorCategory_sectionsIndex hq _) S).obj W ≫
              Functor.LaxMonoidal.μ (colourFunctor (isOperatorCategory_sectionsIndex hq _)
                (isOperatorCategory_sectionsIndex hq _) S) R W) := by
    rintro S rfl v hv
    exact isUniversalArrowTo_whiskerRight_colourPullback hq ha hv W
  exact key _ (sectionsOperatorMap_dgPointsMap hq a) v hv

omit [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] in
/-- **Base change on dg points** in the strict square of the path replacement. -/
theorem isUniversalArrowTo_dgPointsMap_pathReplacement
    (hf : Prestack.IsUniversallyLeftAdjointable f)
    {A : Colours (isOperatorCategory_sectionsIndex hq (Prestack.dgPoints.algebra X))}
    {Z : Colours (isOperatorCategory_sectionsIndex hq (Prestack.dgPoints.algebra V))}
    {η : A ⟶ (colourSections hq (Prestack.dgPointsMap f) (Prestack.dgPointsMap_algebra f)).obj Z}
    (hη : (colourSections hq (Prestack.dgPointsMap f)
      (Prestack.dgPointsMap_algebra f)).IsUniversalArrowTo η) :
    ∃ e : (colourSections hq (Prestack.dgPointsMap (Prestack.fibreProduct.fst f g))
          (Prestack.dgPointsMap_algebra _)).obj ((colourSections hq (Prestack.dgPointsMap f)
            (Prestack.dgPointsMap_algebra f)).obj Z) =
        (colourSections hq (Prestack.dgPointsMap (Prestack.fibreProduct.toPathReplacement f g))
          (Prestack.dgPointsMap_algebra _)).obj
            ((colourSections hq (Prestack.dgPointsMap (Prestack.pathReplacement.proj g))
              (Prestack.dgPointsMap_algebra _)).obj Z),
      (colourSections hq (Prestack.dgPointsMap (Prestack.fibreProduct.toPathReplacement f g))
        (Prestack.dgPointsMap_algebra _)).IsUniversalArrowTo
          ((colourSections hq (Prestack.dgPointsMap (Prestack.fibreProduct.fst f g))
            (Prestack.dgPointsMap_algebra _)).map η ≫ eqToHom e) := by
  have key : ∀ (P : OperatorMap
        (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
        (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)))
      (C : OperatorMap (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X))
        (sectionsIndex (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (Prestack.fibreProduct f g))))
      (Q : OperatorMap (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
        (sectionsIndex (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (Prestack.pathReplacement g))))
      (S : OperatorMap
        (sectionsIndex (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (Prestack.pathReplacement g)))
        (sectionsIndex (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (Prestack.fibreProduct f g)))),
      P = ofSymMon (Prestack.isSymmetricMonoidalFunctor_pullback hq f) →
      C = ofSymMon (Prestack.isSymmetricMonoidalFunctor_pullback hq
        (Prestack.fibreProduct.fst f g)) →
      Q = ofSymMon (Prestack.isSymmetricMonoidalFunctor_pullback hq
        (Prestack.pathReplacement.proj g)) →
      S = ofSymMon (Prestack.isSymmetricMonoidalFunctor_pullback hq
        (Prestack.fibreProduct.toPathReplacement f g)) →
      ∀ η : A ⟶ (colourFunctor (isOperatorCategory_sectionsIndex hq _)
          (isOperatorCategory_sectionsIndex hq _) P).obj Z,
        (colourFunctor (isOperatorCategory_sectionsIndex hq _)
          (isOperatorCategory_sectionsIndex hq _) P).IsUniversalArrowTo η →
        ∃ e : (colourFunctor (isOperatorCategory_sectionsIndex hq _)
              (isOperatorCategory_sectionsIndex hq _) C).obj
              ((colourFunctor (isOperatorCategory_sectionsIndex hq _)
                (isOperatorCategory_sectionsIndex hq _) P).obj Z) =
            (colourFunctor (isOperatorCategory_sectionsIndex hq _)
              (isOperatorCategory_sectionsIndex hq _) S).obj
              ((colourFunctor (isOperatorCategory_sectionsIndex hq _)
                (isOperatorCategory_sectionsIndex hq _) Q).obj Z),
          (colourFunctor (isOperatorCategory_sectionsIndex hq _)
            (isOperatorCategory_sectionsIndex hq _) S).IsUniversalArrowTo
              ((colourFunctor (isOperatorCategory_sectionsIndex hq _)
                (isOperatorCategory_sectionsIndex hq _) C).map η ≫ eqToHom e) := by
    rintro P C Q S rfl rfl rfl rfl η hη
    have : InnerFibration (moduleFamilyProj k) := hq.1.1
    have := quasicategory_moduleFamily k
    obtain ⟨e, he⟩ := Prestack.colourSquare_hom_app hq f g Z
    refine ⟨e, ?_⟩
    have h := isUniversalArrowTo_colourPullback_baseChange hq hf g hη
    rw [he] at h
    exact h
  exact key _ _ _ _ (sectionsOperatorMap_dgPointsMap hq _) (sectionsOperatorMap_dgPointsMap hq _)
    (sectionsOperatorMap_dgPointsMap hq _) (sectionsOperatorMap_dgPointsMap hq _) η hη

omit [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] in
include hq in
/-- A pointwise equivalence to a fibre product along a universally left adjointable map makes the
composite with the second projection universally left adjointable. -/
theorem isUniversallyLeftAdjointable_comp_snd (hφ : Prestack.IsPointwiseEquivalence φ)
    (hf : Prestack.IsUniversallyLeftAdjointable f) :
    Prestack.IsUniversallyLeftAdjointable (φ ≫ Prestack.fibreProduct.snd f g) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  exact Prestack.isUniversallyLeftAdjointable_iff_forall.2 fun A t =>
    (Prestack.hasKeptUniversalArrows_comp_iff hφ _ t).2
      (Prestack.isUniversallyLeftAdjointable_iff_forall.1 (hf.baseChange g) A t)

/-- **Base change on dg points** in a square up to homotopy. -/
theorem isUniversalArrowTo_dgPointsChange (hφ : Prestack.IsPointwiseEquivalence φ)
    (hf : Prestack.IsUniversallyLeftAdjointable f)
    (A : Colour (sectionsIndex (moduleFamilyProj k) ((dgPointsChange φ).srcBase 0)))
    (Z : Colour (sectionsIndex (moduleFamilyProj k) ((dgPointsChange φ).tgtBase 0)))
    (η : A ⟶ (sectionsOperatorMap hq ((dgPointsChange φ).push 0)
      ((dgPointsChange φ).push_over 0)).colour Z)
    (hη : (colourSections hq ((dgPointsChange φ).push 0)
      ((dgPointsChange φ).push_over 0)).IsUniversalArrowTo (M := A) (N := Z) η)
    (η' : (sectionsOperatorMap hq ((dgPointsChange φ).left 0)
        ((dgPointsChange φ).left_over 0)).colour A ⟶
      (sectionsOperatorMap hq (dgPointsChange φ).base (dgPointsChange φ).base_over).colour
        ((sectionsOperatorMap hq ((dgPointsChange φ).right 0)
          ((dgPointsChange φ).right_over 0)).colour Z))
    (hη' : η'.1 = (sectionsFunctor (moduleFamilyProj k) ((dgPointsChange φ).left 0)
        ((dgPointsChange φ).left_over 0)).map η.1 ≫ (dgPointsChange φ).compare hq.1 0 Z.1) :
    (colourSections hq (dgPointsChange φ).base
      (dgPointsChange φ).base_over).IsUniversalArrowTo η' := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  refine (dgPointsChange φ).isUniversalArrowTo_of_square 0
    (Prestack.dgPointsMap_algebra (Prestack.fibreProduct.fst f g))
    (Prestack.dgPointsMap_algebra (Prestack.fibreProduct.toPathReplacement f g))
    (Prestack.dgPointsMap_algebra (Prestack.pathReplacement.proj g)) ?_
    (Prestack.dgPointsMap_algebra (Prestack.fibreProduct.snd (𝟙 V) g))
    (Prestack.dgPointsHomotopy (pathFibreProduct.homotopy (𝟙 V : V ⟶ V).hom g.hom)
      (Prestack.fibreProduct.homotopy_proj (𝟙 V) g))
    (Prestack.dgPointsHomotopy_algebra _ _) ?_ ?_ (Prestack.dgPointsMap_algebra φ)
    (isEquivalence_colourSections_dgPointsMap hq
      (Prestack.isEquivalence_underlying_pullback_of_fibrewise φ hφ))
    (isEquivalence_colourSections_dgPointsMap hq
      (Prestack.pathReplacement.isEquivalence_underlyingPullback_snd g))
    (Prestack.dgPointsMap_comp _ _).symm ?_ ?_
    (fun _ _ _ h => isUniversalArrowTo_dgPointsMap_pathReplacement hq hf h) A Z η hη η' hη'
  · change Prestack.dgPointsMap _ ≫ Prestack.dgPointsMap f = _
    rw [← Prestack.dgPointsMap_comp, ← Prestack.dgPointsMap_comp,
      Prestack.fibreProduct.toPathReplacement_proj]
  · exact ι₀_dgPointsHomotopy (Prestack.pathReplacement.proj g) _
      ((pathFibreProduct.ι₀_homotopy _ _).trans (Category.comp_id _))
  · refine (ι₁_dgPointsHomotopy (Prestack.fibreProduct.snd (𝟙 V) g ≫ g) _
      (pathFibreProduct.ι₁_homotopy _ _)).trans ?_
    exact Prestack.dgPointsMap_comp _ _
  · change (Prestack.dgPointsMap φ ≫ Prestack.dgPointsMap _) ≫ Prestack.dgPointsMap _ =
      Prestack.dgPointsMap _
    rw [← Prestack.dgPointsMap_comp, ← Prestack.dgPointsMap_comp, Category.assoc,
      Prestack.fibreProduct.toPathReplacement_snd]
  · rw [← Prestack.dgPointsMap_comp]
    refine (Prestack.dgPointsHomotopy_precomp (φ ≫ Prestack.fibreProduct.toPathReplacement f g) _
      (Prestack.fibreProduct.homotopy_proj (𝟙 V) g) (points_homotopy_proj φ) ?_).symm
    refine (congrArg (Prestack.Hom.points φ ▷ Δ[1] ≫ ·)
      (pathFibreProduct.mapFirst_homotopy f.hom g.hom).symm).trans ?_
    exact (MonoidalCategory.comp_whiskerRight_assoc _ _ _ _).symm

/-- **Base change with the projection formula on dg points**: the change of a square up to
homotopy that maps to the fibre product by paths by a pointwise equivalence keeps universal arrows
under tensoring when its push is universally left adjointable. -/
theorem keepsTensor_dgPointsChange (hφ : Prestack.IsPointwiseEquivalence φ)
    (hf : Prestack.IsUniversallyLeftAdjointable f) :
    (dgPointsChange φ).KeepsTensor hq 0 := fun A Z η hη η' hη' W =>
  isUniversalArrowTo_whiskerRight_dgPointsMap hq (isUniversallyLeftAdjointable_comp_snd φ hq hφ hf)
    (isUniversalArrowTo_dgPointsChange φ hq hφ hf A Z η hη η' hη') W

end Colours

end LanglandsTheory.Hecke
