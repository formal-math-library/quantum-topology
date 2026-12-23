import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TrivialAlongPoint
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.TestSeesaw

/-!
# The closed point of a derived point detects isomorphisms

A derived point is built from its closed point by one extension.  So pullback of sheaves from
`O × Y` to `Y` along the closed point of a derived point `O` detects isomorphisms.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, Proposition 3.10, for the projection
formula.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.isZero_of_isZero_incl`: sheaves that vanish.
* `LanglandsSpectral.RankOne.DerivedPoint.exists_point_reflects`: isomorphisms.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial
  MonoidalCategory Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
  {W : Prestack k} (v : W ⟶ O)

/-- **A sheaf that vanishes on the closed point vanishes.** -/
theorem isZero_of_isZero_incl {M : ColoursQCoh hm W}
    (h : IsZero ((pullbackColourMap hm (D.incl v)).obj M)) : IsZero M := by
  let T := D.triangle v
  have hS : ∀ B, IsZero (M ⊗ (D.push v).obj B) := fun B => by
    have := D.isIso_projectionMap v M B
    refine IsZero.of_iso ?_ (asIso ((D.adj v).projectionMap M B))
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have h₀ : 𝟙 ((pullbackColourMap hm (D.incl v)).obj M ⊗ B) = 0 := by
      rw [← id_whiskerRight, h.eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]
    have := ((D.adj v).homEquiv ((D.push v).obj ((pullbackColourMap hm (D.incl v)).obj M ⊗ B))
      ((pullbackColourMap hm (D.incl v)).obj M ⊗ B)).symm.injective
        (a₁ := 𝟙 _) (a₂ := 0) (((IsZero.iff_id_eq_zero _).2 h₀).eq_of_tgt _ _)
    exact this
  have hT := (tensorLeft M).map_distinguished _ T.mem
  have h₁ : IsZero (M ⊗ T.fibre) := IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ (1 : ℤ)) _
    ((hS T.degree).of_iso (((tensorLeft M).commShiftIso (1 : ℤ)).symm.app T.fibre ≪≫
      whiskerLeftIso M T.cofibreIso))
  exact (Triangle.isZero₂_of_isZero₁₃ _ hT h₁ (hS _)).of_iso (ρ_ M).symm

/-- **Pullback to the closed point detects isomorphisms.** -/
theorem reflectsIsomorphisms_incl : (hoPullback (D.incl v)).ReflectsIsomorphisms := by
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (underlyingQCat (qcohMonoidal hm Y)).property
  have := hQ W
  have := hQ (D.closedPoint v)
  refine InfinityCat.reflectsIsomorphisms_of_isZero.{u, u + 1} (isStableCategory_qcoh _)
    (isStableCategory_qcoh _) (isCocomplete_qcoh _)
    (preservesSmallColimits_underlyingPullback_field _) fun x hx => ?_
  have : (hoToColours hm W).IsEquivalence := isEquivalence_underlyingToColours _
  have : (hoToColours hm (D.closedPoint v)).IsEquivalence := isEquivalence_underlyingToColours _
  let ν := underlyingToColoursIso (C := qcohMonoidal hm W) (D := qcohMonoidal hm (D.closedPoint v))
    (isSymMonFunctor_pullback hm (D.incl v))
  exact IsZero.of_full_of_faithful_of_isZero (hoToColours hm W) x (D.isZero_of_isZero_incl v
    ((CategoryTheory.isZero_obj_of_isEquivalence (hoToColours hm (D.closedPoint v)) hx).of_iso
      (ν.app x)))

/-- A point of the slice gives sections of the closed points of products. -/
theorem exists_point_section : ∃ o : Prestack.point k ⟶ O, ∀ Y : Prestack k,
    ∃ q : Y ⟶ D.closedPoint (Prestack.prod.fst O Y),
      q ≫ D.incl (Prestack.prod.fst O Y) = Prestack.prod.lift (toPoint Y ≫ o) (𝟙 Y) := by
  let A : (animatedAlgebras k : SSet.{u + 1}).Subcomplex := ⊥
  let f : (A : SSet.{u + 1}) ⟶ D.base.points :=
    { app := fun _ => ↾fun z => (z.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => (z.2 : False).elim }
  have sq : CommSq f A.ι D.base.proj (𝟙 _) :=
    ⟨NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => (z.2 : False).elim)⟩
  have := D.rlp_monomorphisms_base_proj A.ι (MorphismProperty.monomorphisms.infer_property _)
  let s : Prestack.point k ⟶ D.base := ObjectProperty.homMk (Over.homMk sq.lift sq.fac_right)
  refine ⟨s ≫ D.baseIncl, fun Y => ?_⟩
  let v := Prestack.prod.fst O Y
  let r := Prestack.prod.lift (toPoint Y ≫ s ≫ D.baseIncl) (𝟙 Y)
  refine ⟨ObjectProperty.homMk (Over.homMk
    ((D.isPullback v).lift (Hom.points (toPoint Y ≫ s)) (Hom.points r)
      (congrArg Hom.points ((Prestack.prod.lift_fst _ _).trans (Category.assoc _ _ _).symm)).symm)
    (((congrArg (_ ≫ ·) (Over.w (D.incl v).hom).symm).trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ _) ((D.isPullback v).lift_snd _ _ _)).trans (Hom.points_proj r)))), ?_⟩
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((D.isPullback v).lift_snd _ _ _))

include D in
/-- **A closed point**: pullback along it detects isomorphisms on products. -/
theorem exists_point_reflects : ∃ o : Prestack.point k ⟶ O, ∀ Y : Prestack k,
    (hoPullback (Prestack.prod.lift (toPoint Y ≫ o) (𝟙 Y))).ReflectsIsomorphisms := by
  obtain ⟨o, ho⟩ := D.exists_point_section
  refine ⟨o, fun Y => ?_⟩
  obtain ⟨q, hq⟩ := ho Y
  let π := D.incl (Prestack.prod.fst O Y) ≫ Prestack.prod.snd O Y
  have := hm.1.1
  have := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have hπ : (hoPullback π).IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_underlyingPullback_of_isEquivalence π
      (D.isEquivalence_points_closedPoint _ _ (isPullback_points_prod O Y)))
  have hqπ : hoPullback π ⋙ hoPullback q = 𝟭 _ := by
    rw [← hoPullback_comp, ← Category.assoc, hq, Prestack.prod.lift_snd, hoPullback,
      underlyingPullback_id, hoFunctor.map_id]
    rfl
  have : (hoPullback π ⋙ hoPullback q).IsEquivalence := hqπ ▸ inferInstance
  have : (hoPullback q).IsEquivalence := Functor.isEquivalence_of_comp_left (hoPullback π) _
  have := D.reflectsIsomorphisms_incl (Prestack.prod.fst O Y)
  rw [← hq, hoPullback_comp]
  infer_instance

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
