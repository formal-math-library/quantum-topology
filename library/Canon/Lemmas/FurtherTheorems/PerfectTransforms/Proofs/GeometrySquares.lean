import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.IntegralTransform.TargetSquares
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.CorollaAdjoint
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryBaseChange

/-!
# The squares of an integral transform along a map with perfect fibres

Let `f : X ⟶ Y` be a map of prestacks over a commutative ring whose fibre products with affine
schemes over `Y` are perfect stacks.  For every `g : U ⟶ Y`, pushforward to the path replacement of
`g` exists, preserves small colimits, satisfies the projection formula and commutes with pullback,
both over `Y` and along every change of `U` over `Y` (Ben-Zvi, Francis and Nadler,
*Integral transforms and Drinfeld centers*, Proposition 3.10).

## Main results

* `FurtherTheorems.PerfectTransforms.isExchangeEquivalence_fst`: base changes of the map.
* `FurtherTheorems.PerfectTransforms.isExchangeEquivalence_toPathReplacement`: its path replacement.
* `FurtherTheorems.PerfectTransforms.exists_qcPushforward_toPathReplacement`,
  `FurtherTheorems.PerfectTransforms.isExchangeEquivalence_proj`: the square of an integral transform.
* `FurtherTheorems.PerfectTransforms.isExchangeEquivalence_mapRight`,
  `FurtherTheorems.PerfectTransforms.isRightAdjointValue_mapRight`: change of the second factor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators DerivedGeometry
open DerivedGeometry.Prestack
open CartesianMonoidalCategory (fst)

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {X Y : Prestack k} (f : X ⟶ Y)
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y), IsPerfectQC (fibreProduct u f))

include hf in
/-- **Base change between base changes of a map with perfect fibres.** -/
theorem isExchangeEquivalence_fst {Z Z' : Prestack k} {π : Z ⟶ Y} {π' : Z' ⟶ Y} (s : Z' ⟶ Z)
    (h : s ≫ π = π')
    {G : underlyingQCat (qcMonoidal hq (fibreProduct π f)) ⟶ underlyingQCat (qcMonoidal hq Z)}
    (adj : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst π f))) G)
    {G' : underlyingQCat (qcMonoidal hq (fibreProduct π' f)) ⟶ underlyingQCat (qcMonoidal hq Z')}
    (adj' : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst π' f))) G') :
    IsExchangeEquivalence adj adj'
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq s))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
        (fibreProduct.mapLeft (g := f) s h)))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq s) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.fst π' f))).hom) := by
  subst h
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, q₂, D, hp, hD, hDs, hnat⟩ := exists_moduleFamily_descendedSheaves (k := k)
  exact isExchangeEquivalence_qc_of_isPullback hq D hD hnat hp (fibreProduct.leftFibrations_fst π f)
    (fibreProduct.isPullback_fst_mapLeft s π f).flip
    (exists_descendedPushforward_fst hq D hD hDs hp f hf π).1 adj adj'

include hf in
/-- **Base change of the path replacement of a map with perfect fibres** along any map. -/
theorem isExchangeEquivalence_toPathReplacement {U : Prestack k} (g : U ⟶ Y)
    {Gp : underlyingQCat (qcMonoidal hq (pathReplacement f)) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adjp : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj f))) Gp)
    {Gb : underlyingQCat (qcMonoidal hq (fibreProduct g f)) ⟶ underlyingQCat (qcMonoidal hq U)}
    (adjb : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst g f))) Gb) :
    IsExchangeEquivalence adjp adjb
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq g))
      (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement g f)))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq g) ≫
        underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst g f))).hom) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, q₂, D, hp, hD, hDs, hnat⟩ := exists_moduleFamily_descendedSheaves (k := k)
  exact isExchangeEquivalence_qc_of_isPullback hq D hD hnat hp
    (pathReplacement.leftFibrations_points f) (isPullback_points_toPathReplacement g f)
    (exists_descendedPushforward_fst hq D hD hDs hp f hf (𝟙 Y)).1 adjp adjb

include hf in
/-- **Pushforward to the path replacement of the other factor** exists, preserves small colimits and
satisfies the projection formula. -/
theorem exists_qcPushforward_toPathReplacement {U : Prestack k} (g : U ⟶ Y) :
    ∃ (G : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g)))
      (adj : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧
        SatisfiesProjectionFormula (C := qcMonoidal hq (pathReplacement g))
          (D := qcMonoidal hq (fibreProduct f g))
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)) adj := by
  obtain ⟨G, adj, hG, hpf⟩ := exists_qcPushforward_fst hq f hf (pathReplacement.proj g)
  exact exists_rightAdjoint_of_equivalences (C := qcMonoidal hq (pathReplacement g))
    (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
    (C' := qcMonoidal hq (pathReplacement g)) (D' := qcMonoidal hq (fibreProduct f g)) _
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))
    (isSymmetricMonoidalFunctor_qcPullback hq (𝟙 (pathReplacement g)))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toFibreProductProj f g))
    (by rw [← qcPullback_comp, ← qcPullback_comp, Category.comp_id]
        exact congrArg qcPullback (fibreProduct.toFibreProductProj_fst f g).symm)
    (isEquivalence_qcPullback (isPointwiseEquivalence_id _))
    (isEquivalence_underlyingMap_qcPullback_toFibreProductProj hq f g)
    (qc_stable_cocomplete hq (pathReplacement g)).2.1 hG hpf

include hf in
/-- **Base change over the base** from a map with perfect fibres to the pushforward of its fibre
product. -/
theorem isExchangeEquivalence_proj {U : Prestack k} (g : U ⟶ Y)
    {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adjf : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
    {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement g))}
    (adjc : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) Gc) :
    IsExchangeEquivalence adjf adjc
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)))
      (fst _ Δ[1] ≫ (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.toPathReplacement f g))).hom) := by
  obtain ⟨Gπ, adjπ, -, -⟩ := exists_qcPushforward_fst hq f hf (𝟙 Y)
  obtain ⟨Gb, adjb, -, -⟩ := exists_qcPushforward_fst hq f hf (pathReplacement.proj g)
  exact isExchangeEquivalence_qc_of_equivalence hq (pathReplacement.incl f)
    (fibreProduct.toFibreProductProj f g) (fibreProduct.fst f g) (pathReplacement.incl_proj f)
    (fibreProduct.toFibreProductProj_fst f g) (toFibreProductProj_comp_toPathReplacement f g)
    (fibreProduct.toPathReplacement_proj _ f)
    (isEquivalence_qcPullback (pathReplacement.isWeakEquivalence_fibre_incl f))
    (isEquivalence_underlyingMap_qcPullback_toFibreProductProj hq f g) adjπ adjb adjf adjc
    (isExchangeEquivalence_toPathReplacement hq f hf (pathReplacement.proj g) adjπ adjb)

variable {U U' : Prestack k} {g : U ⟶ Y} {g' : U' ⟶ Y} (v : U' ⟶ U) (h : v ≫ g = g')

/-- The comparison of a fibre product with that of the path replacement has constant paths. -/
theorem toFibreProductProj_path (g : U ⟶ Y) :
    (fibreProduct.toFibreProductProj f g).hom.left ≫
        fibreProduct.path (pathReplacement.proj g) f =
      (fibreProduct.fst f g ≫ f).hom.left ≫ SSet.VerticalPath.refl Y.obj.hom := by
  rw [← fibreProduct.toPathReplacement_proj]
  exact fibreProduct.lift_path _ _ (fibreProduct.toPathReplacement_proj f g)

/-- The comparisons of fibre products with those of path replacements commute with a change of the
second factor. -/
theorem toFibreProductProj_mapLeft :
    fibreProduct.toFibreProductProj f g' ≫
        fibreProduct.mapLeft (g := f) (fibreProduct.mapRight (𝟙 Y) v h)
          (fibreProduct.mapRight_proj v h) =
      fibreProduct.mapRight f v h ≫ fibreProduct.toFibreProductProj f g := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, fibreProduct.mapLeft_fst,
      fibreProduct.toFibreProductProj_fst, ← fibreProduct.toPathReplacement_mapRight,
      ← Category.assoc, fibreProduct.toFibreProductProj_fst]
  · rw [Category.assoc, Category.assoc, fibreProduct.mapLeft_snd,
      fibreProduct.toFibreProductProj_snd, fibreProduct.toFibreProductProj_snd,
      fibreProduct.mapRight_fst]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreProduct.mapLeft_path _ _)).trans
      ((toFibreProductProj_path f g').trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (toFibreProductProj_path f g))).symm
    rw [← fibreProduct.mapRight_fst v h]
    rfl

include hf in
/-- **Pushforward to the path replacement commutes with pullback of the second factor.** -/
theorem isExchangeEquivalence_mapRight
    {G : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement g))}
    (adj : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) G)
    {G' : underlyingQCat (qcMonoidal hq (fibreProduct f g')) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement g'))}
    (adj' : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g'))) G') :
    IsExchangeEquivalence adj adj'
      (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.mapRight (𝟙 Y) v h)))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.mapRight f v h)))
      (fst _ Δ[1] ≫ (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.mapRight (𝟙 Y) v h)) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.toPathReplacement f g'))).hom) := by
  obtain ⟨Gπ, adjπ, -, -⟩ := exists_qcPushforward_fst hq f hf (pathReplacement.proj g)
  obtain ⟨Gb, adjb, -, -⟩ := exists_qcPushforward_fst hq f hf (pathReplacement.proj g')
  exact isExchangeEquivalence_qc_of_equivalence hq (fibreProduct.toFibreProductProj f g)
    (fibreProduct.toFibreProductProj f g') (fibreProduct.mapRight f v h)
    (fibreProduct.toFibreProductProj_fst f g) (fibreProduct.toFibreProductProj_fst f g')
    (toFibreProductProj_mapLeft f v h) (fibreProduct.mapLeft_fst _ _)
    (isEquivalence_underlyingMap_qcPullback_toFibreProductProj hq f g)
    (isEquivalence_underlyingMap_qcPullback_toFibreProductProj hq f g') adjπ adjb adj adj'
    (isExchangeEquivalence_fst hq f hf _ (fibreProduct.mapRight_proj v h) adjπ adjb)

include hq hf in
/-- **Values of pushforward commute with pullback of the second factor.** -/
theorem isRightAdjointValue_mapRight {c e}
    (he : IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (qcMonoidalPullback_proj _) c e) :
    IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g'))
      (qcMonoidalPullback_proj _)
      ((qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)).app _ c)
      ((qcMonoidalPullback (fibreProduct.mapRight f v h)).app _ e) := by
  obtain ⟨G, adj, -, -⟩ := exists_qcPushforward_toPathReplacement hq f hf g
  obtain ⟨G', adj', -, -⟩ := exists_qcPushforward_toPathReplacement hq f hf g'
  let hs := fun {A B : Prestack k} (q : A ⟶ B) => isSymmetricMonoidalFunctor_qcPullback hq q
  exact isRightAdjointValue_map_of_exchange (P := qcMonoidal hq (pathReplacement g))
    (T := qcMonoidal hq (fibreProduct f g)) (P' := qcMonoidal hq (pathReplacement g'))
    (T' := qcMonoidal hq (fibreProduct f g'))
    (hs (fibreProduct.toPathReplacement f g)) (hs (fibreProduct.mapRight (𝟙 Y) v h))
    (hs (fibreProduct.mapRight f v h)) (hs (fibreProduct.toPathReplacement f g'))
    (hC := qcMonoidalPullback (fibreProduct.toPathReplacement f g))
    (hC' := qcMonoidalPullback (fibreProduct.toPathReplacement f g'))
    (v := qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h))
    (k := qcMonoidalPullback (fibreProduct.mapRight f v h))
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (qcMonoidalPullback_proj _) (qcMonoidalPullback_proj _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_mapRight])
    adj adj' (isExchangeEquivalence_mapRight hq f hf v h adj adj') he

end FurtherTheorems.PerfectTransforms
