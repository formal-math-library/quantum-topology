import Canon.Models.MayerVietorisExact
import Canon.Published2.MayerVietoris

/-!
# The maps of the Mayer–Vietoris sequence

The proofs and the official notions have the same Mayer–Vietoris sequence of singular homology for
two subsets `A` and `B` of a space.  On the level of chains the proofs take `A ∩ B` as a subspace of
`B`, the official sequence as a subspace of the whole space.

## Main results

* `mvSqIso`: the two short sequences of chain complexes are isomorphic.
* `isoSmall_eq`, `mvDiff_eq`, `mvSum_eq`, `mvδ_eq`: the maps of the long sequence are the same.
-/

open CategoryTheory Limits MayerVietorisExact

universe u

namespace Published2.Links.MayerVietoris

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] (A B : Set X)

/-- **The maps `x ↦ (x, -x)`** from the homology of the intersection agree. -/
theorem mvDiff_eq (k : ℕ) :
    mvDiff R A B k = Published2.MayerVietoris.difference (X := TopCat.of X) (FR R k) A B :=
  rfl

/-- **The maps `(x, y) ↦ x + y`** to the homology of the space agree. -/
theorem mvSum_eq (k : ℕ) :
    mvSum R A B k = Published2.MayerVietoris.sum (X := TopCat.of X) (FR R k) A B :=
  rfl

/-- **The isomorphisms from the homology of the small chains** to that of the space agree. -/
theorem isoSmall_eq (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    isoSmall R A B h k =
      Published2.MayerVietoris.smallHomologyIso R (X := TopCat.of X) ![A, B]
        (iUnion_interior A B h) k :=
  Iso.ext rfl

/-- The functor of singular chains. -/
private noncomputable abbrev chains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- The first maps of the two short sequences agree on the chains of `A ∩ B`. -/
private theorem mvSq_comm :
    (chains R).map (TopCat.isoOfHomeo (interHomeo A B)).hom ≫
        (Published2.MayerVietoris.chainSequence R (X := TopCat.of X) A B).f =
      (mvSq R A B).shortComplex.f := by
  refine biprod.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (biprod.lift_fst _ _)).trans (.trans ?_ (biprod.lift_fst _ _).symm)
    exact ((chains R).map_comp _ _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (biprod.lift_snd _ _)).trans (.trans ?_ (biprod.lift_snd _ _).symm)
    refine (Preadditive.comp_neg _ _).trans (congrArg Neg.neg ?_)
    exact ((chains R).map_comp _ _).symm

/-- **The two short sequences of chain complexes are isomorphic**: on the chains of `A ∩ B` by the
homeomorphism between this set as a subspace of `B` and as a subspace of the whole space, and by the
identity on the other two terms. -/
noncomputable def mvSqIso :
    (mvSq R A B).shortComplex ≅ Published2.MayerVietoris.chainSequence R (X := TopCat.of X) A B :=
  ShortComplex.isoMk ((chains R).mapIso (TopCat.isoOfHomeo (interHomeo A B))) (Iso.refl _)
    (Iso.refl _) ((mvSq_comm R A B).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **The connecting homomorphisms agree.** -/
theorem mvδ_eq (h : interior A ∪ interior B = Set.univ) (k : ℕ) :
    mvδ R A B h k = (Published2.MayerVietoris.connecting R (X := TopCat.of X) A B h k).hom := by
  have hδ := HomologicalComplex.HomologySequence.δ_naturality (mvSqIso R A B).hom
    (mvSq_shortExact R A B) (SmallChains.shortExact (X := TopCat.of X) A B R) (k + 1) k rfl
  have hδ' : (mvSq_shortExact R A B).δ (k + 1) k rfl ≫ (isoInter R A B k).hom =
      (SmallChains.shortExact (X := TopCat.of X) A B R).δ (k + 1) k rfl :=
    hδ.trans <| (congrArg (· ≫ _) (HomologicalComplex.homologyMap_id _ _)).trans
      (Category.id_comp _)
  rw [mvδ, hδ', isoSmall_eq]
  rfl

end Published2.Links.MayerVietoris
