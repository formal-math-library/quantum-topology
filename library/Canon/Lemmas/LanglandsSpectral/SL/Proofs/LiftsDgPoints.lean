import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.Proofs.MapOverEquivalence
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Lifts to a left fibration over the points of a prestack are lifts over its dg points

Dg algebras are the animated algebras, so the dg points of a prestack are equivalent to its
points.  Hence lifts to a left fibration over the points, and their restriction along a map of
prestacks, may be read on dg points, where sections of the family of algebras live.

## Main results

* `LanglandsSpectral.bijective_mapπ₀_precomp_of_dgPoints`: restriction of lifts read on dg points.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {P Q : Prestack k}

/-- **Restriction of lifts is read on dg points.** -/
theorem bijective_mapπ₀_precomp_of_dgPoints (f : Q ⟶ P) {E E' : SSet.{u + 1}} {q : E ⟶ P.points}
    (hq : SSet.leftFibrations q) {q' : E' ⟶ (dgPoints P : SSet.{u + 1})} {e : E' ⟶ E}
    (sq : IsPullback e q' q ((dgPoints P).ι ≫ fst _ _))
    (h : Function.Bijective
      (SSet.mapπ₀ (mapOver.precomp (dgPointsMap f) (Category.comp_id _) q'))) :
    Function.Bijective (SSet.mapπ₀ (mapOver.precomp (Hom.points f) (Category.comp_id _) q)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory P.points := quasicategory_of_leftFibrations P.property
  have hT := isEquivalence_toAnimated k
  let a : (dgPoints P : SSet.{u + 1}) ⟶ P.points := (dgPoints P).ι ≫ fst _ _
  let b : (dgPoints Q : SSet.{u + 1}) ⟶ Q.points := (dgPoints Q).ι ≫ fst _ _
  have hab : dgPointsMap f ≫ a = b ≫ Hom.points f := (isPullback_dgPointsMap f).w.symm
  let rP := mapOver.precomp a
    ((Category.comp_id a).trans (Category.id_comp a).symm : a ≫ 𝟙 _ = 𝟙 _ ≫ a) q
  let rQ := mapOver.precomp b hab.symm q
  let eP := mapOverIsoOfIsPullback sq (𝟙 (dgPoints P : SSet.{u + 1}))
  let eQ := mapOverIsoOfIsPullback sq (dgPointsMap f)
  have hrP : HigherCat.IsWeakEquivalence rP :=
    mapOver.isWeakEquivalence_precomp_of_isEquivalence hq (isEquivalence_dgPoints_fst hT P) _
  have hrQ : HigherCat.IsWeakEquivalence rQ :=
    mapOver.isWeakEquivalence_precomp_of_isEquivalence hq (isEquivalence_dgPoints_fst hT Q) _
  have key : mapOver.precomp (Hom.points f) (Category.comp_id _) q ≫ rQ =
      rP ≫ eP.inv ≫ mapOver.precomp (dgPointsMap f) (Category.comp_id _) q' ≫ eQ.hom := by
    rw [mapOverIsoOfIsPullback_precomp, Iso.inv_hom_id_assoc]
    ext n g
    refine Subtype.ext ?_
    change b ▷ _ ≫ Hom.points f ▷ _ ≫ g.1 = dgPointsMap f ▷ _ ≫ a ▷ _ ≫ g.1
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hab]
  have hb : SSet.mapπ₀ rQ ∘ SSet.mapπ₀ (mapOver.precomp (Hom.points f) (Category.comp_id _) q) =
      SSet.mapπ₀ eQ.hom ∘ (SSet.mapπ₀ (mapOver.precomp (dgPointsMap f) (Category.comp_id _) q') ∘
        SSet.mapπ₀ eP.inv) ∘ SSet.mapπ₀ rP := by
    funext x
    simp only [Function.comp_apply, ← SSet.mapπ₀_comp_apply, key, Category.assoc]
  refine (Function.Bijective.of_comp_iff' hrQ.bijective_mapπ₀ _).1 (hb ▸ ?_)
  exact (HigherCat.isWeakEquivalence_of_isIso eQ.hom).bijective_mapπ₀.comp
    ((h.comp (HigherCat.isWeakEquivalence_of_isIso eP.inv).bijective_mapπ₀).comp
      hrP.bijective_mapπ₀)

end LanglandsSpectral

end
