/-
Framed manifolds over the link as an over-category.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.BaseChange
import Canon.Lemmas.FurtherTheory.LinkManifold.Edges
import Canon.Lemmas.FurtherTheory.LinkManifold.SingularSlice
import Canon.Lemmas.FurtherTheory.LinkManifold.SpacesFinal
import Canon.Lemmas.InfinityCat.PullbackFinal

/-!
# Framed manifolds over the link as an over-category

The infinity-category of framed manifolds over the link is the fibre product of that of framed
manifolds and of that of locally compact spaces over the link.  The latter is a right fibration with
a strongly final object, the link itself.  So a framed manifold over the link is a framed manifold
with a map of its space of points to the link.

## Main results

* `FurtherTheory.OverLink.exists_isEquivalence_overObjects_points`: framed manifolds over the link
  are the over-category of framed manifolds over the link as a space.
-/

open CategoryTheory Topology Simplicial SimplicialCategory Opposite MonoidalCategory
open InfinityCat InfinityCat.OperadicNerve CoherentNerve FactorizationHomology

noncomputable section

namespace FurtherTheory.OverLink

variable {d n : ℕ}

/-- The maps of points of embeddings over the link are injective. -/
theorem injective_points_map {M N : LinkManifold d n} (f : M ⟶ N) :
    Function.Injective ((LinkManifold.points d n).map f) :=
  (LinkManifold.Hom.emb f).injective_map

/-- The coherent nerve of framed manifolds over the link as the part of the operad that consists of
the families with one member. -/
def toLink (d n : ℕ) : SimplicialNerve (LinkObj d n) ⟶
    (underlying (proj (LinkManifold.points d n) LinkManifold.continuous_comp) : SSet.{1}) :=
  toUnderlying (LinkManifold.points d n) injective_points_map

instance isIso_toLink : IsIso (toLink d n) :=
  isIso_toUnderlying (LinkManifold.points d n) injective_points_map

/-- To forget the maps to the link is the same for the categories and for the operads. -/
theorem toLink_forget (d n : ℕ) :
    toLink d n ≫ (underlying (proj (LinkManifold.points d n) LinkManifold.continuous_comp)).ι ≫
        mapOfEnriched (LinkManifold.forgetFunctor d n) =
      mapOfEnriched (forgetLink d n) ≫ toFramed n ≫ (underlying (FrOp.proj.{1} n)).ι := by
  ext m S
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- Framed manifolds over the link are the framed manifolds with a map of their locally compact
spaces of points to the link. -/
theorem exists_isEquivalence_overObjects_toLCNerve (d n : ℕ) :
    ∃ T : (underlying (overLink.proj d n) : SSet.{1}) ⟶
        overObjects (toLCNerve n) (vertexOf (lcLink d n)),
      IsEquivalence T ∧ T ≫ overObjects.base _ _ ≫ (underlying (FrOp.proj.{1} n)).ι =
        (underlying (overLink.proj d n)).ι ≫ (overLink d n).hom := by
  rw [LinkManifold.proj_eq]
  have h : IsPullback (inv (toLink d n) ≫ mapOfEnriched (forgetLink d n) ≫ toFramed n)
      (inv (toLink d n) ≫ mapOfEnriched (toLCOverFunctor d n)) (toLCNerve n)
        (mapOfEnriched (LCOver.forgetFunctor (Link d n))) :=
    (isPullback_toLCOver d n).of_iso (asIso (toLink d n)) (asIso (toFramed n)) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp [toLCNerve]) (by simp)
  have : SSet.Quasicategory
      (underlying (proj (LinkManifold.points d n) LinkManifold.continuous_comp) : SSet.{1}) :=
    SSet.quasicategory_target_of_trivialFibrations (SSet.trivialFibrations_of_isIso (toLink d n))
  have hT := exists_isEquivalence_overObjects h (LCOver.isRightFibration_forget (Link d n))
    (LCOver.isStronglyFinal_final (Link d n))
  have hx : (mapOfEnriched (LCOver.forgetFunctor (Link d n))).app _
      (vertexOf (C := LCOver.Obj (Link d n)) (LCOver.final (Link d n))) = vertexOf (lcLink d n) :=
    mapOfEnriched_vertexOf _ _
  rw [hx] at hT
  obtain ⟨T, hT, hTb⟩ := hT
  have e : T ≫ overObjects.base _ _ ≫ (underlying (FrOp.proj.{1} n)).ι =
      (underlying (proj (LinkManifold.points d n) LinkManifold.continuous_comp)).ι ≫
        mapOfEnriched (LinkManifold.forgetFunctor d n) := by
    rw [reassoc_of% hTb, ← toLink_forget]
    exact IsIso.inv_hom_id_assoc _ _
  exact ⟨T, hT, e⟩

/-- **Framed manifolds over the link form an over-category**: they are the framed manifolds with a
map of their spaces of points to the link, in the infinity-category of spaces. -/
theorem exists_isEquivalence_overObjects_points (d n : ℕ) :
    ∃ T : (underlying (overLink.proj d n) : SSet.{1}) ⟶ overObjects (points n) (link d n),
      IsEquivalence T ∧ T ≫ overObjects.base _ _ ≫ (underlying (FrOp.proj.{1} n)).ι =
        (underlying (overLink.proj d n)).ι ≫ (overLink d n).hom := by
  obtain ⟨T, hT, h⟩ := exists_isEquivalence_overObjects_toLCNerve d n
  exact ⟨T ≫ toSpacesOver d n, hT.comp (isEquivalence_toSpacesOver d n),
    by rw [Category.assoc, reassoc_of% toSpacesOver_comp_base, h]⟩

end FurtherTheory.OverLink
