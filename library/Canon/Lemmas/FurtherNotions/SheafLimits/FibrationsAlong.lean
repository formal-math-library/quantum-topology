import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.FurtherTheory.PrestackYoneda.Straightening
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.FurtherNotions.InfinityCat.TransformationClasses
import Canon.Lemmas.SatakeTheory.IndCompletion.HomotopyEquivalence
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Left fibrations along an equivalence of the base

Let `t : T ⟶ S` be an equivalence of infinity-categories.  Every left fibration over `T` is, up to
equivalence, the pullback of one over `S`, and the spaces of maps are those over `S`.

## Main results

* `FurtherNotions.SheafLimits.isWeakEquivalence_map_of_isEquivalence`: a simplicial functor that is an
  equivalence on coherent nerves acts on mapping objects by weak equivalences.
* `FurtherNotions.SheafLimits.exists_leftFibration_along`: left fibrations over `T` from those over `S`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory SimplicialCategory Opposite CoherentNerve
open InfinityCat InfinityFoundations FurtherTheory.AnimatedEquivalence

namespace FurtherNotions.SheafLimits

section Nerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

/-- A morphism whose edge in the coherent nerve is invertible has an inverse up to edges. -/
theorem exists_inverse_of_isInvertibleEdge [Quasicategory (SimplicialNerve C)] {X Y : C}
    (f : X ⟶ Y) (hf : IsInvertibleEdge (nerveEdge f)) : ∃ g : Y ⟶ X,
      Nonempty (SSet.Edge (homEquiv' X X (f ≫ g)) (homEquiv' X X (𝟙 X))) ∧
        Nonempty (SSet.Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 Y))) := by
  have h := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hf)
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := SimplicialNerve C)
    (inv (Truncated.HomotopyCategory.homMk (nerveEdge f).toTruncated))
  obtain ⟨g, hg⟩ := exists_nerveEdge_eq b
  obtain rfl : nerveEdge g = b := SSet.Edge.ext hg
  have key : ∀ {Z : C} (r : Z ⟶ Z), Truncated.HomotopyCategory.homMk (nerveEdge r).toTruncated =
      𝟙 _ → Nonempty (SSet.Edge (homEquiv' Z Z r) (homEquiv' Z Z (𝟙 Z))) := fun r hr => by
    obtain ⟨e, he₁, he₀⟩ := (homMk_nerveEdge_eq_iff r (𝟙 _)).1 (by
      rw [hr, SSet.Edge.ext (nerveEdge_id _)]
      exact Truncated.HomotopyCategory.homMk_id _)
    exact ⟨.mk e he₁ he₀⟩
  refine ⟨g, key _ ?_, key _ ?_⟩
  · rw [homMk_nerveEdge_comp, hb, IsIso.hom_inv_id]
  · rw [homMk_nerveEdge_comp, hb, IsIso.inv_hom_id]

variable [∀ X Y : C, KanComplex (sHom X Y)] [∀ X Y : D, KanComplex (sHom X Y)]

/-- A simplicial functor whose map of coherent nerves is an equivalence acts on mapping objects by
weak equivalences. -/
theorem isWeakEquivalence_map_of_isEquivalence (F : EnrichedFunctor SSet.{v} C D)
    (hF : IsEquivalence (mapOfEnriched F)) (X Y : C) :
    HigherCat.IsWeakEquivalence (F.map X Y) := by
  have := hF.1
  have := hF.2.1
  have hp : ∀ {a b : (SimplicialNerve C) _⦋0⦌} {a' b' : (SimplicialNerve D) _⦋0⦌}
      (ha : (mapOfEnriched F).app _ a = a') (hb : (mapOfEnriched F).app _ b = b'),
      HigherCat.IsWeakEquivalence (push (mapOfEnriched F) ha hb) := by
    rintro a b _ _ rfl rfl
    rw [show push (mapOfEnriched F) rfl rfl = mapSpaceMap (mapOfEnriched F) a b from
      MapSpace.hom_ext_family (by
        rw [← Category.id_comp (push _ rfl rfl), family_push, MapSpace.family_id]
        exact (whiskerRight_mapSpaceMap_comp_eval _ _ _).symm)]
    exact IsHomotopyEquivalence.isWeakEquivalence
      (isFullyFaithful_iff.1 hF.isFullyFaithful_mapSpace a b)
  have h := (isWeakEquivalence_mappingUnit X Y).comp
    (hp (mapOfEnriched_vertexOf F X) (mapOfEnriched_vertexOf F Y))
  rw [mappingUnit_push] at h
  exact (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 ((SSet.Ulift.isWeakEquivalence_map_iff _).1
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      ((isWeakEquivalence_mappingUnit (F.obj X) (F.obj Y)).of_comp_right h)))

end Nerve

variable {S T : SSet.{u}} {t : T ⟶ S}

/-- **Left fibrations over `T` come from left fibrations over `S`**, with their spaces of maps, when
`t : T ⟶ S` is an equivalence. -/
theorem exists_leftFibration_along (ht : IsEquivalence t) (E : SSet.LFib T) :
    ∃ (P : SSet.LFib S) (e : (pullbackEnrichedFunctor t).obj P ⟶ E), ∀ Z : SSet.LFib S,
      HigherCat.IsWeakEquivalence
        ((pullbackEnrichedFunctor t).map Z P ≫ eHomWhiskerLeft SSet.{u} _ e) := by
  let G := pullbackEnrichedFunctor t
  have hG : IsEquivalence (mapOfEnriched G) :=
    FurtherTheory.PrestackYoneda.isEquivalence_leftFibrationPullback ht
  have (X Y : SSet.LFib S) : KanComplex (sHom X Y) := kanComplex_overSHom X.obj Y.obj Y.property
  have (X Y : SSet.LFib T) : KanComplex (sHom X Y) := kanComplex_overSHom X.obj Y.obj Y.property
  have : Quasicategory (SimplicialNerve (SSet.LFib T)) := hG.2.1
  obtain ⟨x, j, hj⟩ := hG.exists_invertible_edge_to (objVertex E)
  obtain ⟨P, rfl⟩ := exists_eq_vertexOf x
  obtain ⟨j, hj⟩ : ∃ j : Edge (X := SimplicialNerve (SSet.LFib T)) (objVertex (G.obj P))
      (objVertex E), IsInvertibleEdge j := by
    rw [show objVertex (G.obj P) = (mapOfEnriched G).app _ (vertexOf P) from
      (eq_vertexOf_obj _).trans (mapOfEnriched_vertexOf G P).symm]
    exact ⟨j, hj⟩
  obtain ⟨e, he⟩ := exists_nerveEdge_eq j
  obtain rfl : nerveEdge e = j := SSet.Edge.ext he
  exact ⟨P, e, fun Z => (isWeakEquivalence_map_of_isEquivalence G hG Z P).comp
    (IsHomotopyEquivalence.isWeakEquivalence
      (SatakeTheory.HomotopyEquivalence.isHomotopyEquivalence_whiskerLeft _ e
        (exists_inverse_of_isInvertibleEdge e hj)))⟩

end FurtherNotions.SheafLimits
