import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.Presentable.Reflective
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.InfinityCat.TensorPointed

/-!
# Weakly reflective subcategories of presentable stable infinity-categories

Let a full subcategory of a presentable stable infinity-category be stable, closed under small
colimits and weakly reflective in the homotopy category.  The weak reflections of the shifts of a
detecting set form a small set of objects of the subcategory that detects zero objects, so the
subcategory is presentable.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1 and its proof.

## Main results

* `InfinityCat.isPresentable_fullSubcomplex_of_weakReflection`: the criterion.
-/

universe w u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory Opposite InfinityFoundations
open scoped Cardinal

namespace InfinityCat

variable {C : SSet.{u}} {Q : Set (C _⦋0⦌)}

/-- **A weakly reflective stable subcategory closed under colimits is presentable.** -/
theorem isPresentable_fullSubcomplex_of_weakReflection [Quasicategory C]
    (hC : IsStableCategory C) (hP : IsPresentable.{w} C)
    (hQ : IsClosedUnderSmallColimits.{w} C Q)
    (hQs : IsStableCategory (fullSubcomplex C Q : SSet.{u}))
    (hrefl : ∀ x : C _⦋0⦌, ∃ y ∈ Q, ∃ p : (hoObj x : hoFunctor.obj C) ⟶ hoObj y,
      ∀ z ∈ Q, ∀ f : (hoObj x : hoFunctor.obj C) ⟶ hoObj z, ∃ g, p ≫ g = f) :
    IsPresentable.{w} (fullSubcomplex C Q : SSet.{u}) := by
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hC n
  let φ := suspensionShiftIso hC
  obtain ⟨κ₀, G, -, hGsmall, -, hdet⟩ := InfinityCat.IsPresentable.exists_detecting hP.sset
  choose y hyQ p hp using hrefl
  let sh : G × ULift.{w} ℤ → C _⦋0⦌ := fun q =>
    (((hoObj q.1.1 : hoFunctor.obj C))⟦q.2.down⟧).as.as
  let r : G × ULift.{w} ℤ → (fullSubcomplex C Q : SSet.{u}) _⦋0⦌ := fun q =>
    ⟨y (sh q), (vertex_mem_fullSubcomplex_iff _).2 (hyQ _)⟩
  have : Small.{w} (Set.range r) := small_range r
  obtain ⟨κ, hκ, -, hκS⟩ := exists_cardinal_isCardinalCompact hP.sset
    (fun q : G × ULift.{w} ℤ => y (sh q)) ℵ₀
  refine isPresentable_of_generators (fun K hK d => ?_)
    (exists_small_homSpace_fullSubcomplex hP.2.1) hκ (Set.range r) ?_
    (detectsInvertible_of_orthogonal hQs _ fun Z hZ => ?_)
  · obtain ⟨c, hc, -⟩ := hQ.exists_isColimitCocone hP.1 K hK d
    exact ⟨c, hc⟩
  · rintro _ ⟨q, rfl⟩
    exact hQ.isCardinalCompact hP.1 _ (hκS q)
  have := hQs.quasicategory
  have hZ₀ : ∀ (q : G × ULift.{w} ℤ) (f g : (hoObj (sh q) : hoFunctor.obj C) ⟶ hoObj Z.1),
      f = g := fun q f g => by
    obtain ⟨f', rfl⟩ := hp _ _ ((vertex_mem_fullSubcomplex_iff _).1 Z.2) f
    obtain ⟨g', rfl⟩ := hp _ _ ((vertex_mem_fullSubcomplex_iff _).1 Z.2) g
    refine congrArg (p (sh q) ≫ ·) ?_
    obtain ⟨a, ha⟩ := exists_hoFunctor_map_ι_eq (r q) Z f'
    obtain ⟨b, hb⟩ := exists_hoFunctor_map_ι_eq (r q) Z g'
    have := hZ (r q) ⟨q, rfl⟩
    refine ha.symm.trans (Eq.trans ?_ hb)
    exact congrArg (hoFunctor.map (fullSubcomplex C Q).ι).toFunctor.map
      (Subsingleton.elim (α := (hoObj (r q) : hoFunctor.obj _) ⟶ hoObj Z) (edgeHoClass a)
        (edgeHoClass b))
  have hz : IsZero (hoObj Z.1 : hoFunctor.obj C) :=
    isZero_of_forall_hom_eq_zero_of_detectsInvertible φ hC hdet fun s hs n f =>
      hZ₀ (⟨s, hs⟩, ⟨n⟩) f 0
  obtain ⟨v, hv⟩ := hC.exists_zero
  exact (isFullInclusion_infinityCat_fullSubcomplex Q).isZeroVertex_of_app
    (isZeroVertex_of_iso ((isZero_hoObj hv).iso hz) hv)

end InfinityCat
