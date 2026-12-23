import Canon.Lemmas.FurtherTheory.InfinityCat.EvaluationLeftAdjoint
import Canon.Lemmas.FurtherTheory.InfinityCat.UniversalArrowBoxes
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PresentableGenerators.Filtered
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable

/-!
# Functors from a small category to a presentable infinity-category

Let `J` be a small category and `X` a presentable infinity-category.  The functors from `J` to `X`
have pointwise colimits, and the free functors on compact generators of `X` at the objects of `J`
are compact and detect invertible transformations.  So these functors form a presentable
infinity-category (Lurie, *Higher topos theory*, Proposition 5.5.3.6).

## Main results

* `FurtherTheory.isCocomplete_functors`: functors to a cocomplete quasicategory.
* `FurtherTheory.preservesSmallColimits_evalAt`, `FurtherTheory.preservesSmallColimits_of_evalAt`:
  a functor to functors preserves small colimits exactly when its values do.
* `FurtherTheory.isPresentable_functors`: presentability.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace FurtherTheory

section

variable {K X : SSet.{u}} [Quasicategory X]

/-- Functors to a cocomplete quasicategory form a cocomplete one. -/
theorem isCocomplete_functors (hX : SSet.IsCocomplete.{w} X) :
    SSet.IsCocomplete.{w} ((ihom K).obj X) := fun L hL p => by
  obtain ⟨h, x, hp, hh, -⟩ := exists_isColimitCocone_evalAt p fun k =>
    hasColimitsOfShape_of_isCocomplete hX hL (p ≫ SSet.evalAt X k)
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x hp hh.1
  exact ⟨c, (show IsColimitCocone (coconeCylinder c) (coconeApex c) by rwa [hc, ha]).sset⟩

/-- Evaluation of functors to a cocomplete quasicategory preserves small colimits. -/
theorem preservesSmallColimits_evalAt (hX : SSet.IsCocomplete.{w} X) (k : K _⦋0⦌) :
    PreservesSmallColimits.{w} (SSet.evalAt X k) :=
  (preservesSmallColimits_iff _).2 fun _ hL _ _ hh =>
    hh.evalAt (fun _ => hasColimitsOfShape_of_isCocomplete hX hL _) k

/-- Functors to an infinity-category of functors preserve small colimits if their values do. -/
theorem preservesSmallColimits_of_evalAt {A : SSet.{u}} [Quasicategory A] {G : A ⟶ (ihom K).obj X}
    (h : ∀ k, PreservesSmallColimits.{w} (G ≫ SSet.evalAt X k)) :
    PreservesSmallColimits.{w} G :=
  (preservesSmallColimits_iff G).2 fun L hL c x hc =>
    isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const G hc.choose) fun k => by
      rw [Category.assoc]
      exact (preservesSmallColimits_iff _).1 (h k) L hL c x hc

end

variable {J : Type (u + 1)} [SmallCategory J] [Small.{w} J] [LocallySmall.{w} J]
  {X : SSet.{u + 1}} [hX : Quasicategory X]

/-- **Functors from a small category to a presentable infinity-category form one.** -/
theorem isPresentable_functors (h : InfinityCat.IsPresentable.{w} X) :
    InfinityCat.IsPresentable.{w} ((ihom (nerve J)).obj X) := by
  obtain ⟨κ, S, hκ, hS, hSc, hdet⟩ := IsPresentable.exists_detecting h.sset
  choose L hL using exists_leftAdjoint_evalAt (X := ⟨X, hX⟩) (J := J) h.1
  let T : Set (((ihom (nerve J)).obj X) _⦋0⦌) :=
    Set.range fun q : J × S => (L q.1).hom.app _ q.2.1
  have : Small.{w} T := small_range _
  refine isPresentable_of_detectsInvertible (isCocomplete_functors h.1)
    (exists_small_homSpace_functors (fun n => small_nerve_obj_of_locallySmall J n) h.2.1) hκ T ?_
    fun x y e he => ?_
  · rintro _ ⟨⟨a, s, hs⟩, rfl⟩
    exact (hL a).some.isCardinalCompact_app
      (fun K hK p c _ hc => preservesSmallColimits_evalAt h.1 _ K hK p c hc) (hSc s hs)
  · refine (isInvertibleEdge_iff_edge e).2 (isInvertibleEdge_of_components e fun k => ?_)
    obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective k
    refine (isInvertibleEdge_iff_edge (e.map (SSet.evalAt X _))).1 (hdet _ fun s hs => ?_)
    obtain ⟨η, -, hη⟩ := (hL a).some.isUnitTransformation.2.2 s
    have : Quasicategory (funQCat (nerve J) ⟨X, hX⟩).obj := (funQCat _ _).property
    exact SSet.yonedaEquiv_symm_comp e.edge (SSet.evalAt X _) ▸
      hη.solvesBoxes_comp (he _ ⟨(a, ⟨s, hs⟩), rfl⟩)

end FurtherTheory
