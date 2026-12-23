import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.SectionsSmall.Extensions
import Mathlib.Data.Countable.Small

/-!
# The elements of a diagram with small values

The elements over a small diagram with small values form a small simplicial set.

## Main result

* `InfinityCat.small_elements_obj`
-/

universe w v u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite

namespace InfinityCat

variable {J : Type v} [LinearOrder J]

/-- There are finitely many stages at an element of a finite linear order. -/
theorem Stage.finite [Finite J] (j : SimplicialThickening J) : Finite (Stage j) := by
  have : ∀ i j : J, Finite (SimplicialThickening.Path i j) := fun i j =>
    Finite.of_injective (fun p => p.I) fun _ _ h => SimplicialThickening.Path.ext h
  have : Finite (SimplicialThickening J) :=
    .of_equiv J ⟨.mk, SimplicialThickening.as, fun _ => rfl, fun _ => rfl⟩
  exact inferInstanceAs (Finite (Σ r : SimplicialThickening J, SimplicialThickening.Path r.as j.as))

/-- The nerve of the stages has small sets of simplices. -/
theorem Stage.small_nerve [Finite J] (j : SimplicialThickening J) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((nerve (Stage j)).obj d) := by
  have := Stage.finite j
  have : Finite ((nerve (Stage j)).obj d) :=
    Finite.of_injective (fun x : ComposableArrows (Stage j) d.unop.len => x.obj) fun x y h =>
      CategoryTheory.Functor.ext (congrFun h) fun _ _ _ => Subsingleton.elim _ _
  exact Countable.toSmall _

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v})

/-- The elements over a simplicial functor with small values form a small type. -/
theorem ElementCone.small [Finite J] {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}
    (h : ∀ j d, Small.{w} ((F.obj (σ.obj j)).obj d)) : Small.{w} (ElementCone F σ) := by
  have : Small.{w} J := Countable.toSmall _
  have : Small.{w} (SimplicialThickening J) :=
    small_map ⟨SimplicialThickening.as, .mk, fun _ => rfl, fun _ => rfl⟩
  have (j : SimplicialThickening J) : Small.{w} (nerve (Stage j) ⟶ F.obj (σ.obj j)) :=
    small_hom (Stage.small_nerve j) (h j)
  exact small_of_injective (f := fun c : ElementCone F σ => c.1) Subtype.val_injective

/-- The elements over a small diagram with small values form a small simplicial set. -/
theorem small_elements_obj {K : SSet.{v}} (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)
    (hK : ∀ d, Small.{w} (K.obj d)) (hF : ∀ d (s : K.obj d) j e, Small.{w}
      ((F.obj (EnrichedFunctor.obj (p.app d ⟨s⟩) j)).obj e)) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((elements F p).obj d) := by
  have := hK d
  have : ∀ s : K.obj d, Small.{w} (ElementCone F (p.app d ⟨s⟩)) := fun s =>
    ElementCone.small F (hF d s)
  exact inferInstanceAs (Small.{w} (Σ s : K.obj d, ElementCone F (p.app d ⟨s⟩)))

end InfinityCat
