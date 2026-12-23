import Canon.InfinityCat.FinPointed
import Canon.InfinityCat.NDelta
import Mathlib.Data.Countable.Small
import Mathlib.Data.Countable.Basic

/-!
# The bases of monoidal infinity-categories are small

The simplices of `N((Δⁿ)ᵒᵖ)` and of `N(Fin_*)` form countable, hence small, sets in every
universe.

## Main results

* `InfinityCat.small_NDelta_obj`, `InfinityCat.small_NFin_obj`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The nerve of a category with countably many objects and morphisms has countably many
simplices in each dimension. -/
theorem countable_nerve_obj {C : Type u} [Category.{0} C] [Countable C]
    [∀ x y : C, Countable (x ⟶ y)] (d : SimplexCategoryᵒᵖ) : Countable ((nerve C).obj d) := by
  obtain ⟨⟨m⟩⟩ := d
  refine Function.Injective.countable (β := Σ x : Fin (m + 1) → C,
    ∀ i : Fin m, x i.castSucc ⟶ x i.succ)
    (f := fun F : ComposableArrows C m =>
      ⟨F.obj, fun i => F.map (homOfLE (Fin.castSucc_le_succ i))⟩) fun F G h => ?_
  obtain ⟨hobj, hmap⟩ := Sigma.mk.inj_iff.1 h
  refine ComposableArrows.ext (congrFun hobj) fun i hi => ?_
  clear h
  obtain ⟨Fobj, Fmap, _, _⟩ := F
  obtain ⟨Gobj, Gmap, _, _⟩ := G
  dsimp at hobj hmap
  subst hobj
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrFun (eq_of_heq hmap) ⟨i, hi⟩

/-- The simplices of `N((Δⁿ)ᵒᵖ)` form small sets. -/
theorem small_NDelta_obj (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((NDelta.{u} n).obj d) := by
  have : Countable SimplexCategory :=
    Function.Injective.countable (f := SimplexCategory.len) fun a b h => SimplexCategory.ext h
  have : Countable (DeltaN.{u} n) := inferInstanceAs (Countable (ULift (Fin n → SimplexCategory)))
  have : Countable (DeltaN.{u} n)ᵒᵖ :=
    Function.Injective.countable (f := Opposite.unop) unop_injective
  have : ∀ x y : (DeltaN.{u} n)ᵒᵖ, Countable (x ⟶ y) := fun x y => by
    have : ∀ a b : SimplexCategory, Countable (a ⟶ b) := fun a b =>
      Function.Injective.countable (f := fun φ => ⇑φ.toOrderHom) fun φ ψ h =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)
    exact Function.Injective.countable (β := ∀ k, (y.unop.shape k ⟶ x.unop.shape k))
      (f := fun φ => φ.unop) Quiver.Hom.unop_inj
  have : Countable ((NDelta.{u} n).obj d) := countable_nerve_obj d
  exact Countable.toSmall _

/-- The simplices of `N(Fin_*)` form small sets. -/
theorem small_NFin_obj (d : SimplexCategoryᵒᵖ) : Small.{w} (NFin.{u}.obj d) := by
  have : Countable FinPtd.{u} := inferInstanceAs (Countable (ULift ℕ))
  have : ∀ x y : FinPtd.{u}, Countable (x ⟶ y) := fun x y =>
    inferInstanceAs (Countable (Fin x.card → Option (Fin y.card)))
  have : Countable (NFin.{u}.obj d) := countable_nerve_obj d
  exact Countable.toSmall _

end InfinityCat
