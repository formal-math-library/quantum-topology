/-
Arrows over the nerve of the opposite of the simplex category.
-/
import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.ProductInterval

/-!
# Arrows over the base `N(Δᵒᵖ)`

An injective map `f : [a] → [b]` of the simplex category that is not surjective gives a
morphism of the opposite of `Δ¹`, and so a map from the nerve of `Fin 2` to the base `N(Δᵒᵖ)`,
for which the non-degenerate edge is coCartesian.  Lifted to the product of the opposite of
`Δ¹` with `Fin 2`, in the flat or in the tilted way, it gives maps over the base that do or do
not preserve coCartesian edges.

## Main results

* `InfinityCat.DeltaArrow.arrow f`: the morphism of the opposite of `Δ¹` given by `f`.
* `InfinityCat.DeltaArrow.isCoCartesianEdge_arrow`: the non-degenerate edge of the nerve of
  `Fin 2` is coCartesian over `arrow f` when `f` is injective and not surjective.
-/

namespace InfinityCat.DeltaArrow

open CategoryTheory SSet Simplicial Opposite

variable {a b : SimplexCategory}

/-- The morphism of the opposite of `Δ¹`, from `[b]` to `[a]`, given by a map `f : [a] → [b]`
of the simplex category. -/
def arrow (f : a ⟶ b) :
    (op (DeltaN.of.{0} fun _ : Fin 1 => b) : (DeltaN.{0} 1)ᵒᵖ) ⟶ op (DeltaN.of fun _ => a) :=
  Quiver.Hom.op (Y := DeltaN.of.{0} fun _ : Fin 1 => b) (fun _ => f)

/-- The morphism of the opposite of `Δ¹` given by `f` is inert exactly when `f` is. -/
theorem isInert_arrow_iff (f : a ⟶ b) : DeltaN.IsInert (arrow f).unop ↔ IsInertMap f :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- The morphism of the opposite of `Δ¹` given by `f` is active exactly when `f` is. -/
theorem isActive_arrow_iff (f : a ⟶ b) : DeltaN.IsActive (arrow f).unop ↔ IsActiveMap f :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- The non-degenerate edge of the nerve of `Fin 2` is coCartesian over the morphism given by
an injective map of the simplex category that is not surjective. -/
theorem isCoCartesianEdge_arrow (f : a ⟶ b) [Mono f]
    (hf : ¬ Function.Surjective f.toOrderHom) :
    IsCoCartesianEdge (nerveMap (ComposableArrows.mk₁ (arrow f)))
      (ComposableArrows.mk₁ ProductInterval.step) := by
  refine ProductInterval.isCoCartesianEdge_arrow (arrow f) (fun w hw => ?_) (fun w hw => hf ?_)
  · refine Quiver.Hom.unop_inj (funext fun k => ?_)
    have h : w.unop k ≫ f = 𝟙 _ ≫ f :=
      (congrFun (congrArg Quiver.Hom.unop hw) k).trans (Category.id_comp f).symm
    exact (cancel_mono f).1 h
  · have h : w.unop 0 ≫ f = 𝟙 b := congrFun (congrArg Quiver.Hom.unop hw) 0
    intro y
    refine ⟨(w.unop 0).toOrderHom y, ?_⟩
    exact congrArg (fun g : b ⟶ b => g.toOrderHom y) h

/-- The face map `δ 0 : [0] → [1]` is inert and not active. -/
theorem isInertMap_δ_zero : IsInertMap (SimplexCategory.δ (0 : Fin 2)) ∧
    ¬ IsActiveMap (SimplexCategory.δ (0 : Fin 2)) := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · fin_cases i
    rfl
  · exact absurd h.1 (by decide)

/-- The face map `δ 1 : [1] → [2]` is active and not inert. -/
theorem isActiveMap_δ_one : IsActiveMap (SimplexCategory.δ (1 : Fin 3)) ∧
    ¬ IsInertMap (SimplexCategory.δ (1 : Fin 3)) := by
  refine ⟨⟨by decide, by decide⟩, fun h => ?_⟩
  exact absurd (h 1) (by decide)

/-- The face maps are not surjective. -/
theorem not_surjective_δ {m : ℕ} (i : Fin (m + 2)) :
    ¬ Function.Surjective (SimplexCategory.δ i).toOrderHom := fun h => by
  obtain ⟨j, hj⟩ := h i
  exact Fin.succAbove_ne i j hj

end InfinityCat.DeltaArrow
