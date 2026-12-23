import Canon.Lemmas.TangleGeneral.VertexHomotopy

/-!
# Operations on the values at the vertices that keep subobjects

An operation on the values at the vertices, between two maps, whose results lie in a subobject
of the target as soon as its argument lies in a subobject of the source, joins the restrictions of
the two maps.

## Main definitions

* `HigherFusion.ValuePath f₀ f₁`: the operations from `f₀` to `f₁`.

## Main results

* `HigherFusion.ValuePath.mk_eq`, `HigherFusion.ValuePath.mk_eq_restrict`
-/

open CategoryTheory Simplicial

noncomputable section

namespace HigherFusion

variable {X Y X' Y' : SSet.{0}}

/-- An operation on the simplices and the values at their vertices from one map to another. -/
structure ValuePath (f₀ f₁ : X ⟶ Y) where
  /-- The operation. -/
  value : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → X.obj L → Y.obj L
  map_value : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (c : Fin (L.unop.len + 1) → ℝ)
    (x : X.obj L), Y.map φ (value L c x) = value L' (c ∘ φ.unop.toOrderHom) (X.map φ x)
  value_zero : ∀ L x, value L (fun _ => 0) x = f₀.app L x
  value_one : ∀ L x, value L (fun _ => 1) x = f₁.app L x

namespace ValuePath

variable {f₀ f₁ : X ⟶ Y}

/-- The two maps of such an operation are homotopic. -/
theorem mk_eq (P : ValuePath f₀ f₁) :
    HigherCat.HomotopyClass.mk f₀ = HigherCat.HomotopyClass.mk f₁ :=
  TangleGeneral.mk_eq_of_vertexValues P.value P.map_value P.value_zero P.value_one

/-- An operation that keeps subobjects joins the restrictions of its maps to them. -/
theorem mk_eq_restrict (P : ValuePath f₀ f₁) {i : X' ⟶ X} {j : Y' ⟶ Y}
    (hj : ∀ L, Function.Injective (j.app L)) {g₀ g₁ : X' ⟶ Y'} (h₀ : g₀ ≫ j = i ≫ f₀)
    (h₁ : g₁ ≫ j = i ≫ f₁)
    (h : ∀ L c x, P.value L c (i.app L x) ∈ Set.range (j.app L)) :
    HigherCat.HomotopyClass.mk g₀ = HigherCat.HomotopyClass.mk g₁ := by
  choose v hv using h
  refine TangleGeneral.mk_eq_of_vertexValues v (fun φ c x => hj _ ?_) (fun L x => hj _ ?_)
    fun L x => hj _ ?_
  · rw [hv, NatTrans.naturality_apply i φ x, NatTrans.naturality_apply j φ, hv]
    exact P.map_value φ c _
  · rw [hv, P.value_zero]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ L) x).symm
  · rw [hv, P.value_one]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ L) x).symm

end ValuePath

end HigherFusion

end
