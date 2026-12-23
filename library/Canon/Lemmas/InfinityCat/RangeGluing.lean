import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Gluing maps along images

Two maps into `X`, not necessarily injective, and maps from their sources to `W` that take equal
values on simplices with equal images glue to the union of the two images.

## Main results

* `InfinityCat.exists_desc_range`: the glued map.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- Maps on the sources of two maps to `X` that agree on simplices with the same image give a map
on the union of the images. -/
theorem exists_desc_range {X Y Y' W : SSet.{u}} (a : Y ⟶ X) (a' : Y' ⟶ X) (g : Y ⟶ W)
    (g' : Y' ⟶ W) (h : ∀ d y z, a.app d y = a.app d z → g.app d y = g.app d z)
    (h' : ∀ d y z, a'.app d y = a'.app d z → g'.app d y = g'.app d z)
    (hh : ∀ d y z, a.app d y = a'.app d z → g.app d y = g'.app d z) :
    ∃ F : (Subcomplex.range a ⊔ Subcomplex.range a' : X.Subcomplex).toSSet ⟶ W,
      (∀ d y (hy : a.app d y ∈ (Subcomplex.range a ⊔ Subcomplex.range a' : X.Subcomplex).obj d),
        F.app d ⟨a.app d y, hy⟩ = g.app d y) ∧
      ∀ d y (hy : a'.app d y ∈ (Subcomplex.range a ⊔ Subcomplex.range a' : X.Subcomplex).obj d),
        F.app d ⟨a'.app d y, hy⟩ = g'.app d y := by
  classical
  let val : ∀ d, (x : (Subcomplex.range a ⊔ Subcomplex.range a' : X.Subcomplex).toSSet.obj d) →
      W.obj d := fun d x =>
    if hx : ∃ y, a.app d y = x.1 then g.app d hx.choose
    else g'.app d ((show (∃ y, a.app d y = x.1) ∨ ∃ y, a'.app d y = x.1 from x.2).resolve_left
      hx).choose
  have key : ∀ d x y, a.app d y = x.1 → val d x = g.app d y := fun d x y hy => by
    have hx : ∃ y, a.app d y = x.1 := ⟨y, hy⟩
    simp only [val, dif_pos hx]
    exact h d _ _ (hx.choose_spec.trans hy.symm)
  have key' : ∀ d x y, a'.app d y = x.1 → val d x = g'.app d y := fun d x y hy => by
    by_cases hx : ∃ z, a.app d z = x.1
    · obtain ⟨z, hz⟩ := hx
      rw [key d x z hz]
      exact hh d _ _ (hz.trans hy.symm)
    · have hx' := (show (∃ z, a.app d z = x.1) ∨ ∃ z, a'.app d z = x.1 from x.2).resolve_left hx
      simp only [val, dif_neg hx]
      exact h' d _ _ (hx'.choose_spec.trans hy.symm)
  refine ⟨{ app := fun d => ↾val d, naturality := fun d e φ => ?_ },
    fun d y _ => key d _ y rfl, fun d y _ => key' d _ y rfl⟩
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  change val e _ = W.map φ (val d x)
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ :=
    (show (∃ y, a.app d y = x.1) ∨ ∃ y, a'.app d y = x.1 from x.2)
  · rw [key d x y hy, ← NatTrans.naturality_apply]
    exact key e _ _ ((NatTrans.naturality_apply a φ y).trans (congrArg (X.map φ) hy))
  · rw [key' d x y hy, ← NatTrans.naturality_apply]
    exact key' e _ _ ((NatTrans.naturality_apply a' φ y).trans (congrArg (X.map φ) hy))

end InfinityCat
