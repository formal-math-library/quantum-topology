/-
The coupons of a ribbon graph in a bordism.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.RibbonDiagram.CouponProduct

/-!
# The coupons of a ribbon graph in a bordism are seen in its figure

The figure of a ribbon graph in a bordism forgets how the graph is drawn. Different coupons lie in
disjoint squares of the bordism, so the figure still has the coupons with their colours.

## Main results

* `FurtherNotions.DualGraph.finprod_patches_graph`: a product over the squares of the figure is one over
  the coupons.
* `FurtherNotions.DualGraph.coupons_eq_of_figure_eq`: graphs with one figure have equally many coupons.
-/

open Set CategoryTheory RibbonGraphB DGGPR

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- The product over the squares of the figure of a graph is that over its coupons. -/
theorem finprod_patches_graph {N : Type*} [CommMonoid N] (m : Arrow C → N) (T : CobordismGraph W) :
    (patches T.figure.2).Finite ∧
      ∏ᶠ s ∈ patches T.figure.2, m s.2 = ∏ c, m (Arrow.mk (T.diagram.colouring.coupon c)) := by
  have hin : ∀ c, ∀ q ∈ unitSquare, T.diagram.plaque c q ∈ T.nhd := fun c q hq =>
    T.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩),
      T.diagram.plaque_mem_openCube c q hq⟩
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
  by_cases h : T.nhd.Nonempty
  · let f : Fin T.diagram.graph.coupons → Set W.carrier × Arrow C := fun c =>
      (T.chart h '' range (unitSquare.domRestrict (T.diagram.plaque c)),
        Arrow.mk (T.diagram.colouring.coupon c))
    have hf : Function.Injective f := fun c c' e => by
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ : T.chart h (T.diagram.plaque c (0, 0)) ∈ (f c').1 :=
        e ▸ ⟨_, ⟨⟨_, h0⟩, rfl⟩, rfl⟩
      exact (T.diagram.plaque_injective _ _ _ _ q.2 h0
        (T.injOn_chart h (hin _ _ q.2) (hin _ _ h0) hq)).1.symm
    have hrange : patches T.figure.2 = range f := by
      rw [CobordismGraph.figure, iSup_pos h, patches_image, patches, image_image]
      exact (range_comp _ _).symm
    rw [hrange]
    exact ⟨finite_range f, (finprod_mem_range hf).trans (finprod_eq_prod_of_fintype _)⟩
  · have h1 : IsEmpty (Fin T.diagram.graph.coupons) := ⟨fun c => h ⟨_, hin c _ h0⟩⟩
    rw [CobordismGraph.figure, iSup_neg h]
    simp [patches]

/-- **Graphs with one figure have equally many coupons.** -/
theorem coupons_eq_of_figure_eq {T T' : CobordismGraph W} (h : T.figure = T'.figure) :
    T.diagram.graph.coupons = T'.diagram.graph.coupons := by
  have e := (finprod_patches_graph (fun _ => Multiplicative.ofAdd 1) T).2
  rw [h, (finprod_patches_graph (fun _ => Multiplicative.ofAdd 1) T').2] at e
  simpa [← ofAdd_nsmul] using e.symm

end FurtherNotions.DualGraph
