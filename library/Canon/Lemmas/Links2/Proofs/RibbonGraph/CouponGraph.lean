/-
The ribbon graph of a coupon with its legs as that of an elementary ribbon graph.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.StraightCoupon

/-!
# The ribbon graph of a coupon with its legs

The proofs attach one ribbon to a coupon for every entry of two rows.  This gives the ribbon graph
of an elementary ribbon graph between the rows.

## Main results

* `Published2.Links.RibbonGraph.exists_isElementaryGraph_couponGraph`
-/

universe v u

open CategoryTheory RibbonGraphB RibbonDiagramB

namespace Published2.Links.RibbonGraph

variable {C : Type u} (X Y : FreeMonoidalCategory (C × Bool))

/-- The legs of a coupon keep a distance from the sides of the cube. -/
theorem exists_margin : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
    ∀ p : Leg X Y, ε < footY p ∧ footY p < 1 - ε := by
  obtain ⟨a, ha, ha', h⟩ := (boundary X).exists_lt_snd_lt
  obtain ⟨b, hb, -, h'⟩ := (boundary Y).exists_lt_snd_lt
  refine ⟨min a b, lt_min ha hb, (min_le_left _ _).trans_lt ha', fun p => ?_⟩
  rcases p with j | j
  · obtain ⟨h₁, h₂⟩ := h _ ((mem_boundary_pts_iff X).2 ⟨j, rfl⟩)
    exact ⟨(min_le_left _ _).trans_lt h₁, h₂.trans_le (sub_le_sub_left (min_le_left _ _) 1)⟩
  · obtain ⟨h₁, h₂⟩ := h' _ ((mem_boundary_pts_iff Y).2 ⟨j, rfl⟩)
    exact ⟨(min_le_right _ _).trans_lt h₁, h₂.trans_le (sub_le_sub_left (min_le_right _ _) 1)⟩

variable {X Y} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The ribbon graph of a coupon with its legs** is the ribbon graph of an elementary ribbon graph
between the two rows, and the colour of the coupon is any morphism between them. -/
theorem exists_isElementaryGraph_couponGraph (f : obj X ⟶ obj Y) :
    ∃ D : Diagram (boundary X) (boundary Y), D.graph = couponGraph X Y ∧
      ∃ c, D.IsElementaryGraph c ∧
        Arrow.mk (D.colouring.coupon c) = Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) := by
  obtain ⟨ε, hε, hε', h⟩ := exists_margin X Y
  exact ⟨bentDrawing hε hε' h (Set.left_mem_Icc.2 zero_le_one) f, rfl, (0 : Fin 1),
    isElementaryGraph_bentDrawing hε hε' h f, Assembly.arrow_mk_eqToHom _ _ _⟩

end Published2.Links.RibbonGraph
