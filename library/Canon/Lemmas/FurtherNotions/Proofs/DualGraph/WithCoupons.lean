/-
A graph in a bordism with a coupon on every ribbon.
-/
import Canon.Lemmas.FurtherTheory.Ribbonisation.CouponAxis
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Axis

/-!
# A graph with a coupon on every ribbon

A graph in a bordism that is one strand in a cube on each of its ribbons gets coupons in these
cubes.  Its points are those of the graph outside gaps of the axes of the cubes, and its coupons
are those of the graph and the new ones.

## Main definitions

* `FurtherNotions.DualGraph.HasCubes G β`: cubes on the ribbons.
* `FurtherNotions.DualGraph.withCoupons G β f`: the figure with coupons on the ribbons.

## Main results

* `FurtherNotions.DualGraph.figure_eq_withCoupons`: the figure of a graph with coupons on the ribbons.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter DGGPR
open DGGPR.Spanning (axisPoints)
open FurtherTheory.Orbifold (ShowsIn)

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- On every ribbon of the graph `G` there is a cube `β r` in which the graph is one strand, and
the cubes are disjoint. -/
structure HasCubes (G : CobordismGraph (S := S) (S' := S') W)
    (β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier) : Prop where
  isOrientedCube : ∀ r, IsOrientedCube W.orientation (β r)
  disjoint : Pairwise (Function.onFun Disjoint fun r => β r '' Icc 0 1)
  exists_mem : ∀ r, ∃ h, ∃ u ∈ Icc (0 : ℝ) 1, G.diagram.strand r u ∈ openCube ∧
    G.chart h (G.diagram.strand r u) ∈ β r '' Icc 0 1
  part_eq : ∀ r, ManifoldFigure.part G.figure (β r '' Icc 0 1) =
    Figure.image (𝓡∂ (2 + 1)) (β r)
      (RibbonDiagramB.id (FreeMonoidalCategory.of (G.diagram.colouring.ribbon r, true))).figure

variable {G : CobordismGraph (S := S) (S' := S') W}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier}

/-- The figure of the graph `G` with the coupon `f r` on every ribbon `r`, in the cube `β r`. -/
def withCoupons (G : CobordismGraph (S := S) (S' := S') W)
    (β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier)
    (f : ∀ r, G.diagram.colouring.ribbon r ⟶ G.diagram.colouring.ribbon r) :
    BordismFigure C W.carrier :=
  ({z ∈ G.figure.1 | ∀ r, ∀ t ∈ Ioo (7 / 12 : ℝ) (2 / 3), z.1 ≠ β r (1 / 2, 1 / 2, t)},
    G.figure.2 ∪ {w | ∃ r, w.2 = Arrow.mk (f r) ∧
      IsSameCoupon (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square) w.1})

/-- No coupon of the graph meets the cubes. -/
theorem HasCubes.notMem (hβ : HasCubes G β) {w : (unitSquare → W.carrier) × Arrow C}
    (hw : w ∈ G.figure.2) (q : unitSquare) (r) : w.1 q ∉ β r '' Icc 0 1 := fun h => by
  obtain ⟨_, h', -⟩ := (congrArg Prod.snd (hβ.part_eq r)).subset ⟨hw, w.1 q, mem_range_self q, h⟩
  exact h'.elim

/-- **The figure of a graph with coupons on the ribbons.** -/
theorem figure_eq_withCoupons (hβ : HasCubes G β)
    {f : ∀ r, G.diagram.colouring.ribbon r ⟶ G.diagram.colouring.ribbon r}
    {H : CobordismGraph (S := S) (S' := S') W}
    (hH : ShowsIn G β (a := fun r => (G.diagram.colouring.ribbon r, true))
      (fun r => RibbonDiagramB.coupon _ _ (f r)) H) :
    H.figure = withCoupons G β f := by
  have hax : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    fun t ht => mem_Icc_space_iff.2 ⟨by norm_num, by norm_num, ht⟩
  have hpart : ∀ r, ManifoldFigure.part H.figure (β r '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) (β r)
        (axisPoints (G.diagram.colouring.ribbon r, true) (Icc 0 (7 / 12) ∪ Icc (2 / 3) 1),
          {(slab ∘ unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk (f r))}) := fun r =>
    (hH.1 r).trans (congrArg _ (threeFigure_coupon (f r)))
  have hout := hH.2
  have hdis : ∀ {r r' x}, x ∈ β r '' Icc 0 1 → x ∈ β r' '' Icc 0 1 → r = r' :=
    fun {r r' x} h h' => by
      by_contra hne
      exact Set.disjoint_left.1 (hβ.disjoint hne) h h'
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · by_cases hz : ∃ r, z.1 ∈ β r '' Icc 0 1
    · obtain ⟨r, hr⟩ := hz
      have h1 := Set.ext_iff.1 (congrArg Prod.fst (hpart r)) z
      have h2 := mem_figure_iff_of_part_eq (hβ.part_eq r) z
      constructor
      · intro hz
        obtain ⟨_, ⟨t, ht, x, hx, y, hy, v, rfl⟩, rfl⟩ := h1.1 ⟨hz, hr⟩
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rcases ht with ht | ht
          · exact ⟨ht.1, by linarith [ht.2]⟩
          · exact ⟨by linarith [ht.1], ht.2⟩
        refine ⟨(h2.2 ⟨_, ⟨t, ht', x, hx, y, hy, v, rfl⟩, rfl⟩).1, fun r' t' ht₁ e => ?_⟩
        have ht₁' : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
        obtain rfl := hdis hr ⟨_, hax t' ht₁', e.symm⟩
        have e' := (hβ.isOrientedCube r).2.2 (hax t ht') (hax t' ht₁') e
        simp only [Prod.mk.injEq, true_and] at e'
        rcases ht with ht | ht
        · linarith [ht.2, ht₁.1]
        · linarith [ht.1, ht₁.2]
      · rintro ⟨hz, hgap⟩
        obtain ⟨_, ⟨t, ht, x, hx, y, hy, v, rfl⟩, rfl⟩ := h2.1 ⟨hz, hr⟩
        refine (h1.2 ⟨_, ⟨t, ?_, x, hx, y, hy, v, rfl⟩, rfl⟩).1
        by_contra h
        rw [mem_union, not_or] at h
        exact hgap r t ⟨lt_of_not_ge fun h' => h.1 ⟨ht.1, h'⟩,
          lt_of_not_ge fun h' => h.2 ⟨h', ht.2⟩⟩ rfl
    · have h1 := Set.ext_iff.1 (congrArg Prod.fst hout) z
      have hz' : z.1 ∈ (⋃ r, β r '' Icc 0 1)ᶜ := fun h => hz (mem_iUnion.1 h)
      constructor
      · intro h
        refine ⟨(h1.1 ⟨h, hz'⟩).1, fun r t ht e => hz ⟨r, _, hax t ?_, e.symm⟩⟩
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact fun h => (h1.2 ⟨h.1, hz'⟩).1
  · let q₀ : unitSquare := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
    have h1 := Set.ext_iff.1 (congrArg Prod.snd hout) w
    constructor
    · intro hw
      by_cases hr : ∃ r q, w.1 q ∈ β r '' Icc 0 1
      · obtain ⟨r, q, hr⟩ := hr
        obtain ⟨_, rfl, h2, h3⟩ :=
          (congrArg Prod.snd (hpart r)).subset ⟨hw, w.1 q, mem_range_self q, hr⟩
        exact Or.inr ⟨r, h2, h3⟩
      · push Not at hr
        exact Or.inl (h1.1 ⟨hw, w.1 q₀, mem_range_self q₀, fun h => by
          obtain ⟨r, h⟩ := mem_iUnion.1 h
          exact hr r q₀ h⟩).1
    · rintro (hw | ⟨r, h2, h3⟩)
      · exact (h1.2 ⟨hw, w.1 q₀, mem_range_self q₀, fun h => by
          obtain ⟨r, h⟩ := mem_iUnion.1 h
          exact hβ.notMem hw q₀ r h⟩).1
      · exact ((congrArg Prod.snd (hpart r)).superset ⟨_, rfl, h2, h3⟩).1

end FurtherNotions.DualGraph

end
