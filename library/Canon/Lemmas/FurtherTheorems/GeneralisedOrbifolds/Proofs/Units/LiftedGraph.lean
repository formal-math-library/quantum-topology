/-
Graphs in bordisms with chosen colours over their colours.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Fillings
import Canon.DefectTQFT.Proofs.RT.Recolour.LiftColours

/-!
# Graphs with chosen colours

Let `G : B ⥤ C` be full and carry products, the unit and duals, with a section `s` on objects.  A
graph coloured by `C` in a bordism has one coloured by `B` over it: the ribbons and the marked
points take the colours chosen by `s`.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.liftGraph`: the graph.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.mapFigure_liftGraph`: its image is the given graph.
* `FurtherTheorems.GeneralisedOrbifolds.fst_figure_liftGraph`, `mapArrow_coupon_liftGraph`: its ribbons
  have the chosen colours, and the colours of its coupons lie over the given ones.
-/

open CategoryTheory DefectTQFT.RT.Recolour DGGPR MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein (IsStrictOnObjects mapFigure mapSpaceFigure)

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {B : Type u} {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C]
  {s : C → B}

/-- The chosen colours of the free ribbons are those of the points of the faces. -/
theorem eq_of_mem_liftBoundary {A A' : Boundary C} (D : Diagram A A')
    {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × B × Bool}
    (ha : a ∈ (if top then liftBoundary s A' else liftBoundary s A).pts)
    (he : (a.1.1, a.1.2, level top) = D.strand b.1 (level b.2)) :
    s (D.colouring.ribbon b.1) = a.2.2.1 := by
  obtain ⟨top', a', ha', hc, -, hv⟩ := D.free_end b hb
  have hpt : (a'.1.1, a'.1.2, level top') = (a.1.1, a.1.2, level top) := hv.1.symm.trans he.symm
  simp only [Prod.mk.injEq] at hpt
  obtain rfl := RibbonGraphB.Diagram.level_inj hpt.2.2
  cases top' <;> obtain ⟨a₀, ha₀, rfl⟩ := ha
  · rw [A.position_injective _ ha' _ ha₀ (Prod.ext hpt.1 hpt.2.1)] at hc
    exact congrArg s hc
  · rw [A'.position_injective _ ha' _ ha₀ (Prod.ext hpt.1 hpt.2.1)] at hc
    exact congrArg s hc

variable [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] {G : B ⥤ C} [G.Full]
  (hG : IsStrictOnObjects G) (hs : ∀ c, G.obj (s c) = c) {S S' : DecoratedSurface C}
  {W : BordismB S.surface S'.surface} (M : CobordismGraph (S := S) (S' := S') W)

/-- A graph with the chosen colours over its colours. -/
def liftGraph : CobordismGraph (S := liftSurface s S) (S' := liftSurface s S') W where
  bottom := liftBoundary s M.bottom
  top := liftBoundary s M.top
  diagram := liftDiagram hG M.diagram (fun r => s (M.diagram.colouring.ribbon r)) (fun _ => hs _)
    (mapPt_liftBoundary hs M.bottom) (mapPt_liftBoundary hs M.top)
    fun _ hb top _ => eq_of_mem_liftBoundary M.diagram hb top
  nhd := M.nhd
  chart := M.chart
  isOpen_nhd := M.isOpen_nhd
  support_subset_nhd := M.support_subset_nhd
  contMDiffOn_chart := M.contMDiffOn_chart
  injOn_chart := M.injOn_chart
  preservesAt_chart := M.preservesAt_chart
  bottom_end := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, h, hc, hrest⟩ := M.bottom_end a ha
    exact ⟨liftMark s p, mem_image_of_mem _ hp, h, congrArg s hc, hrest⟩
  marks_bottom := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, h, hc, hrest⟩ := M.marks_bottom p hp
    exact ⟨_, mem_image_of_mem _ ha, h, congrArg s hc, hrest⟩
  top_end := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, h, hc, hrest⟩ := M.top_end a ha
    exact ⟨liftMark s p, mem_image_of_mem _ hp, h, congrArg s hc, hrest⟩
  marks_top := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha, h, hc, hrest⟩ := M.marks_top p hp
    exact ⟨_, mem_image_of_mem _ ha, h, congrArg s hc, hrest⟩

/-- The image of the graph is the given one. -/
theorem mapFigure_liftGraph : mapFigure G (liftGraph hG hs M).figure = M.figure := by
  change mapFigure G (⨆ h : M.nhd.Nonempty, _) = ⨆ h : M.nhd.Nonempty, _
  by_cases hn : M.nhd.Nonempty
  · rw [iSup_pos hn, iSup_pos hn, LatticeConjectures.Skein.mapFigure_image]
    refine congrArg (Figure.image _ _) ?_
    have e : mapSpaceFigure G (liftGraph hG hs M).diagram.figure = M.diagram.figure :=
      mapSpaceFigure_liftDiagram hG M.diagram _ (fun _ => hs _) (mapPt_liftBoundary hs M.bottom)
        (mapPt_liftBoundary hs M.top) fun _ hb top _ => eq_of_mem_liftBoundary M.diagram hb top
    refine Eq.trans ?_ (congrArg
      (fun F : Figure C => (({z ∈ F.1 | z.1 ∈ openCube}, F.2) : Figure C)) e)
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
    · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hc⟩
    · rintro ⟨⟨y, hy, rfl⟩, hc⟩
      exact ⟨y, ⟨hy, hc⟩, rfl⟩
  · have : IsEmpty M.nhd.Nonempty := ⟨hn⟩
    rw [iSup_of_empty, iSup_of_empty]
    exact Prod.ext (image_empty _) (image_empty _)

/-- The ribbons of the graph have the chosen colours. -/
theorem fst_figure_liftGraph : (liftGraph hG hs M).figure.1 =
    (fun z => ⟨z.1, z.2.1, z.2.2.1, s z.2.2.2⟩) '' M.figure.1 := by
  refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
  · obtain ⟨h, _, ⟨r, x, hx, a, ha, b, hb, c, rfl⟩, hc, rfl⟩ :=
      ((liftGraph hG hs M).mem_figure_fst_iff z).1 hz
    exact ⟨_, (M.mem_figure_fst_iff _).2 ⟨h, _, ⟨r, x, hx, a, ha, b, hb, c, rfl⟩, hc, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, _, ⟨r, x, hx, a, ha, b, hb, c, rfl⟩, hc, rfl⟩ := (M.mem_figure_fst_iff y).1 hy
    exact ((liftGraph hG hs M).mem_figure_fst_iff _).2
      ⟨h, _, ⟨r, x, hx, a, ha, b, hb, c, rfl⟩, hc, rfl⟩

/-- The colours of the coupons lie over the given ones. -/
theorem mapArrow_coupon_liftGraph (c : Fin M.diagram.graph.coupons) :
    G.mapArrow.obj (Arrow.mk ((liftGraph hG hs M).diagram.colouring.coupon c)) =
      Arrow.mk (M.diagram.colouring.coupon c) := by
  have hbase : ∀ top, G.obj (M.diagram.graph.baseColour
      (fun r => s (M.diagram.colouring.ribbon r)) c top) =
        M.diagram.graph.baseColour M.diagram.colouring.ribbon c top := fun top =>
    (hG.obj_baseColour M.diagram.graph _ c top).trans
      (congrArg (M.diagram.graph.baseColour · c top) (funext fun _ => hs _))
  exact (congrArg Arrow.mk (G.map_preimage _)).trans (Arrow.ext (hbase false) (hbase true) rfl)

end FurtherTheorems.GeneralisedOrbifolds

end
