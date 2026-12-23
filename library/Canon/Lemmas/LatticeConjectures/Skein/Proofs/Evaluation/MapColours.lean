/-
Colours of ribbon graphs carried along a functor.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.RibbonGraph.MapColours

/-!
# Colours carried along a functor

A functor that carries the tensor product, the unit and the right duals to those of its target
on objects, as the embedding of a braided category into its centre does, carries loose data and
ribbon graphs of one category to those of the other.

## Main definitions

* `LatticeConjectures.Skein.mapShape`, `LatticeConjectures.Skein.mapFamily`: loose data and loose
  families with the colours carried along.

## Main results

* `LatticeConjectures.Skein.shapeFigure_mapShape`: the figure commutes with carrying the colours
  along.
* `LatticeConjectures.Skein.exists_mapGraph`: ribbon graphs with the colours carried along.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold

universe v u v' u'

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {F : C ⥤ V} (hF : IsStrictOnObjects F)

/-- Loose data with the colours carried along the functor. -/
def mapShape (S : Shape C) : Shape V :=
  Shape.mk S.graph (mapColouring hF S.colouring) S.strand S.framing S.plaque

/-- Carried loose data have the same points. -/
theorem shapePoints_mapShape (S : Shape C) : shapePoints (mapShape hF S) = shapePoints S :=
  rfl

/-- The figure of carried loose data is the carried figure. -/
theorem shapeFigure_mapShape (S : Shape C) :
    shapeFigure (mapShape hF S) = mapSpaceFigure F (shapeFigure S) := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨c, rfl⟩, Prod.ext rfl (mapColouring_arrow hF _ c).symm⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, Prod.ext rfl (mapColouring_arrow hF _ c)⟩

/-- Carried loose data are loose. -/
theorem isLoose_mapShape {S : Shape C} (h : S.IsLoose) : (mapShape hF S).IsLoose :=
  ⟨h.closed, h.strand_contDiff, h.framing_contDiff, h.plaque_contDiff, h.framing_independent,
    h.plaque_immersion, h.annular_periodic, h.strand_injective, h.plaque_injective,
    h.strand_plaque, h.legs_attached⟩

/-- A loose family with the colours carried along the functor. -/
def mapFamily (G : LooseFamily C) : LooseFamily V where
  graph := G.graph
  colouring := mapColouring hF G.colouring
  strand := G.strand
  framing := G.framing
  plaque := G.plaque
  strand_contDiff := G.strand_contDiff
  framing_contDiff := G.framing_contDiff
  plaque_contDiff := G.plaque_contDiff
  isLoose t ht := isLoose_mapShape hF (G.isLoose t ht)

/-- The data of a carried family are the carried data. -/
theorem shapeAt_mapFamily (G : LooseFamily C) (t : ℝ) :
    (mapFamily hF G).shapeAt t = mapShape hF (G.shapeAt t) :=
  rfl

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

include hF in
/-- **Ribbon graphs with the colours carried along.** -/
theorem exists_mapGraph (T : InManifold C o) :
    ∃ T' : InManifold V o, T'.figure = mapFigure F T.figure ∧ T'.support = T.support := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · refine ⟨InManifold.void o, ?_, by rw [InManifold.void_support, InManifold.void_support]⟩
    simp [InManifold.figure, InManifold.void, mapFigure]
  · obtain ⟨T', hT'⟩ := exists_looseGraph (isSpaceChart_drawing P)
      (isLoose_mapShape hF P.diagram.isLoose_shape) P.support_subset_nhd
    refine ⟨T', ?_, ?_⟩
    · rw [hT', shapeFigure_mapShape, ← mapFigure_image, ← figure_graph_drawing]
    · rw [support_of_figure_eq hT', shapePoints_mapShape,
        ← support_of_figure_eq (figure_graph_drawing P)]

end LatticeConjectures.Skein
