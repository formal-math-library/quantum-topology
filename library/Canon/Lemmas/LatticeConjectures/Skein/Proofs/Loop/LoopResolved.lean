/-
A loop beside a state moved into the body, as one graph of the core.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.UnionIsotopy
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MovedEnd
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Moves

/-!
# A loop beside a state resolved in the body

A loop moved off the state of a thickened graph into the body is united with it: the union of
the state and the loop is isotopic in the body to the graph of the state beside the moved loop,
whose data lie in the core.

## Main results

* `LatticeConjectures.Skein.ThickGraph.image_movedLoop_one_subset_core`: the moved loop ends in
  the core.
* `LatticeConjectures.Skein.isLooseIsotopic_unionShape`: an isotopy off a graph of space data,
  united with it, ends at the union of the data.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}

/-- **The moved loop ends in the core.** -/
theorem image_movedLoop_one_subset_core (p : P) :
    Set.range (G.movedLoop L p 1) ⊆ G.core := by
  rintro _ ⟨θ, rfl⟩
  rcases movedLoop_one_mem (G := G) (L := L) p θ with h | h
  · obtain ⟨v, q, hq, e⟩ := mem_iUnion.1 h
    exact e ▸ G.vertexMap_mem_core hq.1
  · obtain ⟨a, q, ⟨hq₁, hq₂⟩, e⟩ := mem_iUnion.1 h
    exact e ▸ G.bandMap_mem_core ⟨⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩, hq₂⟩

end ThickGraph

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **An isotopy off a graph of space data, united with it.** If a graph `K` is isotopic in `U`
off the graph `T` to the graph of the data `R`, then the union of `T` and `K` is isotopic in `U`
to a graph of the union of the data of `T` and `R`, which is loose in every set that holds
both. -/
theorem isLooseIsotopic_unionShape {U W : Set (ℝ × ℝ × ℝ)} {S R : Shape C}
    {T K K' : InManifold C spaceManifoldOrientation} (hT : IsSpaceShape W T S)
    (hK' : IsSpaceShape W K' R) (hK : K.support ⊆ U \ T.support) (hTU : T.support ⊆ U)
    (h : IsLooseIsotopic (U \ T.support) K K') :
    IsLooseIsotopic U (unionGraph T K) (unionGraph T K') ∧
      IsSpaceShape W (unionGraph T K') (unionShape S R) := by
  have hK'U : K'.support ⊆ U \ T.support := h.support_subset_iff.1 hK
  have hd : Disjoint T.support K'.support := disjoint_right.2 fun x hx => (hK'U hx).2
  refine ⟨?_, isLoose_unionShape hT.isLoose hK'.isLoose ?_, ?_, ?_⟩
  · rw [unionGraph_comm (disjoint_right.2 fun x hx => (hK hx).2), unionGraph_comm hd]
    exact (h.unionGraph disjoint_sdiff_left).mono (union_subset sdiff_subset hTU)
  · rw [support_of_figure_eq hT.figure_eq, support_of_figure_eq hK'.figure_eq, image_id,
      image_id] at hd
    exact hd
  · rw [shapePoints_unionShape]
    exact union_subset hT.subset hK'.subset
  · rw [figure_unionGraph hd, hT.figure_eq, hK'.figure_eq, shapeFigure_unionShape,
      Figure.image_sup]

end LatticeConjectures.Skein
