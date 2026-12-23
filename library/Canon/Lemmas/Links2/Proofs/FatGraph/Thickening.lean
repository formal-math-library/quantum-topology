/-
The surface of a fat graph of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Graph.RealizationEquiv
import Canon.Lemmas.Links2.Graph.Thickening
import Canon.Lemmas.Links2.Proofs.FatGraph.Space
import Canon.Lemmas.Links2.Proofs.Surface.FatGraph

/-!
# The surface of a fat graph

In the proofs and officially the open surface of a fat graph is glued from half-infinite strips on
the left of the oriented edges, and the graph is its spine.

## Main results

* `Published2.Links.FatGraph.thickeningHomeomorph`: the surfaces agree.
* `Published2.Links.FatGraph.thickeningHomeomorph_toThickening`: the spines agree.
-/

open unitInterval NNReal

noncomputable section

namespace Published2.Links.FatGraph

open FatGraphMap (graph)
open SurfaceFatGraph (toFatGraph)
open Published2.FatGraph.Thickening (strip strip_zero strip_one exists_eq continuous_strip)

variable (G : Surface.FatGraph)

/-- The graph of a fat graph and the official fat graph have the same realization. In the official
fat graph the link named after a dart runs to the tail of the dart. -/
def renameHomeomorph :
    Graph.Realization (graph G) ≃ₜ Graph.Realization (toFatGraph G).toLinkGraph :=
  Graph.Realization.homeomorphOfEquiv (Equiv.refl _)
    (Function.Involutive.toPerm G.τ G.τ_τ) (fun _ => rfl) fun _ => rfl

/-- The space of a fat graph of the proofs and the realization of the official fat graph. -/
def spineHomeomorph : G.Space ≃ₜ Graph.Realization (toFatGraph G).toLinkGraph :=
  (spaceHomeomorph G).trans (renameHomeomorph G)

/-- The homeomorphism on the points of a dart. -/
theorem spineHomeomorph_mk (d : G.Dart) (t : I) :
    spineHomeomorph G (Surface.FatGraph.Space.mk d t) =
      Graph.Realization.edgePoint (toFatGraph G).toLinkGraph (G.τ d) t :=
  rfl

/-- In the official fat graph of a fat graph of the proofs every vertex meets a link. -/
instance : IsEmpty {v // ∀ e, (toFatGraph G).target e ≠ v} :=
  ⟨fun v => v.2 _ (Quotient.out_eq v.1)⟩

/-- The map between the surfaces, with the same strip on the left of every dart. -/
def thickeningMap : C(G.Thickening, Published2.FatGraph.Thickening (toFatGraph G)) where
  toFun := Quot.lift (fun p => strip (toFatGraph G) (G.τ p.1) p.2.1 p.2.2) <| by
    rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
    · show strip _ _ _ _ = strip _ _ _ _
      rw [strip_zero, strip_zero]
      exact congrArg _ (Graph.Realization.edgePoint_reverse (G.τ d) t).symm
    · exact strip_one _ _
  continuous_toFun := continuous_quot_lift _
    (continuous_prod_of_discrete_left.2 fun d => continuous_strip (G.τ d))

/-- The map between the surfaces preserves the spines. -/
theorem thickeningMap_toThickening (x : G.Space) :
    thickeningMap G (G.toThickening x) =
      Published2.FatGraph.spine (toFatGraph G) (spineHomeomorph G x) := by
  obtain ⟨⟨d, t⟩, rfl⟩ := Quot.exists_rep x
  exact strip_zero _ _

/-- **The surfaces agree**: the open surface of a fat graph in the proofs is the official one, with
the same strip on the left of every dart. -/
def thickeningHomeomorph : G.Thickening ≃ₜ Published2.FatGraph.Thickening (toFatGraph G) where
  toFun := thickeningMap G
  invFun := Published2.FatGraph.Thickening.lift
    (G.toThickening.comp ⟨_, (spineHomeomorph G).symm.continuous⟩)
    (fun d => ⟨fun p => Surface.FatGraph.Thickening.mk (G.τ d) p.1 p.2,
      continuous_quot_mk.comp (by fun_prop)⟩)
    isEmptyElim (fun _ _ => rfl)
    (fun d y => (Quot.sound (.side (G.τ d) y)).trans (by
      rw [Surface.FatGraph.next, G.τ_τ]
      exact congrArg (Surface.FatGraph.Thickening.mk · 0 y) (G.τ_τ _).symm))
    isEmptyElim
  left_inv x := by
    obtain ⟨⟨d, t, y⟩, rfl⟩ := Quot.exists_rep x
    exact congrArg (Surface.FatGraph.Thickening.mk · t y) (G.τ_τ d)
  right_inv x := by
    rcases exists_eq x with ⟨p, rfl⟩ | ⟨d, t, y, rfl⟩ | ⟨v, -⟩
    · obtain ⟨q, rfl⟩ := (spineHomeomorph G).surjective p
      exact (congrArg (fun q => thickeningMap G (G.toThickening q))
        ((spineHomeomorph G).symm_apply_apply q)).trans (thickeningMap_toThickening G q)
    · exact congrArg (strip (toFatGraph G) · t y) (G.τ_τ d)
    · exact isEmptyElim v
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- **The spines agree**: the inclusion of a fat graph into its surface is the same in the proofs
and officially. -/
theorem thickeningHomeomorph_toThickening (x : G.Space) :
    thickeningHomeomorph G (G.toThickening x) =
      Published2.FatGraph.spine (toFatGraph G) (spineHomeomorph G x) :=
  thickeningMap_toThickening G x

end Published2.Links.FatGraph
