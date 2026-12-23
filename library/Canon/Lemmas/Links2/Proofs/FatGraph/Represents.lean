/-
The maps of fat graphs that represent a mapping class.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.SpaceMap
import Canon.Lemmas.Links2.Proofs.FatGraph.Thickening
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Published2.GraphMap.Represents

/-!
# Maps of fat graphs that represent a mapping class

A map of a fat graph to itself represents a mapping class of a surface if the surface is that of the
fat graph and the map is homotopic in it to the restriction of a homeomorphism of the class. In the
proofs some vertices of the fat graph are marked and stand for punctures. There the fat graph is
blown up: every marked vertex becomes a circle, and the map becomes a map of the new fat graph.

## Main results

* `Published2.Links.FatGraph.blowUpMap`: the map of the blown-up fat graphs.
* `Published2.Links.FatGraph.spineMap`: the official map of graphs.
* `Published2.Links.FatGraph.represents_iff`: a map represents a mapping class in the proofs exactly
  when the official map of the blown-up graph represents it for some position of the graph.
-/

open scoped Manifold

noncomputable section

namespace Published2.Links.FatGraph

open FatGraphMap (graph graphMap)
open SurfaceFatGraph (toFatGraph)
open Surface.FatGraph

variable {G H : Surface.FatGraph}

/-- The map of the blown-up fat graphs that belongs to a map of fat graphs. -/
def blowUpMap (g : FatMap G H) : WalkMap G.blowUp H.blowUp where
  base := g.blowUpBase
  word := g.blowUpWord
  base_σ := g.blowUpBase_σ
  word_τ := by
    obtain ⟨b, hw, -⟩ := g.exists_blowUpMap
    exact hw ▸ b.word_τ
  isWalk := by
    obtain ⟨b, hw, hb⟩ := g.exists_blowUpMap
    exact hw ▸ hb ▸ b.isWalk

/-- An edge path of the graph of a fat graph, with the names of the links in the official fat graph,
where the link named after a dart runs to the tail of the dart. -/
theorem isEdgePath_map {x y : Quotient (Equiv.Perm.SameCycle.setoid G.σ)} {p : List G.Dart}
    (h : Graph.IsEdgePath (graph G) x p y) :
    Graph.IsEdgePath (toFatGraph G).toLinkGraph x (p.map G.τ) y := by
  induction p generalizing x with
  | nil => exact h
  | cons a p ih => exact ⟨h.1, ih h.2⟩

/-- The official map of graphs of a map of fat graphs, between the official fat graphs. -/
def spineMap (g : WalkMap G H) :
    GraphMap (toFatGraph G).toLinkGraph (toFatGraph H).toLinkGraph where
  onVertex := (graphMap g).onVertex
  onEdge d := (g.word (G.τ d)).map H.τ
  isEdgePath_onEdge d := by
    have h := isEdgePath_map ((graphMap g).isEdgePath_onEdge (G.τ d))
    rwa [FatGraphMap.source_graph, show (graph G).target (G.τ d) = (toFatGraph G).target d from
      congrArg (Quotient.mk _) (G.τ_τ d)] at h
  onEdge_reverse d := by
    rw [Graph.inverse, List.map_map, ← List.map_reverse]
    exact (congrArg (List.map H.τ) (g.word_τ (G.τ d))).trans (List.map_map ..)

/-- The motion along an edge path does not depend on the names of the links. -/
theorem renameHomeomorph_motion (x : Quotient (Equiv.Perm.SameCycle.setoid G.σ)) (p : List G.Dart)
    (t : ℝ) : renameHomeomorph G (Graph.motion (graph G) x p t) =
      Graph.motion (toFatGraph G).toLinkGraph x (p.map G.τ) t := by
  induction p generalizing x t with
  | nil => rfl
  | cons a p ih =>
    rw [List.map_cons, Graph.motion, Graph.motion]
    split_ifs with h
    · rfl
    · exact ih _ _

/-- The official continuous map does not depend on the names of the links. -/
theorem renameHomeomorph_realize (g : WalkMap G H) (x : Graph.Realization (graph G)) :
    renameHomeomorph H ((graphMap g).realize x) = (spineMap g).realize (renameHomeomorph G x) := by
  rcases Graph.Realization.exists_eq x with ⟨v, rfl⟩ | ⟨d, t, rfl⟩
  · rfl
  · refine (renameHomeomorph_motion _ _ _).trans ?_
    show _ = Graph.motion _ _ ((g.word (G.τ (G.τ d))).map H.τ)
      (((g.word (G.τ (G.τ d))).map H.τ).length * (t : ℝ))
    rw [G.τ_τ, List.length_map]
    rfl

/-- The continuous map of a map of fat graphs in the proofs is the official one. -/
theorem spineHomeomorph_apply {g : WalkMap G H} {F : C(G.Space, H.Space)} (hF : g.IsSpaceMap F)
    (x : G.Space) : spineHomeomorph H (F x) = (spineMap g).realize (spineHomeomorph G x) :=
  (congrArg (renameHomeomorph H) (isSpaceMap_iff.1 hF x)).trans (renameHomeomorph_realize g _)

variable {S : Type} [TopologicalSpace S]

/-- A homotopy in the surface between the map of a fat graph and the restriction of a map of the
surface is the same in the proofs and officially. -/
theorem homotopic_iff {g : WalkMap G G} {F : C(G.Space, G.Space)} (hF : g.IsSpaceMap F)
    (e : Published2.FatGraph.Thickening (toFatGraph G) ≃ₜ S) (φ : C(S, S)) :
    ((((thickeningHomeomorph G).trans e : C(G.Thickening, S)).comp G.toThickening).comp F).Homotopic
        ((φ.comp ((thickeningHomeomorph G).trans e : C(G.Thickening, S))).comp G.toThickening) ↔
      ((e : C(Published2.FatGraph.Thickening (toFatGraph G), S)).comp
          ((Published2.FatGraph.spine (toFatGraph G)).comp (spineMap g).realize)).Homotopic
        (φ.comp ((e : C(Published2.FatGraph.Thickening (toFatGraph G), S)).comp
          (Published2.FatGraph.spine (toFatGraph G)))) := by
  have h1 : (((thickeningHomeomorph G).trans e : C(G.Thickening, S)).comp G.toThickening).comp F =
      ((e : C(Published2.FatGraph.Thickening (toFatGraph G), S)).comp
        ((Published2.FatGraph.spine (toFatGraph G)).comp (spineMap g).realize)).comp
          (spineHomeomorph G : C(_, _)) :=
    ContinuousMap.ext fun x => congrArg e ((thickeningHomeomorph_toThickening G (F x)).trans
      (congrArg _ (spineHomeomorph_apply hF x)))
  have h2 : (φ.comp ((thickeningHomeomorph G).trans e : C(G.Thickening, S))).comp G.toThickening =
      (φ.comp ((e : C(Published2.FatGraph.Thickening (toFatGraph G), S)).comp
        (Published2.FatGraph.spine (toFatGraph G)))).comp (spineHomeomorph G : C(_, _)) :=
    ContinuousMap.ext fun x => congrArg (fun y => φ (e y)) (thickeningHomeomorph_toThickening G x)
  rw [h1, h2]
  refine ⟨fun h => ?_, fun h => h.comp (.refl _)⟩
  have h' := h.comp (.refl ((spineHomeomorph G).symm :
    C(Graph.Realization (toFatGraph G).toLinkGraph, G.Space)))
  rwa [ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm, ContinuousMap.comp_id,
    ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm, ContinuousMap.comp_id] at h'

/-- **Representatives agree**: a map of a fat graph to itself represents a mapping class in the
proofs exactly when the official map of the blown-up fat graph represents it for some position of
the graph in the surface. -/
theorem represents_iff [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {o : Manifold.Orientation (𝓡 2) S} {g : FatMap G G} {c : Surface.HomeoMod o (∅ : Set S)} :
    Represents g c ↔ ∃ e, (spineMap (blowUpMap g)).Represents e c := by
  constructor
  · rintro ⟨θ, φ, b, F, hφ, hw, hb, hF, h⟩
    obtain rfl : b = blowUpMap g := by
      cases b
      cases hw
      cases hb
      rfl
    refine ⟨(thickeningHomeomorph G.blowUp).symm.trans θ, φ, hφ, (homotopic_iff hF _ _).1 ?_⟩
    have hθ : (thickeningHomeomorph G.blowUp).trans ((thickeningHomeomorph G.blowUp).symm.trans θ) =
        θ := Homeomorph.ext fun x => congrArg θ (Homeomorph.symm_apply_apply _ x)
    rwa [hθ]
  · rintro ⟨e, φ, hφ, h⟩
    obtain ⟨F, hF⟩ := (blowUpMap g).exists_isSpaceMap
    exact ⟨(thickeningHomeomorph G.blowUp).trans e, φ, _, F, hφ, rfl, rfl, hF,
      (homotopic_iff hF e _).2 h⟩

end Published2.Links.FatGraph
