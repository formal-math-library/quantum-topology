/-
The components of the space of fixed maps to a toric threefold are its localisation graphs.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FixedSpace
import Canon.Lemmas.GromovWitten.ToricMaps.GraphSum

/-!
# The components of the space of fixed maps

The stable maps of a class other than zero that the torus of a toric threefold fixes fall into
families, one for each localisation graph with marked points on its vertices.  These families are
the connected components of the space of fixed maps, and two graphs belong to one of them exactly
when they are isomorphic, that is, when they differ by the numbers of the vertices and edges and by
the directions of the edges.

## Main definitions

* `GromovWitten.ToricTriangulation.LocalizationGraph.AreIsomorphic`: isomorphic localisation graphs
  with marked points on their vertices.

## Main results

* `GromovWitten.ToricMaps.exists_component_localizationGraph`: the components are the isomorphism
  classes of the graphs.
-/

open Function Set

noncomputable section

namespace GromovWitten

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

/-- Two localisation graphs with `n` marked points on their vertices are **isomorphic**: they differ
by the numbers of the vertices and edges and by the directions of the edges. -/
def ToricTriangulation.LocalizationGraph.AreIsomorphic (Γ : X.LocalizationGraph)
    (p : Fin n → Fin Γ.numVertices) (Γ' : X.LocalizationGraph) (p' : Fin n → Fin Γ'.numVertices) :
    Prop :=
  ∃ (v : Fin Γ.numVertices ≃ Fin Γ'.numVertices) (e : Fin Γ.numEdges ≃ Fin Γ'.numEdges)
    (t : Fin Γ.numEdges → Bool),
    (∀ i, Γ'.place (v i) = Γ.place i ∧ Γ'.genus (v i) = Γ.genus i) ∧
    (∀ k, Γ'.degree (e k) = Γ.degree k) ∧
    (∀ k b, Γ'.endVertex (e k) (b ^^ t k) = v (Γ.endVertex k b) ∧
      Γ'.endAxis (e k) (b ^^ t k) = Γ.endAxis k b) ∧
    ∀ j, p' j = v (p j)

namespace ToricMaps

open NumberedGraph
open ToricTriangulation.MapGraph (IsRenumbering)

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli

namespace NumberedGraph

/-- The curves at the vertices of a numbered graph form a connected space. -/
theorem connectedSpace_space (Γ : NumberedGraph X g n β) : ConnectedSpace Γ.Space := by
  have := fun v => StableMappingClass.Recon.connectedSpace_moduli (Γ.graph.two_lt_numPoints v)
  infer_instance

/-- **The maps with one graph form a component** of the space of fixed maps. -/
theorem range_glue (Γ : NumberedGraph X g n β) (x : Γ.Space) :
    range Γ.glue = connectedComponent (Γ.glue x) := by
  have := Γ.connectedSpace_space
  refine (isPreconnected_range Γ.glue.continuous).subset_connectedComponent (mem_range_self x)
    |>.antisymm ?_
  have h : IsClopen (range Γ.glue) :=
    ⟨(isCompact_range Γ.glue.continuous).isClosed, Γ.isOpenMap_glue.isOpen_range⟩
  exact h.connectedComponent_subset (mem_range_self x)

/-- Two localisation graphs are isomorphic when their numbered graphs differ by a renumbering. -/
theorem areIsomorphic_iff (hβ : β ≠ 0)
    {x y : Σ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β},
      Fin n → Fin Γ.1.numVertices} :
    x.1.1.AreIsomorphic x.2 y.1.1 y.2 ↔ ∃ ρ, IsRenumbering ρ
      ((equivLocalizationGraph hβ).symm x).graph ((equivLocalizationGraph hβ).symm y).graph := by
  constructor
  · rintro ⟨v, e, t, h1, h2, h3, h4⟩
    refine ⟨⟨v, e, t⟩, ⟨fun i => (h1 i).2, ?_⟩, fun i => (h1 i).1, fun k b => (h3 k b).2, h2⟩
    rintro (⟨k, b⟩ | j)
    exacts [(h3 k b).1, h4 j]
  · rintro ⟨⟨v, e, t⟩, h⟩
    exact ⟨v, e, t, fun i => ⟨h.place i, h.genus i⟩, h.degree,
      fun k b => ⟨h.slotVertex (.inl (k, b)), h.axis k b⟩, fun j => h.slotVertex (.inr j)⟩

end NumberedGraph

/-- **The components of the space of fixed maps are the localisation graphs** with marked points on
their vertices, up to isomorphism, for every class that is not zero: the component of a graph
consists of the maps that are put together along it, every component is that of a graph, and two
graphs have the same component exactly when they are isomorphic. -/
theorem exists_component_localizationGraph (hβ : β ≠ 0) :
    ∃ F : (Σ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β},
        Fin n → Fin Γ.1.numVertices) → ConnectedComponents (FixedSpace X g n β),
      Surjective F ∧ (∀ x y, F x = F y ↔ x.1.1.AreIsomorphic x.2 y.1.1 y.2) ∧
      ∀ (Γ : NumberedGraph X g n β) (C : Γ.Space),
        F (equivLocalizationGraph hβ Γ) = ConnectedComponents.mk (Γ.glue C) := by
  have h0 (Γ : NumberedGraph X g n β) : Nonempty Γ.Space := Γ.connectedSpace_space.toNonempty
  have key (Γ : NumberedGraph X g n β) (C C' : Γ.Space) :
      ConnectedComponents.mk (Γ.glue C) = ConnectedComponents.mk (Γ.glue C') := by
    rw [ConnectedComponents.coe_eq_coe, ← Γ.range_glue, ← Γ.range_glue]
  let E := equivLocalizationGraph (X := X) (g := g) (n := n) hβ
  let F := fun x => ConnectedComponents.mk ((E.symm x).glue (h0 _).some)
  have hF (Γ : NumberedGraph X g n β) (C : Γ.Space) :
      F (equivLocalizationGraph hβ Γ) = ConnectedComponents.mk (Γ.glue C) := by
    dsimp only [F, E]
    rw [Equiv.symm_apply_apply]
    exact key Γ _ C
  refine ⟨F, fun c => ?_, fun x y => ?_, hF⟩
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨Γ, C, rfl⟩ := exists_glue_eq z
    exact ⟨equivLocalizationGraph hβ Γ, hF Γ C⟩
  · rw [areIsomorphic_iff hβ]
    refine ⟨fun h => ?_, fun ⟨ρ, hρ⟩ =>
      (congrArg ConnectedComponents.mk (glue_homeomorph hρ _).symm).trans (key _ _ _)⟩
    have h := ConnectedComponents.coe_eq_coe.1 h
    rw [← range_glue, ← range_glue] at h
    obtain ⟨C, hC⟩ := h.subset (mem_range_self (h0 _).some)
    obtain ⟨ρ, hρ, -⟩ := glue_eq_glue_iff.1 hC.symm
    exact ⟨ρ, hρ⟩

end ToricMaps

end GromovWitten
