/-
Parametrised trivalent graphs dual to discs.
-/
import Canon.Lemmas.Links2.Proofs.TrivalentGraph.Embedded
import Canon.Published2.ConformalBlocks.DualGraph

/-!
# Trivalent graphs dual to discs, parametrised and unparametrised

The proofs on conformal blocks use parametrised trivalent graphs that are dual to a numbered family
of parametrised discs, `Canon.EmbeddedTrivalentGraph.IsDualTo`.  In a Hausdorff space this is the
official duality `Published2.ConformalBlocks.IsDualGraph` of the same graph and the same discs.

## Main results

* `Published2.Links.TrivalentGraph.isDualGraph_iff`: the official dual graphs of finitely many
  parametrised discs are the parametrised ones.
* `Published2.Links.TrivalentGraph.IsPresentation.isDualTo_iff`: for two descriptions of one graph
  both notions agree.
-/

open Set

namespace Published2.Links.TrivalentGraph

variable {X : Type*} [TopologicalSpace X] [T2Space X] {V E : Type*}

/-- **Duality of a graph and discs.** Let `Γ` be a parametrised trivalent graph in a Hausdorff
space, given without parameters by the vertices `vert`, the edges `edge` and the incidences `ends`.
Then `Γ` is dual to the discs `d i`, the edge `φ i` passing through the disc `d i`, exactly when the
graph is dual, in the official sense, to the family that has for every edge the disc of this
edge. -/
theorem IsPresentation.isDualTo_iff {Γ : Canon.EmbeddedTrivalentGraph X} {ends : V → Fin 3 → E}
    {vert : V → X} {edge : E → Set X} {a : V ≃ Fin Γ.numVertices} {b : E ≃ Fin Γ.numEdges}
    {s : V × Fin 3 → Fin Γ.numEdges × Bool} (h : IsPresentation Γ ends vert edge a b s) {n : ℕ}
    (d : Fin n → Canon.openUnitDisc → X) (φ : Fin n ≃ Fin Γ.numEdges) :
    Γ.IsDualTo d φ ↔ ConformalBlocks.IsDualGraph ends vert edge
      fun e => range (d (φ.symm (b e))) := by
  have hφ : ∀ e, φ (φ.symm (b e)) = b e := fun e => φ.apply_symm_apply _
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h.isTrivalentGraph fun _ => isSimpleClosedCurve_range Γ, fun e => ?_,
      fun e e' hne => ?_⟩
    · have := h₁ (φ.symm (b e))
      rwa [hφ, h.range_edge, inter_comm] at this
    · have := h₂ (φ.symm (b e')) (φ.symm (b e)) fun he =>
        hne (b.injective (φ.symm.injective he))
      rw [hφ, h.range_edge] at this
      exact this.symm
  · rintro ⟨-, h₁, h₂⟩
    have hb : ∀ i, edge (b.symm (φ i)) = range (Γ.edge (φ i)) := fun i => by
      rw [← h.range_edge, b.apply_symm_apply]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have := h₁ (b.symm (φ i))
      beta_reduce at this
      rwa [hb, b.apply_symm_apply, φ.symm_apply_apply, inter_comm] at this
    · have := h₂ (b.symm (φ j)) (b.symm (φ i)) fun he => hij (φ.injective (b.symm.injective he))
      beta_reduce at this
      rw [hb, b.apply_symm_apply, φ.symm_apply_apply] at this
      exact this.symm

/-- **Finite graphs dual to discs.** In a Hausdorff space the vertices `vert`, the edges `edge` and
the incidences `ends` are a trivalent graph dual to the discs `d e`, in the official sense, exactly
when they are those of a parametrised trivalent graph that is dual to these discs. -/
theorem isDualGraph_iff [Finite V] [Finite E] {ends : V → Fin 3 → E} {vert : V → X}
    {edge : E → Set X} (d : E → Canon.openUnitDisc → X) :
    ConformalBlocks.IsDualGraph ends vert edge (fun e => range (d e)) ↔
      ∃ (Γ : Canon.EmbeddedTrivalentGraph X) (a : V ≃ Fin Γ.numVertices) (b : E ≃ Fin Γ.numEdges)
        (s : V × Fin 3 → Fin Γ.numEdges × Bool), IsPresentation Γ ends vert edge a b s ∧
        Γ.IsDualTo (fun i => d (b.symm i)) (Equiv.refl _) := by
  have key {Γ : Canon.EmbeddedTrivalentGraph X} {a : V ≃ Fin Γ.numVertices}
      {b : E ≃ Fin Γ.numEdges} {s : V × Fin 3 → Fin Γ.numEdges × Bool}
      (h : IsPresentation Γ ends vert edge a b s) :
      Γ.IsDualTo (fun i => d (b.symm i)) (Equiv.refl _) ↔
        ConformalBlocks.IsDualGraph ends vert edge fun e => range (d e) := by
    rw [h.isDualTo_iff]
    simp
  constructor
  · intro h
    obtain ⟨Γ, a, b, s, hΓ⟩ := isTrivalentGraph_iff.1 h.1
    exact ⟨Γ, a, b, s, hΓ, (key hΓ).2 h⟩
  · rintro ⟨Γ, a, b, s, hΓ, h⟩
    exact (key hΓ).1 h

end Published2.Links.TrivalentGraph
