import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianCancel

/-!
# CoCartesian edges to a unit

## Main results

* `InfinityCat.IsUnitVertex.exists_edges`: an object over `⟨n⟩` with coCartesian edges to a unit over
  all maps `⟨n⟩ → ⟨1⟩`, so that all powers of the unit are itself.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- Let `t` be a unit of a coCartesian fibration over pointed finite sets.  For every `n` some
object has a coCartesian edge to `t` over each map `⟨n⟩ → ⟨1⟩`. -/
theorem IsUnitVertex.exists_edges {V : SSet.{u}} {p : V ⟶ NFin.{u}}
    (hp : IsCoCartesianFibration p) {t : V _⦋0⦌} (h : IsUnitVertex p t) (n : ℕ) :
    ∃ w, ∀ α : FinPtd.of.{u} n ⟶ FinPtd.of 1, ∃ e : SSet.Edge w t,
      IsCoCartesianEdge p e.edge ∧ p.app _ e.edge = ComposableArrows.mk₁ α := by
  obtain ⟨e, he, hc, h0⟩ := h
  let z : FinPtd.of.{u} 0 ⟶ FinPtd.of n := fun a => a.elim0
  obtain ⟨g, hg₁, hgp, hgc⟩ := hp.2 (V.δ 1 e) (ComposableArrows.mk₁ z) (by
    rw [δ_naturality_apply, he]
    exact (nerve.edgeMk z).src_eq.trans (NFin.fold.{u} 0).src_eq.symm)
  refine ⟨V.δ 0 g, fun α => ?_⟩
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hgc.exists_two_simplex e hg₁.symm (ComposableArrows.mk₂ z α)
    ((nerve.δ₂_mk₂_eq z α).trans hgp.symm)
    ((nerve.δ₁_mk₂_eq z α).trans ((congrArg ComposableArrows.mk₁
      (funext fun a => a.elim0 : z ≫ α = FinPtd.fold 0)).trans he.symm))
  refine ⟨SSet.Edge.mk (V.δ 0 σ) ?_ ?_, ?_, ?_⟩
  · rw [← hσ₂]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm
  · rw [← h0, ← hσ₁]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm
  · exact IsCoCartesianEdge.of_triangle hp.1 σ (hσ₂ ▸ hgc) (hσ₁ ▸ hc)
  · exact (SSet.δ_naturality_apply p 0 σ).trans
      ((congrArg (NFin.{u}.δ 0) hσ).trans (nerve.δ₀_mk₂_eq z α))

end InfinityCat
