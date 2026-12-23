import Canon.FactorizationHomology.Manifold
import Canon.Other.Proofs.Manifold.Finitary

/-!
# Finitary manifolds

A finitary `n`-manifold has a finite open cover all of whose non-empty intersections are
homeomorphic to `ℝⁿ`.  In `FactorizationHomology.IsFinitaryManifold` the cover is indexed by
`Fin m`, and in `Canon.IsFinitaryManifold` by any finite type; this makes no difference.

## Main results

* `Published.Links.Manifold.isFinitaryManifold_iff`: the two notions agree.
-/

open TopologicalSpace

namespace Published.Links.Manifold

/-- **The finitary manifolds agree**: a topological space is a finitary `n`-manifold in the sense of
`Canon.IsFinitaryManifold` exactly when it is one in the sense of
`FactorizationHomology.IsFinitaryManifold`. -/
theorem isFinitaryManifold_iff (n : ℕ) (M : Type*) [TopologicalSpace M] :
    Canon.IsFinitaryManifold n M ↔ FactorizationHomology.IsFinitaryManifold n M := by
  have hinf {ι : Type} (U : ι → Opens M) (s : Finset ι) :
      ((s.inf U : Opens M) : Set M) = ⋂ i ∈ s, (U i : Set M) := by
    rw [Opens.coe_finset_inf, Finset.inf_eq_iInf]
    rfl
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ι, _, U, hU, h⟩
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ⟨Fintype.card ι, U ∘ e.symm, (e.symm.iSup_comp (g := U)).trans hU, fun s hs hne => ?_⟩
    have hset : ((s.map e.symm.toEmbedding).inf U : Opens M) = s.inf (U ∘ e.symm) :=
      Finset.inf_map ..
    rw [← hinf, ← hset] at hne ⊢
    exact h _ (hs.map) hne
  · rintro ⟨m, U, hU, h⟩
    refine ⟨Fin m, inferInstance, U, hU, fun s hs hne => ?_⟩
    rw [hinf] at hne ⊢
    exact h s hs hne

end Published.Links.Manifold
