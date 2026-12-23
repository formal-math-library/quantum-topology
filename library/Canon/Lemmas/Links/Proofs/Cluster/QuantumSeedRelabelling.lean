/-
Relabelling of quantum seeds.
-/
import Canon.Lemmas.Cluster.Reordering
import Canon.Published.Cluster.Relabelling

/-!
# Relabelling of quantum seeds

## Main results

* `Published.Links.QuantumSeedRelabelling.reorder_eq_relabelQuantumSeed`: the two relabellings of a
  quantum seed are equal.
-/

namespace Published.Links.QuantumSeedRelabelling

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- **Relabelling of quantum seeds.**  For every quantum seed and every permutation of its indices
that preserves the exchangeable ones, `Cluster.QuantumSeed.reorder` is
`Published.Cluster.relabelQuantumSeed`. -/
theorem reorder_eq_relabelQuantumSeed (S : _root_.Cluster.QuantumSeed v F ex)
    (σ : Equiv.Perm ι) (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) :
    S.reorder σ hσ = Published.Cluster.relabelQuantumSeed σ hσ S :=
  rfl

end Published.Links.QuantumSeedRelabelling
