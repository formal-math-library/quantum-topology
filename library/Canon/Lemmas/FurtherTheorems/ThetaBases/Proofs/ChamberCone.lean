/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ThetaBases.Proofs.ThetaPositivity
import Canon.Lemmas.Checks.Cluster.Proofs.SignCoherence

/-!
# The cone of the g-vectors of a seed

The chamber of a seed in the cluster complex of Fock and Goncharov is described by coordinates, the
cluster chamber of Gross, Hacking, Keel and Kontsevich is the cone of the g-vectors of the seed.
Without frozen indices the two are one set.

## Main statements

* `FurtherTheorems.ThetaBases.clusterChamber_seedAfter`: the two descriptions agree.
-/

namespace FurtherTheorems.ThetaBases

open Cluster SkewSymmetrizableSeed Checks.CVectors

variable {n : ℕ} {d : Fin n → ℕ+} {ε : Matrix (Fin n) (Fin n) ℤ}
  {hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)}

/-- **The two descriptions of a chamber.** Without frozen indices the cone of the g-vectors of a
seed is its chamber in the cluster complex of Fock and Goncharov. -/
theorem clusterChamber_seedAfter (ks : List (Fin n))
    (hS : LabelledReachable (principalInitialSeed ε) (seedAfter ε ks)) :
    clusterChamber d ε hε (seedAfter ε ks) hS = fockGoncharovChamber ε
      (ks.map fun i => (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin n)))) := by
  obtain ⟨g, hg, -, hC⟩ := (thetaFunction_positivity_proved Finset.univ d ε
    fun i j _ => hε i j).1 (ks.map fun i => ⟨i, Finset.mem_univ i⟩)
  simp only [List.foldl_map] at hg
  change ∀ i, IsGVector ε ((seedAfter ε ks).1 (Fin.castAdd n i)) (g i) at hg
  rw [hC]
  ext x
  rw [mem_clusterChamber_iff hg]
  simp [funext_iff]

end FurtherTheorems.ThetaBases
