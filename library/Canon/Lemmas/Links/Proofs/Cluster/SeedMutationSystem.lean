import Canon.Lemmas.Cluster.SemifieldSeed.MutationSystem
import Canon.Published.Cluster.SeedRelabelling

/-!
# Relabelled seeds and the mutation system of seeds

The library has two names for the seed with permuted labels, `Published.Cluster.relabel` and
`Cluster.SemifieldSeed.relabel`; they are equal. `Cluster.SemifieldSeed.mutationSystem` packs the
seeds with coefficients in a semifield together with their exchange matrices, their mutation
`Cluster.SemifieldSeed.mutate` and these relabellings. It is determined by the three operations.

## Main results

* `Published.Links.SeedMutationSystem.relabel_eq`: the two relabelled seeds are equal.
* `Published.Links.SeedMutationSystem.eq_mutationSystem_iff`: the mutation system of seeds is the one
  whose operations are the exchange matrix, the mutation and the relabelling of seeds.
-/

namespace Published.Links.SeedMutationSystem

open ClusterAlgebra _root_.Cluster

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*}

/-- The seed `Cluster.SemifieldSeed.relabel` with permuted labels is the seed
`Published.Cluster.relabel`, for every seed and every permutation of its labels. -/
theorem relabel_eq (σ : Equiv.Perm ι) (S : SemifieldSeed P F ι) :
    SemifieldSeed.relabel σ S = Cluster.relabel S σ :=
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- The mutation system `Cluster.SemifieldSeed.mutationSystem` consists of the seeds with their
exchange matrices `B`, their mutation `Cluster.SemifieldSeed.mutate` and their relabelling
`Published.Cluster.relabel`, and it is the only mutation system on seeds with these operations. -/
theorem eq_mutationSystem_iff (Y : MutationSystem ι (SemifieldSeed P F ι)) :
    Y = SemifieldSeed.mutationSystem P F ι ↔
      (∀ S, Y.matrix S = S.B) ∧ (∀ S k, Y.mutate S k = S.mutate k) ∧
        ∀ σ S, Y.relabel σ S = Cluster.relabel S σ := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨matrix, mutate, relabel, _, _, _, _, _, _, _, _⟩ := Y
    obtain rfl : matrix = SemifieldSeed.B := funext h₁
    obtain rfl : mutate = SemifieldSeed.mutate := funext fun S => funext (h₂ S)
    obtain rfl : relabel = SemifieldSeed.relabel := funext fun σ => funext (h₃ σ)
    rfl

end Published.Links.SeedMutationSystem
