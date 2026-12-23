/-
Mutation of a seed with a family of columns.
-/
import Canon.Lemmas.Cluster.FiniteType.Confluence
import Canon.Lemmas.Links.Proofs.Cluster.FrameStep

/-!
# Mutation of a seed with a family of columns

A step `Cluster.MutationSystem.step` mutates a seed together with a family of integer column
vectors. On the extended exchange matrix, with the exchange matrix of the seed in the upper rows and
the column vectors in the lower ones, it is the mutation `Cluster.matrixMutation` as long as the
column of the direction has no entries of different signs, as for the `c`-vectors of a seed.

## Main results

* `Published.Links.MutationSystemStep.step_iff`: the columns for which the two agree.
* `Published.Links.MutationSystemStep.step_of_frame`: they agree on frames of roots.
* `Published.Links.MutationSystemStep.exists_step_ne`: for other columns they may differ.
-/

namespace Published.Links.MutationSystemStep

open _root_.Cluster Matrix

variable {ι S : Type*} [DecidableEq ι] (Y : MutationSystem ι S)

/-- The extended exchange matrix of a seed with a family of columns. -/
def extendedMatrix (x : S × (ι → ι → ℤ)) : Matrix (ι ⊕ ι) ι ℤ :=
  fromRows (Y.matrix x.1) (of x.2)ᵀ

/-- The extended exchange matrix of a step. -/
theorem extendedMatrix_step (x : S × (ι → ι → ℤ)) (k : ι) :
    extendedMatrix Y (Y.step x k) = Cluster.extend (frameStep (Y.matrix x.1, x.2) k) := by
  simp [extendedMatrix, Cluster.extend, MutationSystem.step, frameStep, Y.matrix_mutate]

/-- **Mutation of a seed with columns.**  A step `Cluster.MutationSystem.step` in the direction `k`
mutates the seed, and it mutates its extended exchange matrix by `Cluster.matrixMutation` exactly
when the column `k` has no two entries of different signs or the row `k` of the exchange matrix
vanishes off the diagonal. -/
theorem step_iff (x : S × (ι → ι → ℤ)) (k : ι) :
    ((Y.step x k).1 = Y.mutate x.1 k ∧
      extendedMatrix Y (Y.step x k) = matrixMutation Sum.inl (extendedMatrix Y x) k) ↔
      (∀ i, 0 ≤ x.2 k i) ∨ (∀ i, x.2 k i ≤ 0) ∨ ∀ j, j ≠ k → Y.matrix x.1 k j = 0 := by
  rw [extendedMatrix_step, ← Cluster.frameStep_iff]
  exact and_iff_right rfl

variable {Y}

/-- On frames of roots, which contain the frames of `c`-vectors in finite type, a step
`Cluster.MutationSystem.step` mutates the extended exchange matrix by `Cluster.matrixMutation`. -/
theorem step_of_frame [Fintype ι] {M : PosCartan ι} {r : ι → ℕ} {x : S × (ι → ι → ℤ)}
    (h : M.Frame r (Y.matrix x.1) x.2) (k : ι) :
    extendedMatrix Y (Y.step x k) = matrixMutation Sum.inl (extendedMatrix Y x) k := by
  rw [extendedMatrix_step]
  exact Cluster.frameStep_of_frame h k

/-- A seed with an entry `b k j ≠ 0` off the diagonal has a family of columns for which the step in
the direction `k` does not mutate the extended exchange matrix by `Cluster.matrixMutation`. -/
theorem exists_step_ne {s : S} {j k : ι} (hjk : j ≠ k) (h : Y.matrix s k j ≠ 0) :
    ∃ c : ι → ι → ℤ, extendedMatrix Y (Y.step (s, c) k) ≠
      matrixMutation Sum.inl (extendedMatrix Y (s, c)) k := by
  refine ⟨fun _ => Pi.single k 1 - Pi.single j 1, fun he => ?_⟩
  rcases (step_iff Y _ k).1 ⟨rfl, he⟩ with h1 | h1 | h1
  · simpa [hjk] using h1 j
  · simpa [hjk.symm] using h1 k
  · exact h (h1 j hjk)

end Published.Links.MutationSystemStep
