import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.Lemmas.Links.Proofs.Cluster.Root
import Canon.Lemmas.Links.Proofs.LinearAlgebra.FiniteTypeCartan
import Canon.Lemmas.RootSystem.ADEList

/-!
# The Cartan counterpart with its symmetrizer

For a skew-symmetrizable integer matrix `B` with symmetrizer `d`, the object
`Cluster.FiniteType.Symmetrizes.posCartan` consists of the Cartan counterpart
`Matrix.cartanCounterpart` of `B` and of `d`, together with the proof that the symmetrized matrix is
positive definite. This file proves that it is the only positive definite symmetrized Cartan matrix
with these two entries, that one exists exactly when the Cartan counterpart is of finite type, and
that the Cartan datum of finite type which it stands for has the Cartan counterpart as its Cartan
matrix and `d` as its symmetrizers.

## Main results

* `Published.Links.CartanCounterpart.eq_posCartan_iff`: the two entries determine the object.
* `Published.Links.CartanCounterpart.exists_posCartan_iff`: it exists exactly in finite type.
* `Published.Links.CartanCounterpart.cartan_posCartan`: the Cartan datum that it stands for.
-/

namespace Published.Links.CartanCounterpart

open Cluster Cluster.FiniteType QuantumGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

/-- The positive definite symmetrized Cartan matrix `Cluster.FiniteType.Symmetrizes.posCartan` of a
matrix `B` with symmetrizer `d` is the one whose matrix is the Cartan counterpart
`Matrix.cartanCounterpart` of `B` and whose symmetrizer is `d`. -/
theorem eq_posCartan_iff (hB : Symmetrizes d B) (h : B.cartanCounterpart.IsFiniteTypeCartan)
    (M : PosCartan ι) : M = hB.posCartan h ↔ M.A = B.cartanCounterpart ∧ M.d = d := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · obtain ⟨A, e, _, _, _, _, _⟩ := M
    rintro ⟨rfl, rfl⟩
    rfl

/-- The matrix of a positive definite symmetrized Cartan matrix is a Cartan matrix of finite
type. -/
theorem isFiniteTypeCartan (M : PosCartan ι) : M.A.IsFiniteTypeCartan :=
  (FiniteTypeCartan.isFiniteType_iff M.A).1 (Root.equivFiniteType M).2.cartanMatrix

/-- For a matrix `B` with symmetrizer `d` there is a positive definite symmetrized Cartan matrix
that consists of the Cartan counterpart of `B` and of `d` exactly when the Cartan counterpart is of
finite type. -/
theorem exists_posCartan_iff (hB : Symmetrizes d B) :
    (∃ M : PosCartan ι, M.A = B.cartanCounterpart ∧ M.d = d) ↔
      B.cartanCounterpart.IsFiniteTypeCartan := by
  constructor
  · rintro ⟨M, hM, -⟩
    exact hM ▸ isFiniteTypeCartan M
  · exact fun h => ⟨hB.posCartan h, rfl, rfl⟩

/-- The Cartan datum of `Cluster.FiniteType.Symmetrizes.posCartan` has the Cartan counterpart
`Matrix.cartanCounterpart` as its Cartan matrix and the given symmetrizers. -/
theorem cartan_posCartan (hB : Symmetrizes d B) (h : B.cartanCounterpart.IsFiniteTypeCartan) :
    (Root.equivFiniteType (hB.posCartan h)).1.cartan = B.cartanCounterpart ∧
      ∀ i, ((Root.equivFiniteType (hB.posCartan h)).1.d i : ℤ) = d i :=
  ⟨rfl, fun i => Int.toNat_of_nonneg (hB.1 i).le⟩

end Published.Links.CartanCounterpart
