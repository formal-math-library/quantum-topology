import Canon.Lemmas.Links.Proofs.QuantumGroup.IrreducibleSubspace

/-!
# Families of tensors killed by all contractions

A family of tensors in the `k`-th tensor power of `ℂⁿ` is `FreeOrth.Killed` when every contraction
of two neighbouring factors with the vector of a cup datum sends all its members to `0`. The tensors
with this property form the subspace `Published.FreeOrthogonal.irreducibleSubspace`, the space of
the `k`-th irreducible corepresentation of a free orthogonal quantum group.

## Main results

* `Published.Links.KilledFamily.killed_iff`: a family is killed exactly when its members lie in this
  subspace.
* `Published.Links.KilledFamily.killed_ofAdmissible_iff`: the same for every matrix `F` that defines
  a free orthogonal quantum group.
-/

namespace Published.Links.KilledFamily

open FreeOrth Published.FreeOrthogonal Matrix

variable {n k : ℕ} {ι : Type*} {W : Matrix (Fin k → Fin n) ι ℂ}

/-- **Killed families.** The columns of a matrix `W` are a family of tensors. It satisfies
`FreeOrth.Killed D W` exactly when its members lie in the subspace
`Published.FreeOrthogonal.irreducibleSubspace F k`, where `F` is the transpose of the matrix of
coefficients of the cup datum `D`. -/
theorem killed_iff {D : CupData n} :
    Killed D W ↔ ∀ i, WithLp.toLp 2 (W.col i) ∈ irreducibleSubspace D.matᵀ k := by
  simp only [IrreducibleSubspace.mem_irreducibleSubspace_iff_killed, Killed]
  refine ⟨fun h i p hp j => ?_, fun h p hp j => ?_⟩
  · ext J u
    exact congrFun (congrFun (h p hp j) J) i
  · ext J i
    exact congrFun (congrFun (h i p hp j) J) ()

/-- For every invertible matrix `F` with `F F̄ ∈ ℝ 1`, a family is killed by the contractions with
the vector of `F`, scaled to norm one, exactly when its members lie in
`Published.FreeOrthogonal.irreducibleSubspace F k`. -/
theorem killed_ofAdmissible_iff [NeZero n] {F : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : c ≠ 0)
    (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) :
    Killed (CupData.ofAdmissible F c hc hF) W ↔
      ∀ i, WithLp.toLp 2 (W.col i) ∈ irreducibleSubspace F k := by
  rw [killed_iff, IrreducibleSubspace.irreducibleSubspace_ofAdmissible]

end Published.Links.KilledFamily
