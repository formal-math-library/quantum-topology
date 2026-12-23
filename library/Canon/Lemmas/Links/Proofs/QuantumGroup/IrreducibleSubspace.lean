import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Spin
import Canon.Published.FreeOrthogonal.IrreducibleSubspace

/-!
# The irreducible subspaces of the tensor powers of a free orthogonal quantum group

The `k`-th irreducible corepresentation of the free orthogonal quantum group `O⁺(F)` lives on the
tensors in `(ℂⁿ)^{⊗k}` that are killed by every contraction of two neighbouring factors with `t_F`.
`Published.FreeOrthogonal.irreducibleSubspace` describes them for a matrix `F`. `FreeOrth.spinDim`
and `FreeOrth.spinIso` describe them for a `FreeOrth.CupData`, whose matrix is the transpose of `F`,
scaled so that `t_F` has norm one. Such data exist for the matrices `F` that define a free
orthogonal quantum group, and scaling `F` does not change the subspace.

## Main results

* `Published.Links.IrreducibleSubspace.range_spinIso`: the two subspaces are equal.
* `Published.Links.IrreducibleSubspace.spinDim_eq`: the two dimensions are equal.
* `Published.Links.IrreducibleSubspace.exists_spinIso_eq`: the two isometries onto the subspace
  agree up to a unitary. Each of them depends on a choice of an orthonormal basis.
* `Published.Links.IrreducibleSubspace.spinDim_ofAdmissible`,
  `Published.Links.IrreducibleSubspace.exists_spinIso_ofAdmissible_eq`: the same for every
  invertible matrix `F` with `F F̄ ∈ ℝ 1`.
-/

namespace Published.Links.IrreducibleSubspace

open FreeOrth Published.FreeOrthogonal Matrix Function

variable {n k : ℕ}

/-- To change two neighbouring letters of a word is to omit them and to insert the new ones. -/
theorem update_update_eq_ins {α : Type*} (i : Fin (k + 1)) (w : Fin (k + 2) → α) (a b : α) :
    update (update w i.castSucc a) i.succ b =
      CupData.ins i (fun p => w (CupData.skip i p)) a b := by
  rw [← CupData.ins_skip i (update (update w i.castSucc a) i.succ b)]
  have h₁ : (⟨i, by omega⟩ : Fin (k + 2)) = i.castSucc := rfl
  have h₂ : (⟨i + 1, by omega⟩ : Fin (k + 2)) = i.succ := rfl
  rw [h₁, h₂, update_self, update_of_ne (Fin.castSucc_lt_succ).ne, update_self]
  congr 1
  funext p
  rw [update_of_ne, update_of_ne] <;> intro h <;>
    have := congrArg Fin.val h <;> simp only [CupData.skip] at this <;> grind

variable (D : CupData n)

/-- A tensor lies in the irreducible subspace exactly when all contractions kill it. -/
theorem mem_irreducibleSubspace_iff_killed {v : EuclideanSpace ℂ (Fin k → Fin n)} :
    v ∈ irreducibleSubspace D.matᵀ k ↔ Killed D (replicateCol Unit v.ofLp) := by
  rcases lt_or_ge k 2 with hk | hk
  · exact iff_of_true (fun i j hij => by omega) (Killed.of_lt_two _ hk)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [killed_add_two_iff]
  constructor
  · intro h i
    ext J u
    rw [CupData.capAt_mul_apply]
    rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨c⟩⟩
    · simp
    · have := h i.castSucc i.succ rfl (CupData.ins i J c c)
      simpa only [update_update_eq_ins, CupData.ins_comp_skip] using! this
  · intro h i j hij w
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (k + 1), i'.castSucc = i := ⟨⟨i, by omega⟩, rfl⟩
    obtain rfl : i.succ = j := Fin.ext hij
    have := congrFun (congrFun (h i) fun p => w (CupData.skip i p)) ()
    rw [CupData.capAt_mul_apply] at this
    simpa only [update_update_eq_ins] using! this

/-- **The irreducible subspace.** The range of the matrix `FreeOrth.spinIso D k` is the subspace
`Published.FreeOrthogonal.irreducibleSubspace F k`, where `F` is the transpose of the matrix of
coefficients of `D`. -/
theorem range_spinIso (k : ℕ) :
    LinearMap.range (toEuclideanLin (spinIso D k)) = irreducibleSubspace D.matᵀ k := by
  ext v
  rw [mem_irreducibleSubspace_iff_killed]
  constructor
  · rintro ⟨x, rfl⟩ p h i
    have hx : replicateCol Unit (toEuclideanLin (spinIso D k) x).ofLp =
        spinIso D k * replicateCol Unit x.ofLp := replicateCol_mulVec (spinIso D k) x.ofLp
    rw [hx, ← Matrix.mul_assoc, killed_spinIso D k p h i, Matrix.zero_mul]
  · intro h
    refine ⟨toEuclideanLin (spinIso D k)ᴴ v, (WithLp.ofLp_injective 2) ?_⟩
    change spinIso D k *ᵥ ((spinIso D k)ᴴ *ᵥ v.ofLp) = v.ofLp
    rw [mulVec_mulVec]
    exact replicateCol_injective (by rw [replicateCol_mulVec, spinProj_mul h])

/-- The matrix `FreeOrth.spinIso D k` preserves inner products. -/
theorem inner_spinIso (k : ℕ) (x y : EuclideanSpace ℂ (Fin (spinDim D k))) :
    inner ℂ (toEuclideanLin (spinIso D k) x) (toEuclideanLin (spinIso D k) y) = inner ℂ x y := by
  have hy : toEuclideanLin (spinIso D k)ᴴ (toEuclideanLin (spinIso D k) y) = y := by
    refine WithLp.ofLp_injective 2 ?_
    change (spinIso D k)ᴴ *ᵥ (spinIso D k *ᵥ y.ofLp) = y.ofLp
    rw [mulVec_mulVec, spinIso_isometry, one_mulVec]
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hy]

/-- If the matrix `F` has the same irreducible subspace as a cup datum, then the matrix
`FreeOrth.spinIso` of the datum is `Published.FreeOrthogonal.irreducibleEmbedding F` up to a
unitary. -/
theorem exists_spinIso_eq_of_subspace_eq {F : Matrix (Fin n) (Fin n) ℂ}
    (h : irreducibleSubspace D.matᵀ k = irreducibleSubspace F k) :
    ∃ V : EuclideanSpace ℂ (Fin (spinDim D k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (irreducibleDim F k)),
      ∀ x, toEuclideanLin (spinIso D k) x = irreducibleEmbedding F k (V x) := by
  obtain ⟨V, hV⟩ := exists_eq_irreducibleEmbedding_comp
    ((toEuclideanLin (spinIso D k)).isometryOfInner (inner_spinIso D k))
    ((range_spinIso D k).trans h)
  exact ⟨V, fun x => DFunLike.congr_fun hV x⟩

/-- **The dimension.** The dimension `FreeOrth.spinDim D k` is
`Published.FreeOrthogonal.irreducibleDim F k`, where `F` is the transpose of the matrix of
coefficients of `D`. -/
theorem spinDim_eq (k : ℕ) : spinDim D k = irreducibleDim D.matᵀ k := by
  obtain ⟨V, -⟩ := exists_spinIso_eq_of_subspace_eq D (k := k) rfl
  simpa using V.toLinearEquiv.finrank_eq

/-- **The embedding.** The matrix `FreeOrth.spinIso D k` is the isometry
`Published.FreeOrthogonal.irreducibleEmbedding F k` up to a unitary, where `F` is the transpose of
the matrix of coefficients of `D`. -/
theorem exists_spinIso_eq (k : ℕ) :
    ∃ V : EuclideanSpace ℂ (Fin (spinDim D k)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (irreducibleDim D.matᵀ k)),
      ∀ x, toEuclideanLin (spinIso D k) x = irreducibleEmbedding D.matᵀ k (V x) :=
  exists_spinIso_eq_of_subspace_eq D rfl

/-! ### Every free orthogonal quantum group -/

/-- The irreducible subspaces do not change when the matrix is scaled. -/
theorem irreducibleSubspace_smul (F : Matrix (Fin n) (Fin n) ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    irreducibleSubspace (z • F) k = irreducibleSubspace F k := by
  ext v
  simp only [mem_irreducibleSubspace, Matrix.smul_apply, star_smul, smul_mul_assoc,
    ← Finset.smul_sum, smul_eq_zero, star_eq_zero, hz, false_or]

variable [NeZero n] {F : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : c ≠ 0)
  (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1)

/-- The irreducible subspaces of an admissible matrix `F` are those of its cup datum. -/
theorem irreducibleSubspace_ofAdmissible (k : ℕ) :
    irreducibleSubspace (CupData.ofAdmissible F c hc hF).matᵀ k = irreducibleSubspace F k := by
  obtain ⟨z, hz, h⟩ := CupData.exists_ofAdmissible_mat F c hc hF
  rw [h, transpose_smul, transpose_transpose, irreducibleSubspace_smul F hz]

/-- The dimension `FreeOrth.spinDim` of the cup datum of an admissible matrix `F` is
`Published.FreeOrthogonal.irreducibleDim F k`. -/
theorem spinDim_ofAdmissible (k : ℕ) :
    spinDim (CupData.ofAdmissible F c hc hF) k = irreducibleDim F k := by
  rw [spinDim_eq, irreducibleDim, irreducibleSubspace_ofAdmissible, irreducibleDim]

/-- The matrix `FreeOrth.spinIso` of the cup datum of an admissible matrix `F` is the isometry
`Published.FreeOrthogonal.irreducibleEmbedding F k` up to a unitary. -/
theorem exists_spinIso_ofAdmissible_eq (k : ℕ) :
    ∃ V : EuclideanSpace ℂ (Fin (spinDim (CupData.ofAdmissible F c hc hF) k)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (irreducibleDim F k)),
      ∀ x, toEuclideanLin (spinIso (CupData.ofAdmissible F c hc hF) k) x =
        irreducibleEmbedding F k (V x) :=
  exists_spinIso_eq_of_subspace_eq _ (irreducibleSubspace_ofAdmissible hc hF k)

end Published.Links.IrreducibleSubspace
