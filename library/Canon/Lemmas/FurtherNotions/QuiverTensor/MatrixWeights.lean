/-
The weights of the basis vectors of matrix representations of Lusztig's quantum group.
-/
import Canon.Lemmas.FurtherNotions.QuiverTensor.VertexCoefficients
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorWeight
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# Matrix representations whose basis vectors have weights

* `FurtherNotions.QuiverTensor.HasMatrixWeights ρ x`: the basis vector `a` of `ρ` has the weight `x a`.
* `FurtherNotions.QuiverTensor.HasMatrixWeights.kron`: the tensor product of two such representations.
* `FurtherNotions.QuiverTensor.hasMatrixWeights_rowRep`, `hasMatrixWeights_colRep`: the vector
  representations of the factors of `∏ GL_(d v)` and their duals.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open FurtherProofs.QuiverAzumaya
open scoped Kronecker

namespace FurtherNotions.QuiverTensor

section General

variable {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The basis vector `a` of the matrix representation `ρ` has the weight `x a`. -/
structure HasMatrixWeights (ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Matrix m m ℂ)
    (x : m → Λ) : Prop where
  K : ∀ μ, ρ (RestrictedUq.K G.latticeDatum ℂ q μ) = diagonal fun a => ((q ^ μ (x a) : ℂˣ) : ℂ)
  kBinomial : ∀ i t, ρ (RestrictedUq.kBinomial G.latticeDatum ℂ q i 0 t) =
    diagonal fun a => qBinomialInt (q ^ G.cartan.d i) (G.coroot i (x a)) t
  E : ∀ i r a b, ρ (RestrictedUq.E G.latticeDatum ℂ q i r) a b ≠ 0 → x a = x b + r • G.root i
  F : ∀ i r a b, ρ (RestrictedUq.F G.latticeDatum ℂ q i r) a b ≠ 0 → x a = x b - r • G.root i

variable {ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Matrix m m ℂ} {x : m → Λ}
  {σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Matrix n n ℂ} {y : n → Λ}

/-- **The weights of a tensor product** are the sums of weights. -/
theorem HasMatrixWeights.kron (hρ : HasMatrixWeights ρ x) (hσ : HasMatrixWeights σ y) :
    HasMatrixWeights (kronRep ρ σ) fun a => x a.1 + y a.2 where
  K μ := by
    rw [kronRep_of_comul ρ σ (Finset.univ : Finset Unit) (fun _ => RestrictedUq.K _ ℂ q μ)
      (fun _ => RestrictedUq.K _ ℂ q μ) (by simp)]
    simp only [Finset.univ_unique, Finset.sum_singleton, hρ.K, hσ.K, diagonal_kronecker_diagonal,
      map_add, _root_.zpow_add, Units.val_mul]
  kBinomial i t := by
    rw [kronRep_of_comul _ _ _ _ _ (RestrictedUq.comul_kBinomial_zero _ ℂ q i t)]
    simp only [map_mul, map_pow, hρ.K, hσ.K, hρ.kBinomial, hσ.kBinomial, Matrix.diagonal_pow,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_kronecker_diagonal]
    ext a b
    rw [Matrix.sum_apply]
    rcases eq_or_ne a b with rfl | h
    · simp only [Matrix.diagonal_apply_eq, Pi.pow_apply]
      rw [map_add, qBinomialInt_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LusztigRep.zpow_latticeDatum_root, LusztigRep.zpow_neg_latticeDatum_root]
    · simp [Matrix.diagonal_apply_ne _ h]
  E i r a b h := by
    rw [kronRep_of_comul _ _ _ _ _ ((RestrictedUq.comul_E _ ℂ q i r).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _)), Matrix.sum_apply] at h
    obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [kroneckerMap_apply, map_smul, map_mul, map_pow, hσ.K, diagonal_pow, diagonal_mul] at h
    have h1 := hρ.E i s a.1 b.1 fun e => h (by rw [Matrix.smul_apply, e]; simp)
    have h2 := hσ.E i (r - s) a.2 b.2 fun e => h (by rw [e]; simp)
    rw [h1, h2, add_add_add_comm, ← add_smul,
      Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hs)]
  F i r a b h := by
    rw [kronRep_of_comul _ _ _ _ _ ((RestrictedUq.comul_F _ ℂ q i r).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _)), Matrix.sum_apply] at h
    obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [kroneckerMap_apply, map_smul, map_mul, map_pow, hρ.K, diagonal_pow, Matrix.smul_apply,
      mul_diagonal] at h
    have h1 := hρ.F i s a.1 b.1 fun e => h (by rw [e]; simp)
    have h2 := hσ.F i (r - s) a.2 b.2 fun e => h (by rw [e]; simp)
    rw [h1, h2, sub_add_sub_comm, ← add_smul,
      Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hs)]

end General

section Vertices

variable (n : ℕ) (q : ℂˣ)

/-- The weights of the vector representation of `GL_n`. -/
theorem hasMatrixWeights_vectorRep :
    HasMatrixWeights (G := gl n) (vectorRep n q) fun a => Pi.single a 1 where
  K := vectorRep_K q
  kBinomial p t := by simp only [vectorRep_kBinomial, add_zero]
  E p r a b h := by
    rw [vectorRep_E] at h
    match r with
    | 0 =>
      obtain rfl : a = b := by_contra fun h' => h (one_apply_ne h')
      rw [zero_smul, add_zero]
    | 1 =>
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h' => h (single_apply_of_ne _ _ _ _ _ h')
      rw [one_smul, gl_root, add_sub_cancel]
    | _ + 2 => exact absurd rfl h
  F p r a b h := by
    rw [vectorRep_F] at h
    match r with
    | 0 =>
      obtain rfl : a = b := by_contra fun h' => h (one_apply_ne h')
      rw [zero_smul, sub_zero]
    | 1 =>
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h' => h (single_apply_of_ne _ _ _ _ _ h')
      rw [one_smul, gl_root, sub_sub_cancel]
    | _ + 2 => exact absurd rfl h

/-- The weights of the dual of the vector representation of `GL_n`. -/
theorem hasMatrixWeights_dualVectorRep :
    HasMatrixWeights (G := gl n) (dualVectorRep n q) fun a => -Pi.single a 1 where
  K μ := by simp only [dualVectorRep_K, kMat, map_neg, AddMonoidHom.neg_apply]
  kBinomial p t := by simp only [dualVectorRep_kBinomial, map_neg, add_zero]
  E p r a b h := by
    rw [dualVectorRep_E] at h
    match r with
    | 0 =>
      obtain rfl : a = b := by_contra fun h' => h (one_apply_ne h')
      rw [zero_smul, add_zero]
    | 1 =>
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h' => h (single_apply_of_ne _ _ _ _ _ h')
      rw [one_smul, gl_root]
      abel
    | _ + 2 => exact absurd rfl h
  F p r a b h := by
    rw [dualVectorRep_F] at h
    match r with
    | 0 =>
      obtain rfl : a = b := by_contra fun h' => h (one_apply_ne h')
      rw [zero_smul, sub_zero]
    | 1 =>
      obtain ⟨rfl, rfl⟩ := not_not.1 fun h' => h (single_apply_of_ne _ _ _ _ _ h')
      rw [one_smul, gl_root]
      abel
    | _ + 2 => exact absurd rfl h

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {q} {v : V} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- The weights of a representation of the factor at a vertex, as one of the product. -/
theorem HasMatrixWeights.comp_vertexHom {ρ : VertexUq d q v →ₐ[ℂ] Matrix m m ℂ}
    {x : m → Fin (d v) → ℤ} (h : HasMatrixWeights (G := gl (d v)) ρ x) :
    HasMatrixWeights (G := vertexDatum d)
      (ρ.comp (vertexHom d v q : ProductUq d q →ₐ[ℂ] VertexUq d q v))
      fun a => vertexWeights d v (x a) where
  K μ := (congrArg ρ (vertexHom_K d v q μ)).trans (h.K _)
  kBinomial p t := by
    by_cases hp : p.1 = v
    · obtain ⟨v, p⟩ := p
      subst hp
      refine (congrArg ρ (vertexHom_kBinomial_self d v q p 0 t)).trans ((h.kBinomial p t).trans ?_)
      simp only [coroot_vertexWeights]
      rfl
    · refine (congrArg ρ (vertexHom_kBinomial_of_ne d q hp 0 t)).trans ?_
      rw [map_smul, map_one, Matrix.smul_one_eq_diagonal]
      simp only [coroot_vertexWeights_of_ne d v hp]
  E p r a b hab := by
    have hab' : ρ (vertexHom d v q (RestrictedUq.E _ ℂ q p r)) a b ≠ 0 := hab
    by_cases hp : p.1 = v
    · obtain ⟨v, p⟩ := p
      subst hp
      rw [vertexHom_E_self] at hab'
      rw [h.E p r a b hab', map_add, map_nsmul, vertexWeights_root]
      rfl
    · rw [vertexHom_E_of_ne d q hp] at hab'
      split_ifs at hab' with hr
      · obtain rfl : a = b := by_contra fun h' => hab' (by rw [map_one, one_apply_ne h'])
        rw [hr, zero_smul, add_zero]
      · exact absurd (by rw [map_zero]; rfl) hab'
  F p r a b hab := by
    have hab' : ρ (vertexHom d v q (RestrictedUq.F _ ℂ q p r)) a b ≠ 0 := hab
    by_cases hp : p.1 = v
    · obtain ⟨v, p⟩ := p
      subst hp
      rw [vertexHom_F_self] at hab'
      rw [h.F p r a b hab', map_sub, map_nsmul, vertexWeights_root]
      rfl
    · rw [vertexHom_F_of_ne d q hp] at hab'
      split_ifs at hab' with hr
      · obtain rfl : a = b := by_contra fun h' => hab' (by rw [map_one, one_apply_ne h'])
        rw [hr, zero_smul, sub_zero]
      · exact absurd (by rw [map_zero]; rfl) hab'

/-- The weights of the vector representation of a factor. -/
theorem hasMatrixWeights_rowRep :
    HasMatrixWeights (rowRep d q v) fun a => Pi.single (slot d v a) 1 := by
  have h := (hasMatrixWeights_vectorRep (d v) q).comp_vertexHom
  simp only [vertexWeights_single] at h
  exact h

/-- The weights of the dual of the vector representation of a factor. -/
theorem hasMatrixWeights_colRep :
    HasMatrixWeights (colRep d q v) fun a => -Pi.single (slot d v a) 1 := by
  have h := (hasMatrixWeights_dualVectorRep (d v) q).comp_vertexHom
  simp only [map_neg, vertexWeights_single] at h
  exact h

end Vertices

end FurtherNotions.QuiverTensor

end
