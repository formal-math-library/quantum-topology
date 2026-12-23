/-
The matrices of Cauchy and Vandermonde type of the fixed-point model of `sl₂`.
-/
import Canon.Lemmas.KacMoody.FixedPoint.Interpolation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The matrix of the map `ρ` in the fixed-point model of `sl₂`

Let `t` be an injective family of points of a field, indexed by a finite type `ι`, and let `S`
be a subset of `ι` of weight `lam = 2 |S| - |ι|`. In the fixed-point model of Rouquier's
2-category of `sl₂`, the states of `E F 1_lam` with both outer labels `S` are the elements `j`
of `S`, the states of `F E 1_lam` with both outer labels `S` are the elements `a` of the
complement, and the map `ρ` of Rouquier has the matrix `KacMoody.FixedPoint.rhoMatrix`, with
the entries `1 / (t_a - t_j)` of the sideways crossing, the entries `t_j ^ n` (`n < lam`) of
the dotted counits and the entries `t_a ^ n` (`n < -lam`) of the dotted units.

* `KacMoody.FixedPoint.exists_rhoMatrix_inv`: this matrix has a two-sided inverse.
* `KacMoody.FixedPoint.psiCoeff`, `KacMoody.FixedPoint.phiCoeff`, `KacMoody.FixedPoint.chiCoeff`:
  the entries of the inverse, which are the coefficients of the generators `ψ`, `φ_n`, `χ_n` of
  Rouquier's 2-category in the model, with the eight families of identities between them and
  the entries of the matrix.
-/

namespace KacMoody.FixedPoint

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (t : ι → K)

/-- The matrix of the map `ρ` at a subset `S` of weight `lam`: the rows are the elements `a` of
the complement of `S` and the exponents `n < lam`, the columns are the elements `j` of `S` and
the exponents `n < -lam`; the entries are `1 / (t_a - t_j)`, `t_a ^ n` and `t_j ^ n`. -/
def rhoMatrix (S : Finset ι) (lam : ℤ) :
    Matrix ({a // a ∉ S} ⊕ Fin lam.toNat) ({j // j ∈ S} ⊕ Fin (-lam).toNat) K
  | Sum.inl a, Sum.inl j => (t a - t j)⁻¹
  | Sum.inl a, Sum.inr n => t a ^ (n : ℕ)
  | Sum.inr n, Sum.inl j => t j ^ (n : ℕ)
  | Sum.inr _, Sum.inr _ => 0

variable {t} {S : Finset ι} {lam : ℤ}

/-- The matrix of `ρ` at a subset of weight `lam` has as many rows as columns. -/
theorem card_rows_eq_card_cols (hS : 2 * (S.card : ℤ) - Fintype.card ι = lam) :
    Fintype.card ({a // a ∉ S} ⊕ Fin lam.toNat) =
      Fintype.card ({j // j ∈ S} ⊕ Fin (-lam).toNat) := by
  have h1 : Fintype.card {a // a ∉ S} = Fintype.card ι - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have h2 : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  rw [Fintype.card_sum, Fintype.card_sum, h1, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- For `lam ≥ 0` the rows of the matrix of `ρ` are linearly independent. -/
theorem vecMul_rhoMatrix_injective (ht : Function.Injective t)
    (hS : 2 * (S.card : ℤ) - Fintype.card ι = lam) (hlam : 0 ≤ lam) :
    Function.Injective (rhoMatrix t S lam).vecMul := by
  rw [← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
  intro v hv
  let d : ι → K := fun a => if h : a ∉ S then v (Sum.inl ⟨a, h⟩) else 0
  let e : ℕ → K := fun n => if h : n < lam.toNat then v (Sum.inr ⟨n, h⟩) else 0
  have hcard : Sᶜ.card + lam.toNat ≤ S.card := by
    have := Finset.card_le_univ S
    rw [Finset.card_compl]
    omega
  have key := eq_zero_of_sum_inv_add_sum_pow_eq_zero ht (P := Sᶜ) (Z := S) disjoint_compl_left
    hcard d e ?_
  · funext r
    rcases r with ⟨a, ha⟩ | n
    · have := key.1 a (Finset.mem_compl.2 ha)
      simpa [d, ha] using this
    · have := key.2 n n.2
      rwa [show e n = v (Sum.inr n) from dif_pos n.2] at this
  · intro z hz
    have h1 := congrFun hv (Sum.inl ⟨z, hz⟩)
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      rhoMatrix, Pi.zero_apply] at h1
    rw [← h1]
    congr 1
    · rw [Finset.sum_subtype Sᶜ (p := fun a => a ∉ S) (fun x => Finset.mem_compl)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [d, a.2]
    · rw [← Fin.sum_univ_eq_sum_range (fun n => e n * t z ^ n)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show e n = v (Sum.inr n) from dif_pos n.2]

/-- For `lam ≤ 0` the columns of the matrix of `ρ` are linearly independent. -/
theorem mulVec_rhoMatrix_injective (ht : Function.Injective t)
    (hS : 2 * (S.card : ℤ) - Fintype.card ι = lam) (hlam : lam ≤ 0) :
    Function.Injective (rhoMatrix t S lam).mulVec := by
  rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro v hv
  let d : ι → K := fun j => if h : j ∈ S then -v (Sum.inl ⟨j, h⟩) else 0
  let e : ℕ → K := fun n => if h : n < (-lam).toNat then v (Sum.inr ⟨n, h⟩) else 0
  have hcard : S.card + (-lam).toNat ≤ Sᶜ.card := by
    have := Finset.card_le_univ S
    rw [Finset.card_compl]
    omega
  have key := eq_zero_of_sum_inv_add_sum_pow_eq_zero ht (P := S) (Z := Sᶜ) disjoint_compl_right
    hcard d e ?_
  · funext r
    rcases r with ⟨j, hj⟩ | n
    · have := key.1 j hj
      simpa [d, hj] using this
    · have := key.2 n n.2
      rwa [show e n = v (Sum.inr n) from dif_pos n.2] at this
  · intro z hz
    have hz' : z ∉ S := Finset.mem_compl.1 hz
    have h1 := congrFun hv (Sum.inl ⟨z, hz'⟩)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      rhoMatrix, Pi.zero_apply] at h1
    rw [← h1]
    congr 1
    · rw [Finset.sum_subtype S (p := fun j => j ∈ S) (fun x => Iff.rfl)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [d, j.2, dif_pos]
      rw [← neg_sub (t z) (t j), inv_neg]
      ring
    · rw [← Fin.sum_univ_eq_sum_range (fun n => e n * t z ^ n)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show e n = v (Sum.inr n) from dif_pos n.2, mul_comm]

/-- The matrix of `ρ` at a subset of weight `lam` has a two-sided inverse, when the points
`t_i` are distinct. -/
theorem exists_rhoMatrix_inv (ht : Function.Injective t)
    (hS : 2 * (S.card : ℤ) - Fintype.card ι = lam) :
    ∃ B : Matrix ({j // j ∈ S} ⊕ Fin (-lam).toNat) ({a // a ∉ S} ⊕ Fin lam.toNat) K,
      B * rhoMatrix t S lam = 1 ∧ rhoMatrix t S lam * B = 1 := by
  have hc := card_rows_eq_card_cols hS
  have hfin : Module.finrank K (Sum {a // a ∉ S} (Fin lam.toNat) → K) =
      Module.finrank K (Sum {j // j ∈ S} (Fin (-lam).toNat) → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hc]
  rcases le_total 0 lam with hlam | hlam
  · have hsurj : Function.Surjective (rhoMatrix t S lam).vecMul :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (rhoMatrix t S lam).vecMulLinear) hfin).1 (vecMul_rhoMatrix_injective ht hS hlam)
    obtain ⟨B, hB⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.1 hsurj
    exact ⟨B, hB, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hc.symm).1 hB⟩
  · have hsurj : Function.Surjective (rhoMatrix t S lam).mulVec :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (rhoMatrix t S lam).mulVecLin) hfin.symm).1 (mulVec_rhoMatrix_injective ht hS hlam)
    obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hsurj
    exact ⟨B, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hc).1 hB, hB⟩

variable (t S lam)

/-- An inverse of the matrix of `ρ` at a subset `S`, when `S` has the weight `lam` and the points
`t_i` are distinct. -/
noncomputable def rhoInv :
    Matrix ({j // j ∈ S} ⊕ Fin (-lam).toNat) ({a // a ∉ S} ⊕ Fin lam.toNat) K :=
  Classical.epsilon fun B => B * rhoMatrix t S lam = 1 ∧ rhoMatrix t S lam * B = 1

/-- The coefficient of the state `j ∈ S` of `E F` in the image under `ψ` of the state `a ∉ S`
of `F E`: an entry of the inverse of the matrix of `ρ`, and zero for other `j` and `a`. -/
noncomputable def psiCoeff (j a : ι) : K :=
  if h : j ∈ S ∧ a ∉ S then rhoInv t S lam (Sum.inl ⟨j, h.1⟩) (Sum.inl ⟨a, h.2⟩) else 0

/-- The coefficient of the state `j ∈ S` of `E F` in the image under `φ_n` of the state of the
empty word: an entry of the inverse of the matrix of `ρ`, and zero for `n ≥ lam`. -/
noncomputable def phiCoeff (j : ι) (n : ℕ) : K :=
  if h : j ∈ S ∧ n < lam.toNat then rhoInv t S lam (Sum.inl ⟨j, h.1⟩) (Sum.inr ⟨n, h.2⟩) else 0

/-- The coefficient of the state of the empty word in the image under `χ_n` of the state
`a ∉ S` of `F E`: an entry of the inverse of the matrix of `ρ`, and zero for `n ≥ -lam`. -/
noncomputable def chiCoeff (n : ℕ) (a : ι) : K :=
  if h : n < (-lam).toNat ∧ a ∉ S then rhoInv t S lam (Sum.inr ⟨n, h.1⟩) (Sum.inl ⟨a, h.2⟩)
  else 0

variable {t S lam}

/-- The chosen inverse is a left inverse of the matrix of `ρ`. -/
theorem rhoInv_mul_rhoMatrix (ht : Function.Injective t)
    (hS : 2 * (S.card : ℤ) - Fintype.card ι = lam) :
    rhoInv t S lam * rhoMatrix t S lam = 1 :=
  (Classical.epsilon_spec (exists_rhoMatrix_inv ht hS)).1

/-- The chosen inverse is a right inverse of the matrix of `ρ`. -/
theorem rhoMatrix_mul_rhoInv (ht : Function.Injective t)
    (hS : 2 * (S.card : ℤ) - Fintype.card ι = lam) :
    rhoMatrix t S lam * rhoInv t S lam = 1 :=
  (Classical.epsilon_spec (exists_rhoMatrix_inv ht hS)).2

section Identities

variable (ht : Function.Injective t) (hS : 2 * (S.card : ℤ) - Fintype.card ι = lam)
include ht hS

/-- `σ ; ψ + ∑ xⁿ ; ε ; φ_n = 1` on the states of `E F`. -/
theorem sum_psiCoeff_add_sum_phiCoeff {j j' : ι} (hj : j ∈ S) (hj' : j' ∈ S) :
    ∑ a ∈ Sᶜ, psiCoeff t S lam j' a * (t a - t j)⁻¹ +
      ∑ n : Fin lam.toNat, phiCoeff t S lam j' n * t j ^ (n : ℕ) = if j' = j then 1 else 0 := by
  have h := congrFun (congrFun (rhoInv_mul_rhoMatrix ht hS) (Sum.inl ⟨j', hj'⟩)) (Sum.inl ⟨j, hj⟩)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoMatrix, Matrix.one_apply, Sum.inl.injEq,
    Subtype.mk.injEq] at h
  rw [← h]
  congr 1
  · rw [Finset.sum_subtype Sᶜ (p := fun a => a ∉ S) (fun x => Finset.mem_compl)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [psiCoeff, dif_pos ⟨hj', a.2⟩]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [phiCoeff, dif_pos ⟨hj', n.2⟩]

/-- `σ ; χ_n = 0` on the states of `E F`. -/
theorem sum_chiCoeff_mul_inv {n : ℕ} (hn : n < (-lam).toNat) {j : ι} (hj : j ∈ S) :
    ∑ a ∈ Sᶜ, chiCoeff t S lam n a * (t a - t j)⁻¹ = 0 := by
  have h := congrFun (congrFun (rhoInv_mul_rhoMatrix ht hS) (Sum.inr ⟨n, hn⟩)) (Sum.inl ⟨j, hj⟩)
  have hemp : IsEmpty (Fin lam.toNat) := ⟨fun x => absurd x.2 (by omega)⟩
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoMatrix, Matrix.one_apply,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, reduceCtorEq, if_false] at h
  rw [← h, Finset.sum_subtype Sᶜ (p := fun a => a ∉ S) (fun x => Finset.mem_compl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [chiCoeff, dif_pos ⟨hn, a.2⟩]

/-- `η ; xⁿ ; ψ = 0` on the state of the empty word. -/
theorem sum_psiCoeff_mul_pow {n : ℕ} (hn : n < (-lam).toNat) {j : ι} (hj : j ∈ S) :
    ∑ a ∈ Sᶜ, psiCoeff t S lam j a * t a ^ n = 0 := by
  have h := congrFun (congrFun (rhoInv_mul_rhoMatrix ht hS) (Sum.inl ⟨j, hj⟩)) (Sum.inr ⟨n, hn⟩)
  have hemp : IsEmpty (Fin lam.toNat) := ⟨fun x => absurd x.2 (by omega)⟩
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoMatrix, Matrix.one_apply,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, reduceCtorEq, if_false] at h
  rw [← h, Finset.sum_subtype Sᶜ (p := fun a => a ∉ S) (fun x => Finset.mem_compl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [psiCoeff, dif_pos ⟨hj, a.2⟩]

/-- `η ; xᵐ ; χ_n = δ_mn` on the state of the empty word. -/
theorem sum_chiCoeff_mul_pow {n m : ℕ} (hn : n < (-lam).toNat) (hm : m < (-lam).toNat) :
    ∑ a ∈ Sᶜ, chiCoeff t S lam n a * t a ^ m = if n = m then 1 else 0 := by
  have h := congrFun (congrFun (rhoInv_mul_rhoMatrix ht hS) (Sum.inr ⟨n, hn⟩)) (Sum.inr ⟨m, hm⟩)
  have hemp : IsEmpty (Fin lam.toNat) := ⟨fun x => absurd x.2 (by omega)⟩
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoMatrix, Matrix.one_apply,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, Sum.inr.injEq, Fin.mk.injEq] at h
  rw [← h, Finset.sum_subtype Sᶜ (p := fun a => a ∉ S) (fun x => Finset.mem_compl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [chiCoeff, dif_pos ⟨hn, a.2⟩]

/-- `ψ ; σ + ∑ χ_n ; η ; xⁿ = 1` on the states of `F E`. -/
theorem sum_inv_mul_psiCoeff_add_sum_chiCoeff {a a' : ι} (ha : a ∉ S) (ha' : a' ∉ S) :
    ∑ j ∈ S, (t a' - t j)⁻¹ * psiCoeff t S lam j a +
      ∑ n : Fin (-lam).toNat, t a' ^ (n : ℕ) * chiCoeff t S lam n a = if a' = a then 1 else 0 := by
  have h := congrFun (congrFun (rhoMatrix_mul_rhoInv ht hS) (Sum.inl ⟨a', ha'⟩)) (Sum.inl ⟨a, ha⟩)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoMatrix, Matrix.one_apply, Sum.inl.injEq,
    Subtype.mk.injEq] at h
  rw [← h]
  congr 1
  · rw [Finset.sum_subtype S (p := fun j => j ∈ S) (fun x => Iff.rfl)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [psiCoeff, dif_pos ⟨j.2, ha⟩]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [chiCoeff, dif_pos ⟨n.2, ha⟩]

/-- `ψ ; xⁿ ; ε = 0` on the states of `F E`. -/
theorem sum_pow_mul_psiCoeff {n : ℕ} (hn : n < lam.toNat) {a : ι} (ha : a ∉ S) :
    ∑ j ∈ S, t j ^ n * psiCoeff t S lam j a = 0 := by
  have h := congrFun (congrFun (rhoMatrix_mul_rhoInv ht hS) (Sum.inr ⟨n, hn⟩)) (Sum.inl ⟨a, ha⟩)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoMatrix, Matrix.one_apply, zero_mul,
    Finset.sum_const_zero, add_zero, reduceCtorEq, if_false] at h
  rw [← h, Finset.sum_subtype S (p := fun j => j ∈ S) (fun x => Iff.rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [psiCoeff, dif_pos ⟨j.2, ha⟩]

/-- `φ_n ; σ = 0` on the state of the empty word. -/
theorem sum_inv_mul_phiCoeff {n : ℕ} (hn : n < lam.toNat) {a : ι} (ha : a ∉ S) :
    ∑ j ∈ S, (t a - t j)⁻¹ * phiCoeff t S lam j n = 0 := by
  have h := congrFun (congrFun (rhoMatrix_mul_rhoInv ht hS) (Sum.inl ⟨a, ha⟩)) (Sum.inr ⟨n, hn⟩)
  have hemp : IsEmpty (Fin (-lam).toNat) := ⟨fun x => absurd x.2 (by omega)⟩
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoMatrix, Matrix.one_apply,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, reduceCtorEq, if_false] at h
  rw [← h, Finset.sum_subtype S (p := fun j => j ∈ S) (fun x => Iff.rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phiCoeff, dif_pos ⟨j.2, hn⟩]

/-- `φ_n ; xᵐ ; ε = δ_mn` on the state of the empty word. -/
theorem sum_pow_mul_phiCoeff {n m : ℕ} (hn : n < lam.toNat) (hm : m < lam.toNat) :
    ∑ j ∈ S, t j ^ m * phiCoeff t S lam j n = if m = n then 1 else 0 := by
  have h := congrFun (congrFun (rhoMatrix_mul_rhoInv ht hS) (Sum.inr ⟨m, hm⟩)) (Sum.inr ⟨n, hn⟩)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rhoMatrix, Matrix.one_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Sum.inr.injEq, Fin.mk.injEq] at h
  rw [← h, Finset.sum_subtype S (p := fun j => j ∈ S) (fun x => Iff.rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phiCoeff, dif_pos ⟨j.2, hn⟩]

end Identities

end KacMoody.FixedPoint
