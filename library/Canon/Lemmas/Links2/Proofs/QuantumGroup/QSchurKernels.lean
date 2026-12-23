import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.Lemmas.QuantumMatrix.FRT
import Canon.Published2.QSchur
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The q-Schur algebra in the basis of words

The words of length `n` in the letters `0, …, N - 1` are a basis of the tensor power `V^{⊗n}` of
`V = k^N`. An endomorphism of the tensor power lies in the q-Schur algebra exactly if its matrix in
this basis commutes with the exchange operators at all neighbouring positions.

## Main results

* `Published2.Links.QSchurKernels.isComm_iff`: the matrices of the elements of the q-Schur algebra
  are the commuting kernels.
* `Published2.Links.QSchurKernels.mem_commSeq_iff`: the sequences of matrices of the elements of the
  product of the q-Schur algebras are the commuting sequences of kernels.
-/

open scoped TensorProduct

namespace Published2.Links.QSchurKernels

open QuantumGroup QuantumGroup.FRT

variable {k : Type*} [CommRing k] (q : kˣ) {N n : ℕ}

/-- The basis of the tensor power `V^{⊗n}` of `V = k^N` given by the words of length `n`. -/
noncomputable def words (k : Type*) [CommRing k] (N n : ℕ) :
    Module.Basis (Fin n → Fin N) k (⨂[k]^n (Fin N → k)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun k (Fin N)

/-- The tensor of a word. -/
theorem words_apply (J : Fin n → Fin N) :
    words k N n J = PiTensorProduct.tprod k fun j => Pi.single (J j) (1 : k) := by
  rw [words, Basis.piTensorProduct_apply]
  simp only [Pi.basisFun_apply]

/-- Two letters put at the places `u` and `v` of a word. -/
theorem insertTwo_words {u v : Fin n} (h : u ≠ v) (J : Fin n → Fin N) (a b : Fin N) :
    TensorPower.insertTwo h (fun j => Pi.single (J j) (1 : k))
      (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
        words k N n (Function.update (Function.update J u a) v b) := by
  rw [TensorPower.insertTwo_tmul, words_apply]
  congr 1
  funext j
  by_cases hv : j = v
  · subst hv
    simp
  · by_cases hu : j = u
    · subst hu
      simp [hv]
    · simp [hu, hv]

/-- Jimbo's R-matrix on two basis vectors. -/
theorem jimboRMatrix_single (a b : Fin N) :
    jimboRMatrix q N (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
      if a = b then (q : k) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)
      else Pi.single b 1 ⊗ₜ[k] Pi.single a 1 +
        if b < a then ((q : k) - (q⁻¹ : kˣ)) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) else 0 := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin N)) (Pi.basisFun k (Fin N)) a b
  simp only [Pi.basisFun_apply] at h
  rw [← h, jimboRMatrix, Module.Basis.constr_basis]
  simp

/-- Jimbo's R-matrix on the factors `u` and `v = u + 1`, multiplied by `q`, is the exchange operator
with the Hecke parameter `q ^ 2`. -/
theorem smul_adjacentOperator_words (i : Fin (n - 1)) {u v : Fin n} (hu : (u : ℕ) = i)
    (hv : (v : ℕ) = i + 1) (J : Fin n → Fin N) :
    (q : k) • TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) (words k N n J) =
      al q (J u) (J v) • words k N n J +
        be q (J u) (J v) • words k N n (J ∘ Equiv.swap u v) := by
  have huv : u ≠ v := fun h => by omega
  have hself : Function.update (Function.update J u (J u)) v (J v) = J := by simp
  have hswap : Function.update (Function.update J u (J v)) v (J u) = J ∘ Equiv.swap u v := by
    funext j
    by_cases hv : j = v
    · subst hv
      simp
    · by_cases hu : j = u
      · subst hu
        simp [hv]
      · simp [hu, hv, Equiv.swap_apply_of_ne_of_ne hu hv]
  have hq : (q : k) * (q⁻¹ : kˣ) = 1 := by simp
  rw [words_apply, TensorPower.adjacentOperator_tprod i huv hu hv, jimboRMatrix_single]
  rcases lt_trichotomy (J u) (J v) with h | h | h
  · rw [if_neg h.ne, if_neg h.not_gt, add_zero, insertTwo_words, hswap]
    simp [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, h.ne, h]
  · rw [if_pos h, map_smul, insertTwo_words, hself, ← words_apply]
    simp [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, h, smul_smul, sq]
  · rw [if_neg h.ne', if_pos h, map_add, map_smul, insertTwo_words, insertTwo_words, hswap,
      hself, ← words_apply]
    simp only [al, be, HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, h.ne',
      h.not_gt, if_false, smul_add, smul_smul, mul_sub, hq]
    rw [add_comm, sq]

/-- The coordinates of the image of a tensor under Jimbo's R-matrix on the factors `u` and
`v = u + 1`, multiplied by `q`. -/
theorem repr_smul_adjacentOperator (i : Fin (n - 1)) {u v : Fin n} (hu : (u : ℕ) = i)
    (hv : (v : ℕ) = i + 1) (x : ⨂[k]^n (Fin N → k)) (I : Fin n → Fin N) :
    (words k N n).repr
        ((q : k) • TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) x) I =
      al q (I u) (I v) * (words k N n).repr x I +
        be q (I u) (I v) * (words k N n).repr x (I ∘ Equiv.swap u v) := by
  classical
  have hswap : ∀ J : Fin n → Fin N, J ∘ Equiv.swap u v = I ↔ J = I ∘ Equiv.swap u v := fun J => by
    constructor <;> rintro rfl <;> funext j <;> simp
  have h : (words k N n).coord I ∘ₗ
      ((q : k) • TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) =
        al q (I u) (I v) • (words k N n).coord I +
          be q (I u) (I v) • (words k N n).coord (I ∘ Equiv.swap u v) := by
    refine (words k N n).ext fun J => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_adjacentOperator_words q i hu hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, hswap]
    congr 1
    · split_ifs with hJ
      · rw [hJ]
      · simp
    · split_ifs with hJ
      · subst hJ
        simp [be, HeckeAlgebraB.TensorRep.beta, eq_comm]
      · simp
  exact LinearMap.congr_fun h x

/-- The matrix of an endomorphism of the tensor power in the basis of words. -/
noncomputable def kernel (k : Type*) [CommRing k] (N n : ℕ) :
    Module.End k (⨂[k]^n (Fin N → k)) ≃ₗ[k] ((Fin n → Fin N) → (Fin n → Fin N) → k) :=
  LinearMap.toMatrix (words k N n) (words k N n)

/-- The entry of the matrix of an endomorphism at two words. -/
theorem kernel_apply (x : Module.End k (⨂[k]^n (Fin N → k))) (I J : Fin n → Fin N) :
    kernel k N n x I J = (words k N n).repr (x (words k N n J)) I :=
  LinearMap.toMatrix_apply ..

/-- An endomorphism of the tensor power lies in the q-Schur algebra exactly if its matrix in the
basis of words commutes with the exchange operators. -/
theorem isComm_iff (x : Module.End k (⨂[k]^n (Fin N → k))) :
    IsComm q (kernel k N n x) ↔ x ∈ QSchur.algebra q N n := by
  have key : ∀ (i : Fin (n - 1)) (u v : Fin n), (u : ℕ) = i → (v : ℕ) = i + 1 →
      (CommAt q (kernel k N n x) u v ↔
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) * x =
          x * TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) := by
    intro i u v hu hv
    set T := TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) with hT
    have hcancel : T * x = x * T ↔ (q : k) • (T * x) = (q : k) • (x * T) :=
      ⟨fun h => by rw [h], fun h => by simpa [smul_smul] using congrArg ((↑q⁻¹ : k) • ·) h⟩
    rw [hcancel]
    constructor
    · intro h
      refine (words k N n).ext fun J => (words k N n).ext_elem fun I => ?_
      have h' := h I J
      simp only [kernel_apply] at h'
      rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
        hT, repr_smul_adjacentOperator q i hu hv, h', ← map_smul,
        smul_adjacentOperator_words q i hu hv]
      simp
    · intro h I J
      have h' := congrArg (fun y => (words k N n).repr y I) (LinearMap.congr_fun h (words k N n J))
      simp only [LinearMap.smul_apply, Module.End.mul_apply] at h'
      rw [hT, repr_smul_adjacentOperator q i hu hv, ← map_smul x,
        smul_adjacentOperator_words q i hu hv] at h'
      simpa [kernel_apply] using h'
  rw [QSchur.algebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact ⟨fun h i => (key i ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl rfl).1 (h _ _ rfl),
    fun h u v huv => (key ⟨u, by omega⟩ u v rfl huv).2 (h _)⟩

/-- Every commuting kernel is the matrix of exactly one element of the q-Schur algebra. -/
theorem existsUnique_kernel_eq {G : (Fin n → Fin N) → (Fin n → Fin N) → k} (hG : IsComm q G) :
    ∃! x, x ∈ QSchur.algebra q N n ∧ kernel k N n x = G :=
  ⟨(kernel k N n).symm G, ⟨(isComm_iff q _).1 (by rwa [LinearEquiv.apply_symm_apply]),
    LinearEquiv.apply_symm_apply _ G⟩, fun _ hx => (LinearEquiv.eq_symm_apply _).2 hx.2⟩

/-- A sequence of endomorphisms of the tensor powers lies in the product of the q-Schur algebras
exactly if the sequence of its matrices in the bases of words is a commuting one. -/
theorem mem_commSeq_iff (x : ∀ n, Module.End k (⨂[k]^n (Fin N → k))) :
    (fun n => kernel k N n (x n)) ∈ commSeq k q N ↔ x ∈ QSchur.product q N := by
  simp only [QSchur.product, Subalgebra.mem_pi, Set.mem_univ, forall_const, ← isComm_iff]
  rfl

/-- The commuting sequences of kernels are the image of the product of the q-Schur algebras under
the passage to the matrices in the bases of words. -/
theorem commSeq_eq_map : commSeq k q N = (Subalgebra.toSubmodule (QSchur.product q N)).map
    (LinearEquiv.piCongrRight fun n => kernel k N n).toLinearMap := by
  ext G
  rw [Submodule.mem_map_equiv, Subalgebra.mem_toSubmodule, ← mem_commSeq_iff]
  simp

end Published2.Links.QSchurKernels
