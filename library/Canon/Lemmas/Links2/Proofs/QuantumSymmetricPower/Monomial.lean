import Canon.Lemmas.Homfly.SymmetricColoured.Model
import Canon.Lemmas.Links2.QuantumSymmetricPower.Values
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The monomial module and the quantum symmetric powers

The proof about coloured HOMFLY polynomials lets the quantum group of type `A_m` act by matrices on
the monomials of degree `n` in the colours `0, …, m`, through `Homfly.SymColour.monoRep`. The
official notion is the quantum symmetric power `Published2.QuantumSymmetricPower.slRep` of the
vector representation in `m + 1` variables, an action by linear maps.

## Main results

* `Published2.Links.SymmetricPower.monoRep_eq`: the matrices of the proofs are those of the official
  action in the basis of monomials, for every parameter `v` with `v² ≠ 1`.
* `Published2.Links.SymmetricPower.symRep_eq`: the same at the parameter `s ^ D`.
-/

noncomputable section

open QuantumGroup Homfly.SymColour Published2.QuantumSymmetricPower

namespace Published2.Links.SymmetricPower

/-- The vectors of exponents of the monomials of degree `n` in `m + 1` variables, as functions on
the colours `0, …, m` and as functions on the natural numbers that vanish beyond `m`. -/
def monoEquiv (m n : ℕ) : Finset.finAntidiagonal (m + 1) n ≃ Mono m n where
  toFun a := ⟨(Finsupp.equivFunOnFinite.symm a.1).embDomain Fin.valEmbedding, by
    rw [Finset.mem_finsuppAntidiag, Finset.sum_range]
    refine ⟨?_, fun c hc => ?_⟩
    · have h := Finset.mem_finAntidiagonal.1 a.2
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
      exact Finsupp.embDomain_apply_self Fin.valEmbedding _ i
    · rw [Finsupp.support_embDomain, Finset.mem_map] at hc
      obtain ⟨i, -, rfl⟩ := hc
      exact Finset.mem_range.2 i.isLt⟩
  invFun a := ⟨fun i => a.1 i, by
    rw [Finset.mem_finAntidiagonal]
    have h := (Finset.mem_finsuppAntidiag.1 a.2).1
    rwa [Finset.sum_range] at h⟩
  left_inv a := Subtype.ext <| funext fun i => Finsupp.embDomain_apply_self Fin.valEmbedding _ i
  right_inv a := Subtype.ext <| Finsupp.ext fun c => by
    by_cases hc : c < m + 1
    · exact Finsupp.embDomain_apply_self Fin.valEmbedding _ (⟨c, hc⟩ : Fin (m + 1))
    · rw [a.apply_eq_zero (by omega)]
      exact Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨i, hi⟩ => hc (hi ▸ i.isLt)

variable {m n : ℕ}

/-- The exponents of a monomial in the two descriptions. -/
theorem vec_monoEquiv (a : Finset.finAntidiagonal (m + 1) n) (i : Fin (m + 1)) :
    (monoEquiv m n a).vec i = a.1 i :=
  congrArg Nat.cast (Finsupp.embDomain_apply_self Fin.valEmbedding _ i)

/-- Two vectors of exponents that vanish beyond `m` agree if they agree on the colours `0, …, m`. -/
theorem eq_vec_iff {a : ℕ → ℤ} (ha : ∀ c, m < c → a c = 0)
    (b : Finset.finAntidiagonal (m + 1) n) :
    (monoEquiv m n b).vec = a ↔ ∀ i : Fin (m + 1), (b.1 i : ℤ) = a i := by
  refine ⟨fun h i => by rw [← h, vec_monoEquiv], fun h => funext fun c => ?_⟩
  by_cases hc : c < m + 1
  · exact (vec_monoEquiv b ⟨c, hc⟩).trans (h ⟨c, hc⟩)
  · rw [ha c (by omega)]
    exact congrArg Nat.cast ((monoEquiv m n b).apply_eq_zero (by omega))

variable (m n) in
/-- The basis of monomials of a quantum symmetric power. -/
def monoBasis (k : Type*) [Field k] :
    Module.Basis (Mono m n) k (Finset.finAntidiagonal (m + 1) n →₀ k) :=
  Finsupp.basisSingleOne.reindex (monoEquiv m n)

variable {k : Type*} [Field k]

/-- The quantum integers of the proofs are the official ones when `v² ≠ 1`. -/
theorem qInt_eq {v : kˣ} (hv : v ^ 2 ≠ 1) (a : ℤ) :
    Homfly.SymColour.qInt v a = QuantumGroup.qInt v a := by
  have h : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0 := fun h => hv <| by
    rw [sub_eq_zero, Units.val_inj] at h
    rw [sq]
    nth_rewrite 2 [h]
    exact mul_inv_cancel v
  rw [Homfly.SymColour.qInt, ← sub_inv_mul_qInt, mul_div_cancel_left₀ _ h]

/-- The entries of the matrix of a linear map in the basis of monomials. -/
theorem toMatrix_monoBasis (f : Module.End k (Finset.finAntidiagonal (m + 1) n →₀ k))
    (r c : Finset.finAntidiagonal (m + 1) n) :
    LinearMap.toMatrixAlgEquiv (monoBasis m n k) f (monoEquiv m n r) (monoEquiv m n c) =
      f (Finsupp.single c 1) r := by
  simp [LinearMap.toMatrixAlgEquiv_apply, monoBasis]

/-- The matrix of an exchange of variables in the basis of monomials. -/
theorem toMatrix_exchange (v : kˣ) {i j : ℕ} (hi : i < m + 1) (hj : j < m + 1) :
    LinearMap.toMatrixAlgEquiv (monoBasis m n k) (exchange v ⟨i, hi⟩ ⟨j, hj⟩) =
      Matrix.shiftMatrix Mono.vec (Pi.single i 1 - Pi.single j 1) fun a =>
        QuantumGroup.qInt v (a j) := by
  classical
  ext r c
  obtain ⟨r, rfl⟩ := (monoEquiv m n).surjective r
  obtain ⟨c, rfl⟩ := (monoEquiv m n).surjective c
  rw [toMatrix_monoBasis, Matrix.shiftMatrix, Matrix.of_apply]
  have hcj : (monoEquiv m n c).vec j = c.1 ⟨j, hj⟩ := vec_monoEquiv c ⟨j, hj⟩
  rw [hcj]
  by_cases h : c.1 ⟨j, hj⟩ = 0
  · rw [exchange_single_of_eq_zero v _ _ h, h, Nat.cast_zero,
      QuantumGroup.qInt_zero, ite_self]
    rfl
  · rw [exchange_single v _ _ h, one_mul, Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [eq_vec_iff, Subtype.ext_iff, funext_iff]
    · refine forall_congr' fun l => ?_
      have h1 := single_le h l
      have h2 := vec_monoEquiv c l
      simp only [replace, Pi.add_apply, Pi.sub_apply, h2, Pi.single_apply, Fin.ext_iff] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · intro l hl
      have h2 : (monoEquiv m n c).vec l = 0 :=
        congrArg Nat.cast ((monoEquiv m n c).apply_eq_zero hl)
      rw [Pi.add_apply, Pi.sub_apply, h2, Pi.single_eq_of_ne (by omega),
        Pi.single_eq_of_ne (by omega), sub_zero, add_zero]

/-- The matrix of the torus at `e_i - e_(i+1)` in the basis of monomials. -/
theorem toMatrix_torus (v : kˣ) (i : Fin m) :
    LinearMap.toMatrixAlgEquiv (monoBasis m n k)
        (torus v (Pi.single i.castSucc 1 - Pi.single i.succ 1)) = monoK v i 1 := by
  classical
  ext r c
  obtain ⟨r, rfl⟩ := (monoEquiv m n).surjective r
  obtain ⟨c, rfl⟩ := (monoEquiv m n).surjective c
  rw [toMatrix_monoBasis, monoK, Matrix.shiftMatrix, Matrix.of_apply, torus_single, one_mul,
    Finsupp.single_apply, add_zero]
  refine if_congr ?_ ?_ rfl
  · rw [Mono.vec_injective.eq_iff, (monoEquiv m n).injective.eq_iff, eq_comm]
  · have h1 := vec_monoEquiv c i.castSucc
    have h2 := vec_monoEquiv c i.succ
    rw [Fin.val_castSucc] at h1
    rw [Fin.val_succ] at h2
    rw [h1, h2]
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

variable (m n) in
/-- **The matrices of the monomial module are those of the quantum symmetric power** in the basis of
monomials, for every parameter `v` with `v² ≠ 1`. -/
theorem monoRep_eq (v : kˣ) (hv : v ^ 2 ≠ 1) :
    monoRep v m n =
      (LinearMap.toMatrixAlgEquiv (monoBasis m n k) : _ →ₐ[k] _).comp (slRep v (m + 1) n hv) := by
  have hE (i : Fin m) : monoE v i = LinearMap.toMatrixAlgEquiv (monoBasis m n k)
      (slRep v (m + 1) n hv (Uq.E k v (RootDatum.rootLattice (glCartan (m + 1))) i)) := by
    simp only [monoE, stepVec, qInt_eq hv]
    exact (toMatrix_exchange v _ _).symm.trans
      (congrArg _ (slRep_E v (m + 1) n hv i).symm)
  have hF (i : Fin m) : monoF v i = LinearMap.toMatrixAlgEquiv (monoBasis m n k)
      (slRep v (m + 1) n hv (Uq.F k v (RootDatum.rootLattice (glCartan (m + 1))) i)) := by
    simp only [monoF, stepVec, neg_sub, qInt_eq hv]
    exact (toMatrix_exchange v _ _).symm.trans
      (congrArg _ (slRep_F v (m + 1) n hv i).symm)
  exact Uq.hom_ext_rootLattice (fun i => (Uq.liftRootLattice_E ..).trans (hE i))
    (fun i => (Uq.liftRootLattice_F ..).trans (hF i)) fun i =>
      (Uq.liftRootLattice_K_single ..).trans <|
        (toMatrix_torus v i).symm.trans (congrArg _ (slRep_K v (m + 1) n hv i).symm)

variable (m n) in
/-- The matrices of the monomial module at the parameter `s ^ D` are those of the quantum symmetric
power, when this parameter is not `1` or `-1`. -/
theorem symRep_eq (s : kˣ) (hs : (s ^ (CartanDatum.typeA m).index) ^ 2 ≠ 1) :
    symRep m n s =
      (LinearMap.toMatrixAlgEquiv (monoBasis m n k) : _ →ₐ[k] _).comp
        (slRep (s ^ (CartanDatum.typeA m).index) (m + 1) n hs) :=
  monoRep_eq m n _ hs

end Published2.Links.SymmetricPower
