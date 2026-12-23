/-
Jimbo's R-matrix commutes with the quantum group of gl_n.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.GlVectorRep
import Canon.QuantumGroup.JimboRMatrix
import Mathlib.Tactic.Module

/-!
# Jimbo's R-matrix and the square of the vector representation

Jimbo's R-matrix commutes with the action of `U_q(gl_n)` on the square of its vector representation.

## Main result

* `Published2.QuantumMatrix.commute_jimboRMatrix_tensorRep`.
-/

open scoped TensorProduct

open QuantumGroup

namespace Published2.QuantumMatrix

section Values

variable {k : Type*} [CommRing k] (q : kˣ) {n : ℕ}

/-- Jimbo's R-matrix on the square of a basis vector. -/
theorem jimboRMatrix_same (a : Fin n) :
    jimboRMatrix q n (Pi.single a 1 ⊗ₜ[k] Pi.single a 1) =
      (q : k) • (Pi.single a 1 ⊗ₜ[k] Pi.single a 1) := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin n)) (Pi.basisFun k (Fin n)) a a
  simp only [Pi.basisFun_apply] at h
  rw [← h, jimboRMatrix, Module.Basis.constr_basis]
  simp

/-- Jimbo's R-matrix on two basis vectors in increasing order. -/
theorem jimboRMatrix_lt {a b : Fin n} (hab : a < b) :
    jimboRMatrix q n (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
      Pi.single b 1 ⊗ₜ[k] Pi.single a 1 := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin n)) (Pi.basisFun k (Fin n)) a b
  simp only [Pi.basisFun_apply] at h
  rw [← h, jimboRMatrix, Module.Basis.constr_basis]
  simp [hab.ne, hab.not_gt]

/-- Jimbo's R-matrix on two basis vectors in decreasing order. -/
theorem jimboRMatrix_gt {a b : Fin n} (hab : b < a) :
    jimboRMatrix q n (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
      Pi.single b 1 ⊗ₜ[k] Pi.single a 1 +
        ((q : k) - ((q⁻¹ : kˣ) : k)) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin n)) (Pi.basisFun k (Fin n)) a b
  simp only [Pi.basisFun_apply] at h
  rw [← h, jimboRMatrix, Module.Basis.constr_basis]
  simp [hab, hab.ne']

/-- Two linear maps on `k^n ⊗ k^n` agree if they agree on the standard basis. -/
theorem ext_single {M : Type*} [AddCommGroup M] [Module k M]
    {f g : (Fin n → k) ⊗[k] (Fin n → k) →ₗ[k] M}
    (h : ∀ a b, f (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) = g (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)) :
    f = g :=
  ((Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))).ext fun p => by
    rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Pi.basisFun_apply]
    exact h p.1 p.2

variable {q} {s t : Fin n}

/-- An index different from two consecutive ones is below both or above both. -/
theorem lt_or_gt_of_ne_of_ne (hst : (s : ℕ) + 1 = t) {c : Fin n} (hs : c ≠ s) (ht : c ≠ t) :
    c < s ∧ c < t ∨ s < c ∧ t < c := by
  rw [ne_eq, Fin.ext_iff] at hs ht
  simp only [Fin.lt_def]
  omega

/-- Jimbo's R-matrix commutes with `e ⊗ κ + 1 ⊗ e` when `e` sends the basis vector `t` to its
predecessor `s` and the others to `0`, and `κ` is diagonal with entries `q` at `s` and `q⁻¹` at
`t`. -/
theorem commute_jimboRMatrix_raise (hst : (s : ℕ) + 1 = t) {e κ : Module.End k (Fin n → k)}
    (he : e (Pi.single t 1) = Pi.single s 1) (he0 : ∀ b, b ≠ t → e (Pi.single b 1) = 0)
    (hκs : κ (Pi.single s 1) = (q : k) • Pi.single s 1)
    (hκt : κ (Pi.single t 1) = ((q⁻¹ : kˣ) : k) • Pi.single t 1)
    (hκ : ∀ b, b ≠ s → b ≠ t → κ (Pi.single b 1) = Pi.single b 1) :
    Commute (jimboRMatrix q n) (TensorProduct.map e κ + TensorProduct.map LinearMap.id e) := by
  have hlt : s < t := Fin.lt_def.2 (by omega)
  refine ext_single fun a b => ?_
  rcases eq_or_ne b t with rfl | hb
  · rcases eq_or_ne a b with rfl | ha
    · simp [he, hκt, jimboRMatrix_same, jimboRMatrix_lt q hlt, jimboRMatrix_gt q hlt, smul_smul]
      module
    · rcases eq_or_ne a s with rfl | hs
      · simp [he, he0 _ hlt.ne, hκs, jimboRMatrix_same, jimboRMatrix_lt q hlt]
      · rcases lt_or_gt_of_ne_of_ne hst hs ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [he, he0 _ ha, hκ _ hs ha, jimboRMatrix_lt q h₁, jimboRMatrix_lt q h₂]
        · simp [he, he0 _ ha, hκ _ hs ha, jimboRMatrix_gt q h₁, jimboRMatrix_gt q h₂]
  · rcases eq_or_ne a t with rfl | ha
    · rcases eq_or_ne b s with rfl | hs
      · simp [he, he0 _ hlt.ne, hκs, jimboRMatrix_same, jimboRMatrix_gt q hlt, smul_smul, sub_mul]
        module
      · rcases lt_or_gt_of_ne_of_ne hst hs hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [he, he0 _ hb, hκ _ hs hb, jimboRMatrix_gt q h₁, jimboRMatrix_gt q h₂, add_comm]
        · simp [he, he0 _ hb, hκ _ hs hb, jimboRMatrix_lt q h₁, jimboRMatrix_lt q h₂]
    · rcases lt_trichotomy a b with h | rfl | h
      · simp [he0 _ ha, he0 _ hb, jimboRMatrix_lt q h]
      · simp [he0 _ ha, jimboRMatrix_same]
      · simp [he0 _ ha, he0 _ hb, jimboRMatrix_gt q h]

/-- Jimbo's R-matrix commutes with `f ⊗ 1 + κ ⊗ f` when `f` sends the basis vector `s` to its
successor `t` and the others to `0`, and `κ` is diagonal with entries `q⁻¹` at `s` and `q` at
`t`. -/
theorem commute_jimboRMatrix_lower (hst : (s : ℕ) + 1 = t) {f κ : Module.End k (Fin n → k)}
    (hf : f (Pi.single s 1) = Pi.single t 1) (hf0 : ∀ b, b ≠ s → f (Pi.single b 1) = 0)
    (hκs : κ (Pi.single s 1) = ((q⁻¹ : kˣ) : k) • Pi.single s 1)
    (hκt : κ (Pi.single t 1) = (q : k) • Pi.single t 1)
    (hκ : ∀ b, b ≠ s → b ≠ t → κ (Pi.single b 1) = Pi.single b 1) :
    Commute (jimboRMatrix q n) (TensorProduct.map f LinearMap.id + TensorProduct.map κ f) := by
  have hlt : s < t := Fin.lt_def.2 (by omega)
  refine ext_single fun a b => ?_
  rcases eq_or_ne b s with rfl | hb
  · rcases eq_or_ne a b with rfl | ha
    · simp [hf, hκs, jimboRMatrix_same, jimboRMatrix_lt q hlt, jimboRMatrix_gt q hlt, smul_smul,
        ← TensorProduct.smul_tmul']
      module
    · rcases eq_or_ne a t with rfl | ht
      · simp [hf, hf0 _ hlt.ne', hκt, jimboRMatrix_same, jimboRMatrix_gt q hlt, smul_smul,
          ← TensorProduct.smul_tmul', sub_mul]
        module
      · rcases lt_or_gt_of_ne_of_ne hst ha ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [hf, hf0 _ ha, hκ _ ha ht, jimboRMatrix_lt q h₁, jimboRMatrix_lt q h₂]
        · simp [hf, hf0 _ ha, hκ _ ha ht, jimboRMatrix_gt q h₁, jimboRMatrix_gt q h₂]
  · rcases eq_or_ne a s with rfl | ha
    · rcases eq_or_ne b t with rfl | ht
      · simp [hf, hf0 _ hlt.ne', hκt, jimboRMatrix_same, jimboRMatrix_lt q hlt,
          ← TensorProduct.smul_tmul']
      · rcases lt_or_gt_of_ne_of_ne hst hb ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [hf, hf0 _ hb, hκ _ hb ht, jimboRMatrix_gt q h₁, jimboRMatrix_gt q h₂, add_comm]
        · simp [hf, hf0 _ hb, hκ _ hb ht, jimboRMatrix_lt q h₁, jimboRMatrix_lt q h₂]
    · rcases lt_trichotomy a b with h | rfl | h
      · simp [hf0 _ ha, hf0 _ hb, jimboRMatrix_lt q h]
      · simp [hf0 _ ha, jimboRMatrix_same]
      · simp [hf0 _ ha, hf0 _ hb, jimboRMatrix_gt q h]

/-- Jimbo's R-matrix commutes with the square of a diagonal operator. -/
theorem commute_jimboRMatrix_diagonal {κ : Module.End k (Fin n → k)} {c : Fin n → k}
    (hκ : ∀ b, κ (Pi.single b 1) = c b • Pi.single b 1) :
    Commute (jimboRMatrix q n) (TensorProduct.map κ κ) := by
  refine ext_single fun a b => ?_
  rcases lt_trichotomy a b with h | rfl | h
  · simp [hκ, jimboRMatrix_lt q h, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
  · simp [hκ, jimboRMatrix_same, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
  · simp [hκ, jimboRMatrix_gt q h, ← TensorProduct.smul_tmul', smul_smul, mul_comm]

end Values

/-- On a tensor product, an element with `Δ x = x ⊗ 1 + g ⊗ x` acts as `x ⊗ 1 + g ⊗ x`. -/
theorem tensorRep_of_comul_eq_add {R A V W : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] (ρ : A →ₐ[R] Module.End R V)
    (σ : A →ₐ[R] Module.End R W) {g x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + g ⊗ₜ[R] x) :
    Hopf.tensorRep ρ σ x =
      TensorProduct.map (ρ x) LinearMap.id + TensorProduct.map (ρ g) (σ x) := by
  rw [Hopf.tensorRep_apply, hx, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
    Module.endTensorEndAlgHom_apply, map_one]
  rfl

section Rep

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- Jimbo's R-matrix commutes with the action of `U_q(gl_n)` on the square of the vector
representation. -/
theorem commute_jimboRMatrix_tensorRep (u : Uq k q (glLattice n)) :
    Commute (jimboRMatrix q n)
      (Hopf.tensorRep (glVectorRep q n hq) (glVectorRep q n hq) u) := by
  have hK : ∀ (μ : Fin n → ℤ) (b : Fin n), glVectorRep q n hq (Uq.K k q (glLattice n) μ)
      (Pi.single b 1) = ((q ^ μ b : kˣ) : k) • Pi.single b 1 := fun μ b => by
    ext a
    simp [glVectorRep, Matrix.mulVec_single, Pi.single_apply]
  have hr : ∀ (i : Fin (n - 1)) (b : Fin n), (glLattice n).root i b =
      (if b.1 = i.1 then 1 else 0) - if b.1 = i.1 + 1 then 1 else 0 := fun i b => by
    simp [glLattice, Pi.single_apply, Fin.ext_iff]
  induction u using Uq.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
  | K μ =>
    rw [Hopf.tensorRep_of_isGroupLikeElem _ _ (Uq.isGroupLikeElem_K μ)]
    exact commute_jimboRMatrix_diagonal (hK μ)
  | E i =>
    have hi := i.isLt
    have h := commute_jimboRMatrix_raise (q := q) (s := (⟨i, by omega⟩ : Fin n))
      (t := ⟨i + 1, by omega⟩) (e := glVectorRep q n hq (Uq.E k q (glLattice n) i))
      (κ := glVectorRep q n hq (Uq.K k q (glLattice n) ((glLattice n).root i))) rfl
      (by simp [GlVectorRep.vector_E]) (fun b hb => by simp [GlVectorRep.vector_E, hb.symm])
      (by rw [hK, hr]; simp) (by rw [hK, hr]; simp)
      (fun b hs ht => by rw [hK, hr]; simp [Fin.ext_iff.not.1 hs, Fin.ext_iff.not.1 ht])
    rw [Hopf.tensorRep_of_comul_eq _ _ (g := Uq.K k q (glLattice n) ((glLattice n).root i))
      (by rw [Uq.comul_apply, Uq.comul_E])]
    exact h
  | F i =>
    have hi := i.isLt
    have h := commute_jimboRMatrix_lower (q := q) (s := (⟨i, by omega⟩ : Fin n))
      (t := ⟨i + 1, by omega⟩) (f := glVectorRep q n hq (Uq.F k q (glLattice n) i))
      (κ := glVectorRep q n hq (Uq.K k q (glLattice n) (-(glLattice n).root i))) rfl
      (by simp [GlVectorRep.vector_F]) (fun b hb => by simp [GlVectorRep.vector_F, hb.symm])
      (by rw [hK, Pi.neg_apply, hr]; simp) (by rw [hK, Pi.neg_apply, hr]; simp)
      (fun b hs ht => by
        rw [hK, Pi.neg_apply, hr]; simp [Fin.ext_iff.not.1 hs, Fin.ext_iff.not.1 ht])
    rw [tensorRep_of_comul_eq_add _ _ (g := Uq.K k q (glLattice n) (-(glLattice n).root i))
      (by rw [Uq.comul_apply, Uq.comul_F])]
    exact h

end Rep

end Published2.QuantumMatrix
