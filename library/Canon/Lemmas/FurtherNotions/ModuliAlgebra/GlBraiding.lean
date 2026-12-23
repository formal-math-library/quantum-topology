/-
The R-matrix of Rep_q(GL_N) on the square of the vector representation.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.Braiding
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.GlVector
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.ShortProofs.CharacterVariety.TorusBraiding

/-!
# The R-matrix of `Rep_q(GL_N)` on the square of the vector representation

* `FurtherNotions.ModuliAlgebra.rMatrix_glVector`: with the standard form on the weights it is the
  R-matrix `glRMatrix` at `q⁻¹`.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.ReductiveDatum
open QuantumGroup.QuiverFrobenius ChainFactorization TensorProduct ShortProofs

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable (N : ℕ) (q : ℂˣ)

variable {N} in
/-- A basis vector of the vector representation. -/
abbrev basisVec (a : Fin N) : (glVector N q).obj.V := (Pi.single a 1 : Fin N → ℂ)

/-- The basis vector with the number `a` has the weight `ε_a`. -/
theorem basisVec_mem_weight (a : Fin N) :
    basisVec q a ∈ (glVector N q).obj.weight (Pi.single a 1) :=
  single_mem_coordDegree ℂ _ a 1

/-- The lowering operator with the number `p` sends the lower of its two basis vectors to the higher
one and kills all others. -/
theorem rho_F_basisVec (p : Fin (N - 1)) (a : Fin N) :
    (glVector N q).obj.ρ (RestrictedUq.F (gl N).latticeDatum ℂ q p 1) (basisVec q a) =
      if a = lowIdx p then basisVec q (highIdx p) else 0 := by
  have h : (vectorRep N q (RestrictedUq.F (gl N).latticeDatum ℂ q p 1)).mulVec
      (Pi.single a 1 : Fin N → ℂ) = if a = lowIdx p then Pi.single (highIdx p) 1 else 0 := by
    rw [vectorRep_F, fMat, Matrix.single_mulVec_eq, Pi.single_apply]
    simp [eq_comm]
  exact h

/-- The action on the basis vectors of the torus element of the negative of a simple root: it is
`q⁻¹` on the lower one of the two that belong to the root, `q` on the higher one and one on all
others. -/
theorem rho_K_basisVec (p : Fin (N - 1)) (a : Fin N) :
    (glVector N q).obj.ρ (RestrictedUq.K (gl N).latticeDatum ℂ q (-(gl N).latticeDatum.root p))
        (basisVec q a) =
      (if a = lowIdx p then (q : ℂ)⁻¹ else if a = highIdx p then (q : ℂ) else 1) •
        basisVec q a := by
  have h : (vectorRep N q (RestrictedUq.K (gl N).latticeDatum ℂ q
      (-(gl N).latticeDatum.root p))).mulVec (Pi.single a 1 : Fin N → ℂ) =
        (if a = lowIdx p then (q : ℂ)⁻¹ else if a = highIdx p then (q : ℂ) else 1) •
          (Pi.single a 1 : Fin N → ℂ) := by
    rw [vectorRep_K, latticeDatum_gl_root, kMat_neg_coroot]
    funext b
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne b a with rfl | hb
    · rfl
    · simp [hb]
  exact h

/-- The first basis vector is a highest weight vector. -/
theorem rho_E_basisVec (h : 0 < N) (p : Fin (N - 1)) {n : ℕ} (hn : n ≠ 0) :
    (glVector N q).obj.ρ (RestrictedUq.E (gl N).latticeDatum ℂ q p n) (basisVec q ⟨0, h⟩) = 0 := by
  have h : (vectorRep N q (RestrictedUq.E (gl N).latticeDatum ℂ q p n)).mulVec
      (Pi.single ⟨0, h⟩ 1 : Fin N → ℂ) = 0 := by
    rw [vectorRep_E]
    match n with
    | 0 => exact absurd rfl hn
    | 1 =>
      have h0 : highIdx p ≠ ⟨0, h⟩ := fun h => by simpa [highIdx] using congrArg Fin.val h
      rw [eMat, Matrix.single_mulVec_eq, Pi.single_eq_of_ne h0, mul_zero, zero_smul]
    | n + 2 => exact Matrix.zero_mulVec _
  exact h

/-- On a vector and a highest weight vector the R-matrix is `q^(-B)`. -/
theorem rMatrix_basisVec_zero (h : 0 < N) (a : Fin N) :
    rMatrix (glData N q) (glVector N q) (glVector N q) (basisVec q a ⊗ₜ[ℂ] basisVec q ⟨0, h⟩) =
      (if a = ⟨0, h⟩ then (q : ℂ)⁻¹ else 1) • (basisVec q a ⊗ₜ[ℂ] basisVec q ⟨0, h⟩) := by
  classical
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ _ _ (basisVec_mem_weight N q a)
    (basisVec_mem_weight N q ⟨0, h⟩), map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, FreeLusztigRep.finsum_flipAction_apply _ _ isQuasiRMatrix_quasiFamily,
    LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero _ _
      isQuasiRMatrix_quasiFamily (basisVec_mem_weight N q ⟨0, h⟩) (basisVec_mem_weight N q a)
      fun p n hn => rho_E_basisVec N q h p hn, TensorProduct.comm_tmul]
  congr 1
  simp only [RibbonDatum.bicharacter, glData, AddMonoidHom.mk'_apply, Pi.single_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> simp_all

variable {N} in
/-- A map that commutes with the operators `F_p` of the square of the vector representation is given
by its values on the vectors `v ⊗ e_0`. -/
theorem apply_eq_of_commute {M : Type*} [AddCommGroup M] [Module ℂ M] (t : Fin N → Fin N → M)
    (T : M →ₗ[ℂ] M) (F : Fin (N - 1) → M →ₗ[ℂ] M) (hF : ∀ p x, T (F p x) = F p (T x))
    (ht : ∀ p a b, F p (t a b) =
      (if b = lowIdx p then (if a = lowIdx p then (q : ℂ)⁻¹ else if a = highIdx p then (q : ℂ)
        else 1) • t a (highIdx p) else 0) + if a = lowIdx p then t (highIdx p) b else 0)
    (h0 : ∀ (h : 0 < N) a, T (t a ⟨0, h⟩) = (if a = ⟨0, h⟩ then (q : ℂ)⁻¹ else 1) • t ⟨0, h⟩ a)
    (a b : Fin N) :
    T (t a b) = (if a = b then (q : ℂ)⁻¹ else 1) • t b a +
      (if a < b then (q : ℂ)⁻¹ - q else 0) • t a b := by
  obtain ⟨b, hb⟩ := b
  induction b generalizing a with
  | zero =>
    rw [if_neg (not_lt.2 (Fin.mk_le_of_le_val (Nat.zero_le _))), zero_smul, add_zero]
    exact h0 hb a
  | succ b ih =>
    let p : Fin (N - 1) := ⟨b, by omega⟩
    have hlt : lowIdx p < highIdx p := Nat.lt_succ_self b
    have h := hF p (t a (lowIdx p))
    have ihp : ∀ a, T (t a (lowIdx p)) = (if a = lowIdx p then (q : ℂ)⁻¹ else 1) • t (lowIdx p) a +
        (if a < lowIdx p then (q : ℂ)⁻¹ - q else 0) • t a (lowIdx p) := fun a => ih a _
    rw [ihp, ht, if_pos rfl, map_add, map_add, map_smul, map_smul, map_smul, ht, ht, if_pos rfl,
      if_pos rfl] at h
    change T (t a (highIdx p)) = (if a = highIdx p then (q : ℂ)⁻¹ else 1) • t (highIdx p) a +
      (if a < highIdx p then (q : ℂ)⁻¹ - q else 0) • t a (highIdx p)
    have hq : (q : ℂ) ≠ 0 := q.ne_zero
    rcases eq_or_ne a (lowIdx p) with rfl | h1
    · have h := congrArg ((q : ℂ) • ·) h
      simp only [if_true, ihp, hlt.ne, hlt.ne', hlt.not_gt, hlt, lt_irrefl, if_false, one_smul,
        zero_smul, add_zero, smul_add, smul_inv_smul₀ hq] at h ⊢
      rw [sub_smul, ← add_sub_assoc, eq_sub_iff_add_eq, h, add_comm]
    · rcases eq_or_ne a (highIdx p) with rfl | h2
      · simp [hlt.not_gt] at h ⊢
        exact (eq_inv_smul_iff₀ hq).2 h
      · have h3 : a < highIdx p ↔ a < lowIdx p := by
          have h1' := Fin.val_ne_of_ne h1
          rw [Fin.lt_def, Fin.lt_def, val_highIdx]
          omega
        simpa [h1, h2, h3] using h

/-- The operator `F_p` on the square of the vector representation. -/
abbrev squareF (p : Fin (N - 1)) :
    Module.End ℂ ((glVector N q).obj.V ⊗[ℂ] (glVector N q).obj.V) :=
  (glVector N q ⊗ glVector N q).obj.ρ (RestrictedUq.F (gl N).latticeDatum ℂ q p 1)

/-- The lowering operator on a product of two basis vectors is the sum of its actions on the
factors, where the torus element acts on the first factor if the second is lowered. -/
theorem squareF_basisVec (p : Fin (N - 1)) (a b : Fin N) :
    squareF N q p (basisVec q a ⊗ₜ[ℂ] basisVec q b) =
      (if b = lowIdx p then (if a = lowIdx p then (q : ℂ)⁻¹ else if a = highIdx p then (q : ℂ)
        else 1) • (basisVec q a ⊗ₜ[ℂ] basisVec q (highIdx p)) else 0) +
          if a = lowIdx p then basisVec q (highIdx p) ⊗ₜ[ℂ] basisVec q b else 0 := by
  refine (LusztigRep.tensor_F_one_apply_tmul _ _ _ _ _).trans ?_
  rw [rho_F_basisVec, rho_F_basisVec, rho_K_basisVec, ← TensorProduct.smul_tmul']
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : b = lowIdx p
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, TensorProduct.tmul_zero, smul_zero]
  · by_cases h : a = lowIdx p
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, TensorProduct.zero_tmul]

/-- **The R-matrix on the square of the vector representation.** -/
theorem rMatrix_glVector (a b : Fin N) :
    rMatrix (glData N q) (glVector N q) (glVector N q) (basisVec q a ⊗ₜ[ℂ] basisVec q b) =
      (if a = b then (q : ℂ)⁻¹ else 1) • (basisVec q a ⊗ₜ[ℂ] basisVec q b) +
        (if a < b then (q : ℂ)⁻¹ - q else 0) • (basisVec q b ⊗ₜ[ℂ] basisVec q a) := by
  obtain ⟨c, hc⟩ := exists_braiding (glData N q) (glVector N q) (glVector N q)
  let T : Module.End ℂ ((glVector N q).obj.V ⊗[ℂ] (glVector N q).obj.V) :=
    (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ rMatrix (glData N q) (glVector N q) (glVector N q)
  have hT : ∀ p x, T (squareF N q p x) = squareF N q p (T x) := fun p x => by
    have h := LinearMap.congr_fun (c.hom.2.1 (RestrictedUq.F (gl N).latticeDatum ℂ q p 1)) x
    rw [hc] at h
    exact h
  have h := apply_eq_of_commute q (fun a b => basisVec q a ⊗ₜ[ℂ] basisVec q b) T (squareF N q) hT
    (squareF_basisVec N q) (fun h a => by
      refine (congrArg (TensorProduct.comm ℂ _ _) (rMatrix_basisVec_zero N q h a)).trans ?_
      rw [map_smul, TensorProduct.comm_tmul]) a b
  refine (TensorProduct.comm ℂ _ _).injective (h.trans ?_)
  rw [map_add, map_smul, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul]

end FurtherNotions.ModuliAlgebra

end
