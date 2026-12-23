/-
The braiding of the vector representations of a product of general linear groups.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.GlBraiding
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepBraiding
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying
import Canon.Lemmas.FurtherNotions.QuiverTensor.VertexVector
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BraidingQuiver

/-!
# The braiding of the vector representations of `∏ GL_(d v)`

* `FurtherNotions.QuiverTensor.vertexData d q`: the standard form on the weights.
* `FurtherNotions.QuiverTensor.vertexVec d q v`: the vector representation of the factor at `v`.
* `FurtherNotions.QuiverTensor.braiding_vertexVec`: the braiding of two vector representations is given
  by the R-matrix of the quiver algebras.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius ChainFactorization
open FurtherProofs.QuiverAzumaya FurtherNotions.ModuliAlgebra

namespace FurtherNotions.QuiverTensor

variable {V : Type*} [DecidableEq V] [Fintype V] (d : V → ℕ) (q : ℂˣ)

/-- The data of `∏ GL_(d v)` with the form `(ε_s, ε_t) = δ_st` and the root `q` of `q`. -/
def vertexData : RibbonDatum (vertexDatum d) ℂ q where
  denom := 1
  denom_ne_zero := one_ne_zero
  form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ∑ s, x s * y s)
      (fun y y' => by simp [mul_add, Finset.sum_add_distrib]))
    (fun x x' => AddMonoidHom.ext fun y => by simp [add_mul, Finset.sum_add_distrib])
  form_symm x y := by simp [mul_comm]
  form_root x p := by
    change ∑ s, x s * vertexRoot d p s = 1 * (1 * vertexCoroot d p x)
    simp [vertexCoroot_apply, vertexRoot, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  qRoot := q
  qRoot_zpow := zpow_one q
  parity := 0
  parity_root _ := rfl

variable {d} {v w : V}

/-- A basis vector of a vector representation. -/
abbrev vertexBasis {v : V} (a : Fin (d v)) : (vertexVector d q v).obj.V :=
  (Pi.single a 1 : Fin (d v) → ℂ)

theorem vertexBasis_mem_weight (a : Fin (d v)) :
    vertexBasis q a ∈ (vertexVector d q v).obj.weight (Pi.single (slot d v a) 1) :=
  single_mem_coordDegree ℂ _ a 1

variable (v) in
/-- An element that goes to `b` at the vertex `v` acts as `b`. -/
theorem rho_vertexVector {a : RestrictedUq (vertexDatum d).latticeDatum ℂ q}
    {b : RestrictedUq (gl (d v)).latticeDatum ℂ q} (h : vertexHom d v q a = b) (u : Fin (d v) → ℂ) :
    (vertexVector d q v).obj.ρ a u = (glVector (d v) q).obj.ρ b u :=
  congrArg (fun b => vectorAction (d v) q b u) h

/-- The first basis vector is a highest weight vector. -/
theorem rho_E_vertexBasis (h : 0 < d v) (p : Σ v, Fin (d v - 1)) {n : ℕ} (hn : n ≠ 0) :
    (vertexVector d q v).obj.ρ (RestrictedUq.E (vertexDatum d).latticeDatum ℂ q p n)
      (vertexBasis q ⟨0, h⟩) = 0 := by
  by_cases hp : p.1 = v
  · obtain ⟨v, p⟩ := p
    subst hp
    exact (rho_vertexVector q v (vertexHom_E_self d v q p n) _).trans
      (rho_E_basisVec (d v) q h p hn)
  · exact (vertexAction_E_of_ne d q hp n _).trans (if_neg hn)

/-- The lowering operators at the vertex. -/
theorem rho_F_vertexBasis (p : Fin (d v - 1)) (a : Fin (d v)) :
    (vertexVector d q v).obj.ρ (RestrictedUq.F (vertexDatum d).latticeDatum ℂ q ⟨v, p⟩ 1)
      (vertexBasis q a) = if a = lowIdx p then vertexBasis q (highIdx p) else 0 :=
  (rho_vertexVector q v (vertexHom_F_self d v q p 1) _).trans (rho_F_basisVec (d v) q p a)

/-- The lowering operators at the other vertices. -/
theorem rho_F_vertexBasis_of_ne {p : Σ v, Fin (d v - 1)} (hp : p.1 ≠ v) (a : Fin (d v)) :
    (vertexVector d q v).obj.ρ (RestrictedUq.F (vertexDatum d).latticeDatum ℂ q p 1)
      (vertexBasis q a) = 0 :=
  (vertexAction_F_of_ne d q hp 1 _).trans (if_neg one_ne_zero)

/-- The action of the torus element of the negative of a simple root at the vertex. -/
theorem rho_K_vertexBasis (p : Fin (d v - 1)) (a : Fin (d v)) :
    (vertexVector d q v).obj.ρ (RestrictedUq.K (vertexDatum d).latticeDatum ℂ q
        (-(vertexDatum d).latticeDatum.root ⟨v, p⟩)) (vertexBasis q a) =
      (if a = lowIdx p then (q : ℂ)⁻¹ else if a = highIdx p then (q : ℂ) else 1) •
        vertexBasis q a := by
  refine (rho_vertexVector q v ((vertexHom_K d v q _).trans (congrArg _ ?_)) _).trans
    (rho_K_basisVec (d v) q p a)
  refine AddMonoidHom.ext fun x => congrArg Neg.neg ?_
  exact congrArg (1 • ·) (coroot_vertexWeights d v p x)

/-- The action of the torus elements of the simple roots at the other vertices. -/
theorem rho_K_vertexBasis_of_ne {p : Σ v, Fin (d v - 1)} (hp : p.1 ≠ v) (a : Fin (d v)) :
    (vertexVector d q v).obj.ρ (RestrictedUq.K (vertexDatum d).latticeDatum ℂ q
        (-(vertexDatum d).latticeDatum.root p)) (vertexBasis q a) = vertexBasis q a := by
  refine (rho_vertexVector q v (b := 1) ((vertexHom_K d v q _).trans ?_) _).trans
    (by rw [map_one]; rfl)
  refine (congrArg _ (AddMonoidHom.ext fun x => ?_)).trans (RestrictedUq.K_zero ..)
  refine (congrArg Neg.neg ?_).trans neg_zero
  exact (congrArg (1 • ·) (coroot_vertexWeights_of_ne d v hp x)).trans (smul_zero _)

/-- On a vector and a highest weight vector the R-matrix is `q^(-B)`. -/
theorem rMatrix_vertexBasis_zero (h : 0 < d w) (a : Fin (d v)) :
    rMatrix (vertexData d q) (vertexVector d q v) (vertexVector d q w)
        (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q ⟨0, h⟩) =
      (if slot d v a = slot d w ⟨0, h⟩ then (q : ℂ)⁻¹ else 1) •
        (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q ⟨0, h⟩) := by
  classical
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ _ _ (vertexBasis_mem_weight q a)
    (vertexBasis_mem_weight q ⟨0, h⟩), map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, FreeLusztigRep.finsum_flipAction_apply _ _ isQuasiRMatrix_quasiFamily,
    LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero _ _
      isQuasiRMatrix_quasiFamily (vertexBasis_mem_weight q ⟨0, h⟩) (vertexBasis_mem_weight q a)
      fun p n hn => rho_E_vertexBasis q h p hn, TensorProduct.comm_tmul]
  congr 1
  simp only [RibbonDatum.bicharacter, vertexData, AddMonoidHom.mk'_apply, Pi.single_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> simp_all

/-- The operator `F_p` on a product of two vector representations. -/
abbrev pairF (v w : V) (p : Σ v, Fin (d v - 1)) :
    Module.End ℂ ((vertexVector d q v).obj.V ⊗[ℂ] (vertexVector d q w).obj.V) :=
  (vertexVector d q v ⊗ vertexVector d q w).obj.ρ
    (RestrictedUq.F (vertexDatum d).latticeDatum ℂ q p 1)

/-- The exchange of the factors after the R-matrix. -/
def exchange (v w : V) : (vertexVector d q v).obj.V ⊗[ℂ] (vertexVector d q w).obj.V →ₗ[ℂ]
    (vertexVector d q w).obj.V ⊗[ℂ] (vertexVector d q v).obj.V :=
  (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ
    rMatrix (vertexData d q) (vertexVector d q v) (vertexVector d q w)

/-- It commutes with the lowering operators. -/
theorem exchange_pairF (p : Σ v, Fin (d v - 1))
    (x : (vertexVector d q v).obj.V ⊗[ℂ] (vertexVector d q w).obj.V) :
    exchange q v w (pairF q v w p x) = pairF q w v p (exchange q v w x) := by
  obtain ⟨c, hc⟩ := exists_braiding (vertexData d q) (vertexVector d q v) (vertexVector d q w)
  have h := LinearMap.congr_fun (c.hom.2.1 (RestrictedUq.F (vertexDatum d).latticeDatum ℂ q p 1)) x
  rw [hc] at h
  exact h

/-- On the square of a vector representation. -/
theorem exchange_self (a b : Fin (d v)) :
    exchange q v v (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q b) =
      (if a = b then (q : ℂ)⁻¹ else 1) • (vertexBasis q b ⊗ₜ[ℂ] vertexBasis q a) +
        (if a < b then (q : ℂ)⁻¹ - q else 0) • (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q b) := by
  refine apply_eq_of_commute q (fun a b : Fin (d v) => vertexBasis q a ⊗ₜ[ℂ] vertexBasis q b)
    (exchange q v v) (fun p => pairF q v v ⟨v, p⟩) (fun p => exchange_pairF q ⟨v, p⟩)
    (fun p a b => ?_) (fun h a => ?_) a b
  · refine (LusztigRep.tensor_F_one_apply_tmul _ _ _ _ _).trans ?_
    rw [rho_F_vertexBasis, rho_F_vertexBasis, rho_K_vertexBasis, ← TensorProduct.smul_tmul']
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : b = lowIdx p
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, TensorProduct.tmul_zero, smul_zero]
    · by_cases h : a = lowIdx p
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, TensorProduct.zero_tmul]
  · refine (congrArg (TensorProduct.comm ℂ _ _) (rMatrix_vertexBasis_zero q h a)).trans ?_
    rw [map_smul, TensorProduct.comm_tmul, if_congr (slot_injective d v).eq_iff rfl rfl]

/-- On the product of the vector representations of two different vertices. -/
theorem exchange_of_ne (hvw : v ≠ w) (a : Fin (d v)) (b : Fin (d w)) :
    exchange q v w (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q b) =
      vertexBasis q b ⊗ₜ[ℂ] vertexBasis q a := by
  obtain ⟨b, hb⟩ := b
  induction b with
  | zero =>
    refine (congrArg (TensorProduct.comm ℂ _ _) (rMatrix_vertexBasis_zero q hb a)).trans ?_
    rw [if_neg fun h => hvw (congrArg Sigma.fst h), one_smul, TensorProduct.comm_tmul]
  | succ b ih =>
    let p : Fin (d w - 1) := ⟨b, by omega⟩
    have h := exchange_pairF q ⟨w, p⟩ (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q (lowIdx p))
    have h1 : pairF q v w ⟨w, p⟩ (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q (lowIdx p)) =
        vertexBasis q a ⊗ₜ[ℂ] vertexBasis q (highIdx p) := by
      refine (LusztigRep.tensor_F_one_apply_tmul _ _ _ _ _).trans ?_
      rw [rho_K_vertexBasis_of_ne q hvw.symm, rho_F_vertexBasis_of_ne q (v := v) hvw.symm a,
        rho_F_vertexBasis, if_pos rfl, TensorProduct.zero_tmul, add_zero]
    have h2 : pairF q w v ⟨w, p⟩ (vertexBasis q (lowIdx p) ⊗ₜ[ℂ] vertexBasis q a) =
        vertexBasis q (highIdx p) ⊗ₜ[ℂ] vertexBasis q a := by
      refine (LusztigRep.tensor_F_one_apply_tmul _ _ _ _ _).trans ?_
      rw [rho_F_vertexBasis_of_ne q (v := v) hvw.symm a, rho_F_vertexBasis, if_pos rfl,
        TensorProduct.tmul_zero, zero_add]
    exact (congrArg (exchange q v w) h1).symm.trans
      (h.trans ((congrArg (pairF q w v ⟨w, p⟩) (ih _)).trans h2))

variable (d) in
/-- The vector representation of the factor at `v`, as a locally finite-dimensional object. -/
def vertexVec (v : V) : LocallyFiniteLusztigRep (vertexDatum d) ℂ q := ofFree (vertexVector d q v)

omit [Fintype V] in
/-- The entries of the inverse of the braiding `R P` at one vertex. -/
theorem stdBraiding_inv_self_apply (a b : Fin (d v)) (y : Fin (d v) × Fin (d v)) :
    (stdBraiding ℂ q d).inv v v (a, b) y =
      (if y = (b, a) then if a = b then (q : ℂ)⁻¹ else 1 else 0) +
        if y = (a, b) then if a < b then (q : ℂ)⁻¹ - q else 0 else 0 := by
  rw [stdBraiding_inv_self, Matrix.mul_apply, Finset.sum_eq_single (b, a)]
  · simp [flipMat, rMat, glRMatrix_apply_eq, glRDiag, glROff, eq_comm]
  · rintro ⟨a', b'⟩ - h
    rw [flipMat, Matrix.of_apply, if_neg fun h' => h (Prod.ext h'.2.symm h'.1.symm), zero_mul]
  · simp

/-- **The braiding of two vector representations.** -/
theorem braiding_vertexVec (a : Fin (d v)) (b : Fin (d w)) :
    letI := braided (vertexData d q)
    lin (β_ (vertexVec d q v) (vertexVec d q w)).hom
        (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q b) =
      ∑ y, (stdBraiding ℂ q d).inv v w (a, b) y • (vertexBasis q y.1 ⊗ₜ[ℂ] vertexBasis q y.2) := by
  have h := braiding_map (vertexData d q) (X := vertexVec d q v) (Y := vertexVec d q w)
    (A := vertexVector d q v) (B := vertexVector d q w) (𝟙 _) (𝟙 _)
    (vertexBasis q a ⊗ₜ[ℂ] vertexBasis q b)
  refine h.trans ((LinearMap.congr_fun (TensorProduct.map_id (R := ℂ)) _).trans ?_)
  change exchange q v w _ = _
  by_cases hvw : v = w
  · subst hvw
    rw [exchange_self]
    simp only [stdBraiding_inv_self_apply, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [exchange_of_ne q hvw, stdBraiding_inv_ne q hvw, Finset.sum_eq_single (b, a)]
    · simp [flipMat]
    · rintro ⟨a', b'⟩ - h
      rw [flipMat, Matrix.of_apply, if_neg fun h' => h (Prod.ext h'.2.symm h'.1.symm), zero_smul]
    · simp

end FurtherNotions.QuiverTensor

end
