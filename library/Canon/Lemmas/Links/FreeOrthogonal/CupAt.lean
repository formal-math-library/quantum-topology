/-
The matrix of the map that inserts the cup of a free orthogonal quantum group.
-/
import Canon.Published.QuantumGroup.FreeOrthogonalCup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The matrix of `1_r ⊗ t_F ⊗ 1_s`

In the bases of words, the map `1_r ⊗ t_F ⊗ 1_s` takes the word `p q` to the words `p a b q`, with
the coefficient `F b a`.
-/

open Module PiTensorProduct TensorProduct

namespace Published.FreeOrthogonal

variable {n : ℕ}

theorem toMatrix_cupAt_append (F : Matrix (Fin n) (Fin n) ℂ) {r s : ℕ} (p p' : Fin r → Fin n)
    (q q' : Fin s → Fin n) (a b : Fin n) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n))
        (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)) (cupAt F r s)
        (Fin.append (Fin.append p' ![a, b]) q') (Fin.append p q) =
      if p' = p ∧ q' = q then F b a else 0 := by
  have h0 : ∀ {a b : ℕ} (x : Fin a → Fin n → ℂ) (y : Fin b → Fin n → ℂ),
      TensorPower.mulEquiv (tprod ℂ x ⊗ₜ[ℂ] tprod ℂ y) = tprod ℂ (Fin.append x y) :=
    fun x y => TensorPower.tprod_mul_tprod ℂ x y
  have h1 : (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)) (Fin.append p q) =
      tprod ℂ (Fin.append (fun i => Pi.single (p i) (1 : ℂ)) fun i => Pi.single (q i) (1 : ℂ)) := by
    rw [Basis.piTensorProduct_apply]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h2 : ∀ {k : ℕ} (x y : Fin k → Fin n),
      ∏ i, (Pi.single (x i) (1 : ℂ) : Fin n → ℂ) (y i) = if y = x then 1 else 0 := by
    intro k x y
    simp only [Pi.single_apply, funext_iff, Finset.prod_ite_zero, Finset.prod_const_one,
      Finset.mem_univ, true_imp_iff]
  rw [LinearMap.toMatrix_apply, h1, ← h0, cupAt, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, cup,
    TensorProduct.tmul_sum, map_sum, TensorProduct.sum_tmul, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  simp only [LinearEquiv.coe_coe, h0, Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Pi.basisFun_repr, h2, Fin.prod_univ_two]
  by_cases hp : p' = p <;> by_cases hq : q' = q <;> simp [hp, hq, Pi.single_apply]

/-- The coordinates of the vector `t_F`. -/
theorem toMatrix_cupAt_zero_zero (F : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (z : Fin 0 → Fin n) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n))
      (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)) (cupAt F 0 0) ![a, b] z = F b a := by
  have h1 : Fin.append (Fin.append ![] ![a, b]) ![] = ![a, b] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.append ![] ![] = z := by funext i; fin_cases i
  exact (congrArg₂ (LinearMap.toMatrix _ _ (cupAt F 0 0)) h1 h2).symm.trans
    ((toMatrix_cupAt_append F ![] ![] ![] ![] a b).trans (if_pos ⟨rfl, rfl⟩))

/-- The entries of `t_F ⊗ 1`. -/
theorem toMatrix_cupAt_zero_one (F : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n))
      (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)) (cupAt F 0 1) ![a, b, c] ![d] =
        if c = d then F b a else 0 := by
  have h1 : Fin.append (Fin.append ![] ![a, b]) ![c] = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.append ![] ![d] = ![d] := by funext i; fin_cases i; rfl
  exact (congrArg₂ (LinearMap.toMatrix _ _ (cupAt F 0 1)) h1 h2).symm.trans
    ((toMatrix_cupAt_append F ![] ![] ![d] ![c] a b).trans (by simp))

/-- The entries of `1 ⊗ t_F`. -/
theorem toMatrix_cupAt_one_zero (F : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n))
      (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)) (cupAt F 1 0) ![a, b, c] ![d] =
        if a = d then F c b else 0 := by
  have h1 : Fin.append (Fin.append ![a] ![b, c]) ![] = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.append ![d] ![] = ![d] := by funext i; fin_cases i; rfl
  exact (congrArg₂ (LinearMap.toMatrix _ _ (cupAt F 1 0)) h1 h2).symm.trans
    ((toMatrix_cupAt_append F ![d] ![a] ![] ![] b c).trans (by simp))

end Published.FreeOrthogonal
