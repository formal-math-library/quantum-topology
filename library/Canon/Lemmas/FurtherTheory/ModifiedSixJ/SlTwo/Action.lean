/-
The weight modules of the quantum group of `sl(2)` at the sixth root of unity on their bases.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepModules

/-!
# The modules `V_α` at `r = 3`

For `q = exp (π i / 3)` the module `V_α` of the semi-restricted quantum group of `sl(2)` has the
basis `v₀, v₁, v₂` (`QuantumGroup.SemiRestricted.WeightRep.vec`) with `F v_j = v_(j+1)`. This file
has the operators `E`, `F`, `K` on this basis and on products of vectors, and the relation
`q² = q - 1` between the scalars.
-/

open CategoryTheory MonoidalCategory TensorProduct CGP

namespace QuantumGroup.SemiRestricted.WeightRep

open UnrolledSl2 (rootQ hwCoeff hwCoeff_cast_self)

section Scalars

/-- `q² = q - 1` for `q = exp (π i / 3)`. -/
theorem qPow_three_one_sq : qPow 3 1 ^ 2 = qPow 3 1 - 1 := by
  have h3 : qPow 3 1 ^ 3 = -1 := by
    rw [← qPow_natCast_eq_pow]
    exact_mod_cast qPow_cast_self (r := 3) three_ne_zero
  have h1 : qPow 3 1 ≠ -1 := fun h => QBrace.one_ne_zero (r := 3) (by norm_num) (by
    rw [qBrace, qPow_neg_eq_inv, h, inv_neg, inv_one, sub_self])
  have h : (qPow 3 1 + 1) * (qPow 3 1 ^ 2 - (qPow 3 1 - 1)) = 0 := by linear_combination h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left fun h0 => h1 (eq_neg_of_add_eq_zero_left h0))

/-- `q⁻¹ = 1 - q`. -/
theorem qPow_three_neg_one : qPow 3 (-1) = 1 - qPow 3 1 := by
  have h := qPow_mul_qPow_neg 3 1
  linear_combination (1 - qPow 3 1) * h + qPow 3 (-1) * qPow_three_one_sq

/-- `q² = q - 1` for the power with the exponent `2`. -/
theorem qPow_three_two : qPow 3 2 = qPow 3 1 - 1 := by
  rw [← qPow_three_one_sq, ← qPow_natCast_eq_pow]
  norm_num

/-- `q⁻² = -q`. -/
theorem qPow_three_neg_two : qPow 3 (-2) = -qPow 3 1 := by
  have h := qPow_mul_qPow_neg 3 2
  rw [qPow_three_two] at h
  linear_combination (-qPow 3 1) * h + qPow 3 (-2) * qPow_three_one_sq

/-- `{1} ≠ 0`. -/
theorem qBrace_three_one_ne_zero : qBrace 3 1 ≠ 0 :=
  QBrace.one_ne_zero (by norm_num)

/-- `{2} = {1}`. -/
theorem qBrace_three_two : qBrace 3 2 = qBrace 3 1 := by
  rw [qBrace, qBrace, qPow_three_neg_one, qPow_three_neg_two, qPow_three_two]
  ring

/-- `{a + 1}` in terms of `q ^ a`. -/
theorem qBrace_add_one (a : ℂ) :
    qBrace 3 (a + 1) = qPow 3 a * qPow 3 1 - (qPow 3 a)⁻¹ * (1 - qPow 3 1) := by
  rw [qBrace, ← qPow_mul_qPow, neg_add, ← qPow_mul_qPow, qPow_three_neg_one, qPow_neg_eq_inv]

/-- `{a + 2}` in terms of `q ^ a`. -/
theorem qBrace_add_two (a : ℂ) :
    qBrace 3 (a + 2) = qPow 3 a * (qPow 3 1 - 1) + (qPow 3 a)⁻¹ * qPow 3 1 := by
  rw [qBrace, ← qPow_mul_qPow, qPow_three_two, neg_add, ← qPow_mul_qPow, qPow_three_neg_two,
    qPow_neg_eq_inv]
  ring

/-- The eigenvalue of `K` at `v₀`. -/
theorem qPow_weight_zero (a : ℂ) :
    qPow 3 (a + 2 - 2 * ((0 : Fin 3) : ℕ)) = qPow 3 a * (qPow 3 1 - 1) := by
  rw [← qPow_three_two, qPow_mul_qPow]
  simp

/-- The eigenvalue of `K` at `v₁`. -/
theorem qPow_weight_one (a : ℂ) : qPow 3 (a + 2 - 2 * ((1 : Fin 3) : ℕ)) = qPow 3 a := by
  simp

/-- The eigenvalue of `K` at `v₂`. -/
theorem qPow_weight_two (a : ℂ) :
    qPow 3 (a + 2 - 2 * ((2 : Fin 3) : ℕ)) = qPow 3 a * -qPow 3 1 := by
  rw [← qPow_three_neg_two, qPow_mul_qPow]
  congr 1
  simp
  ring

/-- The eigenvalue of `K⁻¹` at `v₀`. -/
theorem qPow_neg_weight_zero (a : ℂ) :
    qPow 3 (-(a + 2 - 2 * ((0 : Fin 3) : ℕ))) = (qPow 3 a)⁻¹ * -qPow 3 1 := by
  rw [← qPow_three_neg_two, ← qPow_neg_eq_inv, qPow_mul_qPow]
  congr 1
  simp
  ring

/-- The eigenvalue of `K⁻¹` at `v₁`. -/
theorem qPow_neg_weight_one (a : ℂ) :
    qPow 3 (-(a + 2 - 2 * ((1 : Fin 3) : ℕ))) = (qPow 3 a)⁻¹ := by
  rw [← qPow_neg_eq_inv]
  simp

end Scalars

/-- The basis vector `v_j` of `V_α` at `r = 3`. -/
noncomputable def vec (α : ℂ) (j : Fin 3) : (typical 3 α).obj.V :=
  (Pi.single j 1 : Fin 3 → ℂ)

/-- `F v₀ = v₁`. -/
theorem F_vec_zero (α : ℂ) : (typical 3 α).obj.ρ (QuantumSlTwo.F _) (vec α 0) = vec α 1 :=
  (intertwines_typical 3 α (vec α 0)).2.1.trans
    (UnrolledSl2.highestWeightRep_F_single (n := 3) (i := 0) (hwCoeff_cast_self 3 _) (by norm_num))

/-- `F v₁ = v₂`. -/
theorem F_vec_one (α : ℂ) : (typical 3 α).obj.ρ (QuantumSlTwo.F _) (vec α 1) = vec α 2 :=
  (intertwines_typical 3 α (vec α 1)).2.1.trans
    (UnrolledSl2.highestWeightRep_F_single (n := 3) (i := 1) (hwCoeff_cast_self 3 _) (by norm_num))

/-- `F v₂ = 0`. -/
theorem F_vec_two (α : ℂ) : (typical 3 α).obj.ρ (QuantumSlTwo.F _) (vec α 2) = 0 :=
  (intertwines_typical 3 α (vec α 2)).2.1.trans
    (UnrolledSl2.highestWeightRep_F_single_last (n := 3) (i := 2) (hwCoeff_cast_self 3 _) rfl)

/-- `E v₀ = 0`. -/
theorem E_vec_zero (α : ℂ) : (typical 3 α).obj.ρ (QuantumSlTwo.E _) (vec α 0) = 0 :=
  (intertwines_typical 3 α (vec α 0)).1.trans
    (UnrolledSl2.highestWeightRep_E_single_zero (n := 3) (hwCoeff_cast_self 3 _) (by norm_num))

/-- `E v₁` is a multiple of `v₀`. -/
theorem E_vec_one (α : ℂ) : (typical 3 α).obj.ρ (QuantumSlTwo.E _) (vec α 1) =
    (qBrace 3 (α + 2) / qBrace 3 1) • vec α 0 := by
  have h : hwCoeff 3 (α + (3 : ℕ) - 1) 1 = qBrace 3 (α + 2) / qBrace 3 1 := by
    have := qBrace_three_one_ne_zero
    rw [hwCoeff, show α + ((3 : ℕ) : ℂ) - 1 + 1 - (1 : ℕ) = α + 2 by push_cast; ring]
    push_cast
    field_simp
  rw [← h]
  exact (intertwines_typical 3 α (vec α 1)).1.trans
    (UnrolledSl2.highestWeightRep_E_single_succ (n := 3) (i := 0) (hwCoeff_cast_self 3 _)
      (by norm_num))

/-- `E v₂` is a multiple of `v₁`. -/
theorem E_vec_two (α : ℂ) : (typical 3 α).obj.ρ (QuantumSlTwo.E _) (vec α 2) =
    (qBrace 3 (α + 1) / qBrace 3 1) • vec α 1 := by
  have h : hwCoeff 3 (α + (3 : ℕ) - 1) 2 = qBrace 3 (α + 1) / qBrace 3 1 := by
    have := qBrace_three_one_ne_zero
    rw [hwCoeff, show α + ((3 : ℕ) : ℂ) - 1 + 1 - (2 : ℕ) = α + 1 by push_cast; ring]
    push_cast
    rw [qBrace_three_two]
    field_simp
  rw [← h]
  exact (intertwines_typical 3 α (vec α 2)).1.trans
    (UnrolledSl2.highestWeightRep_E_single_succ (n := 3) (i := 1) (hwCoeff_cast_self 3 _)
      (by norm_num))

/-- The vectors `v_j` are eigenvectors of `K`. -/
theorem K_vec (α : ℂ) (j : Fin 3) : (typical 3 α).obj.ρ (QuantumSlTwo.K _) (vec α j) =
    qPow 3 (α + 2 - 2 * (j : ℕ)) • vec α j := by
  rw [show α + 2 - 2 * ((j : ℕ) : ℂ) = α + (3 : ℕ) - 1 - 2 * (j : ℕ) by push_cast; ring]
  exact (intertwines_typical 3 α (vec α j)).2.2.1.trans
    (UnrolledSl2.highestWeightRep_K_single (n := 3) (hwCoeff_cast_self 3 _) j)

/-- An eigenvector of `K` is one of `K⁻¹`. -/
theorem Kinv_apply {W : WeightRep 3} {μ : ℂ} {u : W.obj.V}
    (hK : W.obj.ρ (QuantumSlTwo.K _) u = qPow 3 μ • u) :
    W.obj.ρ (QuantumSlTwo.Kinv _) u = qPow 3 (-μ) • u := by
  have h := congrArg (W.obj.ρ (QuantumSlTwo.Kinv _)) hK
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, QuantumSlTwo.Kinv_mul_K, map_one,
    Module.End.one_apply] at h
  conv_rhs => rw [h, smul_smul, qPow_neg_mul_qPow, one_smul]

/-- A morphism commutes with the action. -/
theorem map_rho {V W : WeightRep 3} (f : V ⟶ W) (a : QuantumSlTwo (rootQ 3)) (x : V.obj.V) :
    f.hom.1 (V.obj.ρ a x) = W.obj.ρ a (f.hom.1 x) :=
  LinearMap.congr_fun (f.hom.2 a) x

/-- The action of `E` on a product. -/
theorem E_tmul {V W : WeightRep 3} (x : V.obj.V) (y : W.obj.V) :
    (V ⊗ W).obj.ρ (QuantumSlTwo.E _) (x ⊗ₜ[ℂ] y) =
      x ⊗ₜ[ℂ] W.obj.ρ (QuantumSlTwo.E _) y +
        V.obj.ρ (QuantumSlTwo.E _) x ⊗ₜ[ℂ] W.obj.ρ (QuantumSlTwo.K _) y :=
  LinearMap.congr_fun ((hopfGenerators 3).tensorRep_E V.obj.ρ W.obj.ρ) (x ⊗ₜ[ℂ] y)

/-- The action of `F` on a product. -/
theorem F_tmul {V W : WeightRep 3} (x : V.obj.V) (y : W.obj.V) :
    (V ⊗ W).obj.ρ (QuantumSlTwo.F _) (x ⊗ₜ[ℂ] y) =
      V.obj.ρ (QuantumSlTwo.Kinv _) x ⊗ₜ[ℂ] W.obj.ρ (QuantumSlTwo.F _) y +
        V.obj.ρ (QuantumSlTwo.F _) x ⊗ₜ[ℂ] y :=
  LinearMap.congr_fun ((hopfGenerators 3).tensorRep_F V.obj.ρ W.obj.ρ) (x ⊗ₜ[ℂ] y)

/-- The action of `K` on a product. -/
theorem K_tmul {V W : WeightRep 3} (x : V.obj.V) (y : W.obj.V) :
    (V ⊗ W).obj.ρ (QuantumSlTwo.K _) (x ⊗ₜ[ℂ] y) =
      V.obj.ρ (QuantumSlTwo.K _) x ⊗ₜ[ℂ] W.obj.ρ (QuantumSlTwo.K _) y :=
  LinearMap.congr_fun ((hopfGenerators 3).tensorRep_K V.obj.ρ W.obj.ρ) (x ⊗ₜ[ℂ] y)

end QuantumGroup.SemiRestricted.WeightRep
