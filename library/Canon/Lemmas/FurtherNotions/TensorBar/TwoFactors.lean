/-
The factor-wise q-Shapovalov form and the quasi-R-matrix on two factors.
-/
import Canon.Lemmas.Crystal.WeightLatticeSl2
import Canon.Lemmas.FurtherNotions.TensorBar.QuasiR
import Canon.Lemmas.QuantumGroup.TorusRep
import Canon.QuantumGroup.TensorShapovalov

/-!
# The vectors `F_i v ⊗ v` and `v ⊗ F_i v` of `V(λ₁) ⊗ V(λ₂)`

Let `v` stand for the highest weight vectors of `V(λ₁)` and `V(λ₂)`, and let `a = F_i v ⊗ v` and
`b = v ⊗ F_i v`.  The factor-wise q-Shapovalov form has the Gram matrix with the entries
`⟨a, a⟩ = 1 + q_i² + ⋯`, `⟨a, b⟩ = ⟨b, a⟩ = 0` and `⟨b, b⟩ = 1 + q_i² + ⋯`, and the quasi-R-matrix
has the values `Θ a = a` and `Θ b = b - (q_i - q_i⁻¹) [⟨h_i, λ₂⟩]_i a`.  The vector `F_i (v ⊗ v)` is
`q_i^⟨h_i, λ₂⟩ a + b` or `q_i^(-⟨h_i, λ₂⟩) a + b`, for the two coproducts.
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
  {a b : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
  (ha : a = ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 0
    (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
      vector W (lam 0) (hlam 0)) m)
  (hb : b = ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 1
    (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
      vector W (lam 1) (hlam 1)) m)

section

include ha

/-- The quasi-R-matrix fixes `F_i v ⊗ v`. -/
theorem quasiR_two_left : quasiR W lam hlam a = a := by
  subst ha
  exact quasiR_tprod_of_vector C (fun m => labels W (lam m)) _ fun m hm =>
    Function.update_of_ne (fun h => hm (by rw [h]; rfl)) _ _

/-- The norm of `F_i v ⊗ v` for the factor-wise form is that of `F_i v`. -/
theorem piTensorShapovalov_two_left_left : piTensorShapovalov W lam hlam a a =
    ∑ j ∈ Finset.range (W.coroot i (lam 0)).toNat,
      ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) := by
  rw [ha, uq_F_smul_eq_opF]
  exact RootForm.piTensorShapovalovFlip_update_opF_vector C (fun m => labels W (lam m)) 0 i

end

section

include hb

/-- The norm of `v ⊗ F_i v` for the factor-wise form is that of `F_i v`. -/
theorem piTensorShapovalov_two_right_right : piTensorShapovalov W lam hlam b b =
    ∑ j ∈ Finset.range (W.coroot i (lam 1)).toNat,
      ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) := by
  rw [hb, uq_F_smul_eq_opF]
  exact RootForm.piTensorShapovalovFlip_update_opF_vector C (fun m => labels W (lam m)) 1 i

end

include ha hb

/-- The value of the quasi-R-matrix at `v ⊗ F_i v`. -/
theorem quasiR_two_right : quasiR W lam hlam b =
    b - (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) *
      qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (W.coroot i (lam 1)).toNat) • a := by
  rw [ha, hb, uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact quasiR_two_tprod_update_opF C (fun m => labels W (lam m)) i _ rfl

/-- The vectors `F_i v ⊗ v` and `v ⊗ F_i v` are orthogonal for the factor-wise form. -/
theorem piTensorShapovalov_two_left_right : piTensorShapovalov W lam hlam a b = 0 := by
  rw [ha, hb, uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact RootForm.piTensorShapovalovFlip_update_opF_vector_of_ne C (fun m => labels W (lam m))
    (by decide : (1 : Fin 2) ≠ 0) i i

/-- The vectors `v ⊗ F_i v` and `F_i v ⊗ v` are orthogonal for the factor-wise form. -/
theorem piTensorShapovalov_two_right_left : piTensorShapovalov W lam hlam b a = 0 := by
  rw [ha, hb, uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact RootForm.piTensorShapovalovFlip_update_opF_vector_of_ne C (fun m => labels W (lam m))
    (by decide : (0 : Fin 2) ≠ 1) i i

/-- `F_i (v ⊗ v) = q_i^⟨h_i, λ₂⟩ F_i v ⊗ v + v ⊗ F_i v`, through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`. -/
theorem actF_two : actF W lam hlam i (⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)) =
    (RatFunc.X : RatFunc ℚ) ^ (C.d i * (W.coroot i (lam 1)).toNat) • a + b := by
  rw [actF_eq, ha, hb, uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact piTensorFBar_tprod_vector_two C (fun m => labels W (lam m)) i

/-- `F_i (v ⊗ v) = q_i^(-⟨h_i, λ₂⟩) F_i v ⊗ v + v ⊗ F_i v`, through the coproduct
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem piTensorF_two : piTensorF W lam hlam i (⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m)) =
    ((RatFunc.X : RatFunc ℚ) ^ (C.d i * (W.coroot i (lam 1)).toNat))⁻¹ • a + b := by
  rw [piTensorF_eq, ha, hb, uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact RootForm.piTensorF_tprod_vector_two C (fun m => labels W (lam m)) i

omit ha hb in
/-- The values of the factor-wise form and of the quasi-R-matrix at `a = F v ⊗ v` and `b = v ⊗ F v`
for `𝔰𝔩₂` with its weight lattice `ℤ` and `V(1) ⊗ V(1)`. -/
theorem two_sl2 (h1 : WeightLattice.sl2.IsDominant (1 : ℤ))
    {a b : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 h1}
    (ha : a = ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1 h1) 0
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 h1) m)
    (hb : b = ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1 h1) 1
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 h1) m) :
    (piTensorShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => h1) a a = 1 ∧
      piTensorShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => h1) a b = 0 ∧
      piTensorShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => h1) b a = 0 ∧
      piTensorShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => h1) b b = 1) ∧
    quasiR WeightLattice.sl2 (fun _ => 1) (fun _ => h1) a = a ∧
      quasiR WeightLattice.sl2 (fun _ => 1) (fun _ => h1) b =
        b - ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) • a := by
  have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have haa := piTensorShapovalov_two_left_left WeightLattice.sl2 (fun _ => 1) (fun _ => h1) 0 ha
  have hbb := piTensorShapovalov_two_right_right WeightLattice.sl2 (fun _ => 1) (fun _ => h1) 0 hb
  have hR := quasiR_two_right WeightLattice.sl2 (fun _ => 1) (fun _ => h1) 0 ha hb
  rw [hc, Finset.sum_range_one, mul_zero, pow_zero] at haa hbb
  rw [hc, hd, pow_one, pow_one, Nat.cast_one, qInt_one, mul_one] at hR
  exact ⟨⟨haa, piTensorShapovalov_two_left_right WeightLattice.sl2 _ _ 0 ha hb,
    piTensorShapovalov_two_right_left WeightLattice.sl2 _ _ 0 ha hb, hbb⟩,
    quasiR_two_left WeightLattice.sl2 _ _ 0 ha, hR⟩

omit ha hb in
/-- The values of the form twisted by the quasi-R-matrix at `a = F v ⊗ v` and `b = v ⊗ F v` for
`𝔰𝔩₂` and `V(1) ⊗ V(1)`: with the twist in the first variable, `⟨Θ b, a⟩ = q - q⁻¹` is the entry of
the Gram matrix off the diagonal that is not zero; with the twist in the second variable or in both
it is `⟨a, Θ b⟩ = ⟨Θ a, Θ b⟩ = -(q - q⁻¹)`. -/
theorem two_sl2_twist (h1 : WeightLattice.sl2.IsDominant (1 : ℤ))
    {a b : ⨂[RatFunc ℚ] _ : Fin 2, IntegrableModule WeightLattice.sl2 1 h1}
    (ha : a = ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1 h1) 0
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 h1) m)
    (hb : b = ⨂ₜ[RatFunc ℚ] m, Function.update (fun _ => vector WeightLattice.sl2 1 h1) 1
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 1 h1) m) :
    let B := piTensorShapovalov WeightLattice.sl2 (fun _ => 1) fun _ => h1
    let R := quasiR WeightLattice.sl2 (fun _ => 1) fun _ => h1
    (B (R a) a = 1 ∧ B (R a) b = 0 ∧ B (R b) a = RatFunc.X - RatFunc.X⁻¹ ∧ B (R b) b = 1) ∧
      B a (R b) = -(RatFunc.X - RatFunc.X⁻¹) ∧ B (R a) (R b) = -(RatFunc.X - RatFunc.X⁻¹) := by
  obtain ⟨⟨haa, hab, hba, hbb⟩, hRa, hRb⟩ := two_sl2 h1 ha hb
  dsimp only
  have h : piTensorShapovalov WeightLattice.sl2 (fun _ => 1) (fun _ => h1) a
      (quasiR WeightLattice.sl2 (fun _ => 1) (fun _ => h1) b) = -(RatFunc.X - RatFunc.X⁻¹) := by
    rw [hRb, map_sub, map_smul, hab, haa, smul_eq_mul, mul_one, zero_sub]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h, ?_⟩
  · rw [hRa, haa]
  · rw [hRa, hab]
  · rw [hRb, map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, haa, hba,
      map_sub, map_inv₀, ratFuncBar_X, inv_inv, smul_eq_mul, mul_one, zero_sub, neg_sub]
  · rw [hRb, map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, hab, hbb,
      smul_zero, sub_zero]
  · rw [hRa, h]

end FurtherNotions.TensorBar
