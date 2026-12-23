/-
Uniqueness of the q-Shapovalov form on Lusztig's integral form of an integrable module.
-/
import Canon.Lemmas.QuantumGroup.ShapovalovIntegral

/-!
# Uniqueness of the q-Shapovalov form on the integral form

Let `V_A(λ) = U_A⁻ v_λ` be the integral form over `A = ℤ[q, q⁻¹]` of an integrable highest weight
module `V(λ)`.  A form `b` on `V_A(λ)` with values in `ℚ(q)` that is biadditive, antilinear in the
first variable and linear in the second over `A`, with `b (v_λ, v_λ) = 1`,
`b (F_i x, y) = b (x, q_i⁻¹ K_i E_i y)` and `b (E_i x, y) = b (x, q_i⁻¹ K_i⁻¹ F_i y)`, is the
restriction of the q-Shapovalov form of `V(λ)`.

## Main results

* `FurtherTheory.eq_shapovalov_of_mem_integralForm`: this uniqueness.
-/

namespace FurtherTheory

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The powers of `q_i⁻¹` are Laurent polynomials with integer coefficients. -/
private theorem inv_pow_mem (i : I) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ ∈ laurentSubalgebra ℤ ℚ := by
  have h := X_zpow_mem_laurentSubalgebra (-(C.d i : ℤ))
  rwa [zpow_neg, zpow_natCast] at h

/-- A scalar in `ℤ[q, q⁻¹]` maps the integral form to itself. -/
private theorem smul_mem {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) {x : RootForm C n}
    (hx : x ∈ integralForm C n) : a • x ∈ integralForm C n :=
  (integralForm C n).smul_mem (⟨a, ha⟩ : laurentSubalgebra ℤ ℚ) hx

/-- A vector `F_i z` of the integral form is `q_i⁻¹ K_i⁻¹ F_i y` for `y = q_i⁻¹ K_i z`. -/
private theorem opF_eq (i : I) (z : RootForm C n) :
    opF C n i z = ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C n i
      (opF C n i (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C n i z)) := by
  have hQ : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h := congrArg (fun f : Module.End (RatFunc ℚ) (RootForm C n) => f (opK C n i z))
    (opKInv_mul_opF C n i)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, opKInv_opK, Units.val_pow_eq_pow_val,
    Units.val_mk0] at h
  rw [map_smul, map_smul, h, smul_smul, smul_smul, ← mul_inv, ← pow_two,
    inv_mul_cancel₀ (pow_ne_zero _ hQ), one_smul]

/-- The quantum factorials `[m]_{q_i}!` are Laurent polynomials with integer coefficients. -/
private theorem qFactorial_mem (i : I) (m : ℕ) :
    qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) m ∈
      laurentSubalgebra ℤ ℚ :=
  prod_mem fun _ _ => qInt_X_pow_mem_laurentSubalgebra _ _

/-- `[m]_{q_i}! F_i^(m) z = F_i ^ m z`. -/
private theorem qFactorial_smul_dividedPower (i : I) (m : ℕ) (z : RootForm C n) :
    qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) m •
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • z = (opF C n i ^ m) z := by
  rw [dividedPower_eq_inv_smul, smul_assoc, smul_smul,
    mul_inv_cancel₀ (qFactorial_X_pow_ne_zero (C.d_pos i) m), one_smul, ← opF_pow_apply]

/-- The powers of `F_i` map the integral form to itself. -/
private theorem opF_pow_mem (i : I) (m : ℕ) {z : RootForm C n} (hz : z ∈ integralForm C n) :
    (opF C n i ^ m) z ∈ integralForm C n := by
  induction m with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact opF_mem_integralForm C n i ih

/-- A biadditive form on the integral form, sesquilinear over `ℤ[q, q⁻¹]`, that vanishes at
`(v_λ, v_λ)` and has the adjoints `F_i ↦ q_i⁻¹ K_i E_i`, `E_i ↦ q_i⁻¹ K_i⁻¹ F_i` vanishes. -/
private theorem eq_zero_of_contravariant {D : RootForm C n → RootForm C n → RatFunc ℚ}
    (hl : ∀ x ∈ integralForm C n, ∀ x' ∈ integralForm C n, ∀ y ∈ integralForm C n,
      D (x + x') y = D x y + D x' y)
    (hr : ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n, ∀ y' ∈ integralForm C n,
      D x (y + y') = D x y + D x y')
    (hsl : ∀ a ∈ laurentSubalgebra ℤ ℚ, ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n,
      D (a • x) y = ratFuncBar a * D x y)
    (hsr : ∀ a ∈ laurentSubalgebra ℤ ℚ, ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n,
      D x (a • y) = a * D x y)
    (hv : D (vector C n) (vector C n) = 0)
    (hF : ∀ i, ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n, D (opF C n i x) y =
      D x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C n i (opE C n i y)))
    (hE : ∀ i, ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n, D (opE C n i x) y =
      D x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C n i (opF C n i y)))
    {x y : RootForm C n} (hx : x ∈ integralForm C n) (hy : y ∈ integralForm C n) :
    D x y = 0 := by
  have hvec : vector C n ∈ integralForm C n := vector_mem_dividedPowerSpan C n _
  -- `D (v_λ, F_i z) = 0`, since `F_i z` is `q_i⁻¹ K_i⁻¹ F_i y` and `E_i v_λ = 0`
  have h1 : ∀ i, ∀ z ∈ integralForm C n, D (vector C n) (opF C n i z) = 0 := fun i z hz => by
    have hz' := smul_mem C n (inv_pow_mem C i) (opK_mem_integralForm C n i hz)
    have h0 := hl 0 (zero_mem _) 0 (zero_mem _) _ hz'
    rw [opF_eq, ← hE i _ hvec _ hz', opE_vector]
    rw [add_zero] at h0
    exact left_eq_add.mp h0
  -- hence `D (v_λ, y) = 0`
  have h2 : ∀ {P : LusztigAlgebraB C}, P ∈ LusztigAlgebraB.integralForm C →
      ∀ z ∈ integralForm C n, D (vector C n) z = 0 → D (vector C n) (P • z) = 0 := by
    intro P hP
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      obtain ⟨i, m, rfl⟩ := hP
      intro z hz h
      refine (mul_eq_zero.mp ?_).resolve_left (qFactorial_X_pow_ne_zero (C.d_pos i) m)
      rw [← hsr _ (qFactorial_mem C i m) _ hvec _ (smul_mem_dividedPowerSpan C n _
        (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i m) hz),
        qFactorial_smul_dividedPower]
      cases m with
      | zero => rwa [pow_zero, Module.End.one_apply]
      | succ m =>
        rw [pow_succ', Module.End.mul_apply]
        exact h1 i _ (opF_pow_mem C n i m hz)
    | algebraMap r =>
      intro z hz h
      rw [algebraMap_smul]
      exact (hsr _ r.2 _ hvec _ hz).trans (by rw [h, mul_zero])
    | add P Q hP' hQ' hP hQ =>
      intro z hz h
      rw [add_smul, hr _ hvec _ (smul_mem_dividedPowerSpan C n _ hP' hz) _
        (smul_mem_dividedPowerSpan C n _ hQ' hz), hP z hz h, hQ z hz h, add_zero]
    | mul P Q hP' hQ' hP hQ =>
      intro z hz h
      rw [mul_smul]
      exact hP _ (smul_mem_dividedPowerSpan C n _ hQ' hz) (hQ z hz h)
  -- `D (P • z, y) = 0` for all `y` when `D (z, y) = 0` for all `y`
  have h3 : ∀ {P : LusztigAlgebraB C}, P ∈ LusztigAlgebraB.integralForm C →
      ∀ z ∈ integralForm C n, (∀ y ∈ integralForm C n, D z y = 0) →
        ∀ y ∈ integralForm C n, D (P • z) y = 0 := by
    intro P hP
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      obtain ⟨i, m, rfl⟩ := hP
      intro z hz h
      have hpow : ∀ y ∈ integralForm C n, D ((opF C n i ^ m) z) y = 0 := by
        induction m with
        | zero => rwa [pow_zero, Module.End.one_apply]
        | succ m ih =>
          intro y hy
          rw [pow_succ', Module.End.mul_apply, hF i _ (opF_pow_mem C n i m hz) _ hy]
          exact ih _ (smul_mem C n (inv_pow_mem C i)
            (opK_mem_integralForm C n i (opE_mem_integralForm C n i hy)))
      intro y hy
      refine (mul_eq_zero.mp ?_).resolve_left (qFactorial_X_pow_ne_zero (C.d_pos i) m)
      rw [← LusztigAlgebraB.ratFuncBar_qFactorial, ← hsl _ (qFactorial_mem C i m) _
        (smul_mem_dividedPowerSpan C n _
          (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i m) hz) _ hy,
        qFactorial_smul_dividedPower]
      exact hpow y hy
    | algebraMap r =>
      intro z hz h y hy
      rw [algebraMap_smul]
      exact (hsl _ r.2 _ hz _ hy).trans (by rw [h y hy, mul_zero])
    | add P Q hP' hQ' hP hQ =>
      intro z hz h y hy
      rw [add_smul, hl _ (smul_mem_dividedPowerSpan C n _ hP' hz) _
        (smul_mem_dividedPowerSpan C n _ hQ' hz) _ hy, hP z hz h y hy, hQ z hz h y hy, add_zero]
    | mul P Q hP' hQ' hP hQ =>
      intro z hz h
      rw [mul_smul]
      exact hP _ (smul_mem_dividedPowerSpan C n _ hQ' hz) (hQ z hz h)
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n _ hx
  refine h3 hP _ hvec (fun z hz => ?_) y hy
  obtain ⟨Q, hQ, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n _ hz
  exact h2 hQ _ hvec hv

/-- **Uniqueness of the q-Shapovalov form on the integral form:** a form on `V_A(λ)`, antilinear in
the first variable and linear in the second over `A = ℤ[q, q⁻¹]`, normalised at the highest weight
vector and with the adjoints `F_i ↦ q_i⁻¹ K_i E_i`, `E_i ↦ q_i⁻¹ K_i⁻¹ F_i`, is the restriction of
the q-Shapovalov form of `V(λ)`. -/
theorem eq_shapovalov_of_mem_integralForm {b : RootForm C n → RootForm C n → RatFunc ℚ}
    (hl : ∀ x ∈ integralForm C n, ∀ x' ∈ integralForm C n, ∀ y ∈ integralForm C n,
      b (x + x') y = b x y + b x' y)
    (hr : ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n, ∀ y' ∈ integralForm C n,
      b x (y + y') = b x y + b x y')
    (hsl : ∀ a ∈ laurentSubalgebra ℤ ℚ, ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n,
      b (a • x) y = ratFuncBar a * b x y)
    (hsr : ∀ a ∈ laurentSubalgebra ℤ ℚ, ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n,
      b x (a • y) = a * b x y)
    (hv : b (vector C n) (vector C n) = 1)
    (hF : ∀ i, ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n, b (opF C n i x) y =
      b x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C n i (opE C n i y)))
    (hE : ∀ i, ∀ x ∈ integralForm C n, ∀ y ∈ integralForm C n, b (opE C n i x) y =
      b x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C n i (opF C n i y)))
    {x y : RootForm C n} (hx : x ∈ integralForm C n) (hy : y ∈ integralForm C n) :
    b x y = Carrier.shapovalov C n x y := by
  refine sub_eq_zero.mp (eq_zero_of_contravariant C n
    (D := fun x y => b x y - Carrier.shapovalov C n x y)
    (fun x hx x' hx' y hy => ?_) (fun x hx y hy y' hy' => ?_) (fun a ha x hx y hy => ?_)
    (fun a ha x hx y hy => ?_) ?_ (fun i x hx y hy => ?_) (fun i x hx y hy => ?_) hx hy)
  · simp only [hl x hx x' hx' y hy, map_add, LinearMap.add_apply]
    ring
  · simp only [hr x hx y hy y' hy', map_add]
    ring
  · simp only [hsl a ha x hx y hy, shapovalov_smul_left]
    ring
  · simp only [hsr a ha x hx y hy, shapovalov_smul_right]
    ring
  · simp only [hv, shapovalov_vector_left, counit_vector, sub_self]
  · simp only [hF i x hx y hy, shapovalov_opF]
  · simp only [hE i x hx y hy, shapovalov_opE]

end FurtherTheory
