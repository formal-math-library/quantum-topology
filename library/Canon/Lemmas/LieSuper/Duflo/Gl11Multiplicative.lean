/-
The even coefficients of a series whose Duflo-type map is multiplicative on `gl(1|1)`.
-/
import Canon.Lemmas.LieSuper.Duflo.Gl11DiffOp
import Canon.Lemmas.LieSuper.Duflo.Gl11Functional
import Canon.Lemmas.LieSuper.Duflo.Gl11Rep

/-!
# Multiplicativity on `gl(1|1)` fixes the Duflo function

Let `a` be a power series over a field `k` of characteristic zero and let `J` be the exponential
of the power series `x ↦ ∑ₗ aₗ str ((ad x)ˡ)` on `gl(1|1)`.  If the map `χ ∘ ∂_J` is
multiplicative on the invariants of the symmetric algebra of `gl(1|1)`, then the coefficients of
`a` of even positive index are the modified Bernoulli numbers.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping SuperSymmetricAlgebra PowerSeries

variable {k : Type*} [Field k] [CharZero k]

/-- The vector `ρ (χ u) v` for the highest weight vector `v` of the two-dimensional
representation of `gl(1|1)` with highest weight `n`, as a linear function of `u`. -/
noncomputable def gl11Vec (n : k) : SuperSymmetricAlgebra (gl11 k) →ₗ[k] (Fin 2 → k) :=
  LinearMap.applyₗ ![1, 0] ∘ₗ (Matrix.toLin' : Matrix (Fin 2) (Fin 2) k ≃ₗ[k] _).toLinearMap ∘ₗ
    (gl11Rep n).toLinearMap ∘ₗ symmetrization (gl11 k)

/-- The value of `gl11Vec n`. -/
theorem gl11Vec_apply (n : k) (u : SuperSymmetricAlgebra (gl11 k)) :
    gl11Vec n u = (gl11Rep n (symmetrization (gl11 k) u)).mulVec ![1, 0] := by
  simp [gl11Vec]

/-- The weight `(nⁱ⁺¹ - (n - 1)ⁱ⁺¹) / (i + 1)` at `n = 1 / 2` and `i = 1` vanishes. -/
theorem gl11Weight_half_one : gl11Weight (1 / 2 : k) 1 = 0 := by
  rw [gl11Weight]
  norm_num

/-- The weight at `i = 0` is one. -/
theorem gl11Weight_zero (n : k) : gl11Weight n 0 = 1 := by
  rw [gl11Weight]
  simp

/-- Let `a` be a power series over a field of characteristic zero, and let `J` be the exponential
of the power series `x ↦ ∑ₗ aₗ str ((ad x)ˡ)` on `gl(1|1)`, given by a family `f` of functionals
with `f (l + 1) = aₗ₊₁ str ∘ adPow (l + 1)`.  If `χ ∘ ∂_J` is multiplicative on the invariants
of the symmetric algebra of `gl(1|1)`, then `aₙ` is the modified Bernoulli number `bₙ` for every
even `n ≥ 2`. -/
theorem coeff_eq_modifiedBernoulli_of_family (a : k⟦X⟧)
    (f : ℕ → SuperSymmetricAlgebra (gl11 k) →ₗ[k] k)
    (hf : ∀ l : ℕ, f (l + 1) =
      coeff (l + 1) a • ((gl11 k).supertrace ∘ₗ adPow (gl11 k) (l + 1)))
    (hf0 : f 0 1 = 0)
    (h : ∀ x ∈ symmetricInvariants (gl11 k), ∀ y ∈ symmetricInvariants (gl11 k),
      symmetrization (gl11 k) (diffOp (gl11 k)
          (SuperSymmetricAlgebra.byDegree (gl11 k) (fun n : ℕ => ∑ m ∈ Finset.Iic n,
            ((m.factorial : k))⁻¹ •
              convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
                (SuperSymmetricAlgebra.byDegree (gl11 k) f) m)) (x * y)) =
        symmetrization (gl11 k) (diffOp (gl11 k)
          (SuperSymmetricAlgebra.byDegree (gl11 k) (fun n : ℕ => ∑ m ∈ Finset.Iic n,
            ((m.factorial : k))⁻¹ •
              convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
                (SuperSymmetricAlgebra.byDegree (gl11 k) f) m)) x) *
          symmetrization (gl11 k) (diffOp (gl11 k)
            (SuperSymmetricAlgebra.byDegree (gl11 k) (fun n : ℕ => ∑ m ∈ Finset.Iic n,
              ((m.factorial : k))⁻¹ •
                convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
                  (SuperSymmetricAlgebra.byDegree (gl11 k) f) m)) y))
    {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) : coeff n a = (modifiedBernoulli n : k) := by
  set J : SuperSymmetricAlgebra (gl11 k) →ₗ[k] k :=
    SuperSymmetricAlgebra.byDegree (gl11 k) (fun n : ℕ => ∑ m ∈ Finset.Iic n,
      ((m.factorial : k))⁻¹ •
        convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
          (SuperSymmetricAlgebra.byDegree (gl11 k) f) m) with hJ
  have hJE : J ∘ₗ LinearMap.mulLeft k (symE k) = 0 :=
    expStar_family_comp_mulLeft a f hf (gl11E_mem k) rfl
  have hJP : J ∘ₗ LinearMap.mulLeft k (symP k) = 0 :=
    expStar_family_comp_mulLeft a f hf (gl11P_mem k) rfl
  have hJQ : J ∘ₗ LinearMap.mulLeft k (symQ k) = 0 :=
    expStar_family_comp_mulLeft a f hf (gl11Q_mem k) rfl
  have hser : gl11Series J = (exp k).subst (gl11Lambda a) :=
    gl11Series_expStar_family a f hf hf0
  have hΛ := constantCoeff_gl11Lambda a
  -- the values of `J` on the powers of `n`
  have hval : ∀ r : ℕ, J (symN k ^ r) =
      (r.factorial : k) * coeff r ((exp k).subst (gl11Lambda a)) := by
    intro r
    rw [← hser, gl11Series, coeff_mk, mul_div_cancel₀]
    exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  -- the scalar by which `χ (∂_J Pⱼ)` acts on the highest weight vector
  set T : ℕ → k := fun j => ∑ m ∈ Finset.range (j + 1),
    ((j.choose m : k) * J (symN k ^ m)) * gl11Weight (1 / 2 : k) (j - m) with hT
  have hA : ∀ j : ℕ, gl11Vec (1 / 2 : k) (diffOp (gl11 k) J (gl11Inv k j)) =
      T j • ![1, 0] := by
    intro j
    rw [diffOp_gl11Inv J hJE hJP hJQ, map_sum, hT, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, gl11Vec_apply, gl11Rep_symmetrization_gl11Inv, smul_smul]
  have hB : ∀ j : ℕ, gl11Vec (1 / 2 : k) (diffOp (gl11 k) J (gl11Inv k j * gl11Inv k 1)) =
      T (j + 1) • ![1, 0] := by
    intro j
    rw [gl11Inv_mul_gl11Inv_one, diffOp_symE_mul J hJE, gl11Vec_apply,
      gl11Rep_symmetrization_symE_mul, ← gl11Vec_apply, hA]
  have hJ1 : J (symN k ^ 1) = 0 := by
    rw [hval, coeff_exp_subst hΛ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, coeff_one, if_neg one_ne_zero, gl11Lambda,
      coeff_mk, if_neg one_ne_zero]
    simp
  have hT1 : T 1 = 0 := by
    rw [hT]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hJ1, gl11Weight_half_one]
    simp
  have hT0 : T 0 = 1 := by
    have h0 := hval 0
    rw [pow_zero, coeff_exp_subst hΛ, ← Nat.range_succ_eq_Iic, Finset.sum_range_one, pow_zero,
      coeff_one, if_pos rfl] at h0
    rw [hT]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [pow_zero, h0]
    simp [gl11Weight_zero]
  have hTs : ∀ j : ℕ, T (j + 1) = 0 := by
    intro j
    have h1 := h _ (gl11Inv_mem j) _ (gl11Inv_mem 1)
    have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M.mulVec ![1, 0])
      (congrArg (gl11Rep (1 / 2 : k)) h1)
    simp only [map_mul] at h2
    rw [← gl11Vec_apply, hB, ← Matrix.mulVec_mulVec, ← gl11Vec_apply (1 / 2 : k)
      (diffOp (gl11 k) J (gl11Inv k 1)), hA 1, hT1, zero_smul, Matrix.mulVec_zero] at h2
    have h3 := congrFun h2 0
    simpa using h3
  -- the series identity
  have hprod : (exp k).subst (gl11Lambda a) * map (algebraMap ℚ k) sinhHalfDivHalf = 1 := by
    ext j
    have hj : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have key : (j.factorial : k) * coeff j ((exp k).subst (gl11Lambda a) *
        map (algebraMap ℚ k) sinhHalfDivHalf) = T j := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun m i => coeff m ((exp k).subst (gl11Lambda a)) *
          coeff i (map (algebraMap ℚ k) sinhHalfDivHalf)) j, hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmj : m ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hc := Nat.choose_mul_factorial_mul_factorial hmj
      have hc' : (j.choose m : k) * (m.factorial : k) * ((j - m).factorial : k) =
          (j.factorial : k) := by exact_mod_cast hc
      have hm0 : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hjm0 : ((j - m).factorial : k) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (j - m))
      have hjm1 : ((j - m : ℕ) : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero (j - m)
      rw [hval, coeff_map_sinhHalfDivHalf, gl11Weight, Nat.factorial_succ, ← hc']
      push_cast
      field_simp
    rw [coeff_one]
    rcases j with _ | j
    · rw [if_pos rfl]
      rw [hT0] at key
      simpa using key
    · rw [if_neg (Nat.succ_ne_zero j)]
      rw [hTs j] at key
      exact (mul_eq_zero.1 key).resolve_left hj
  have hfin := coeff_eq_of_exp_subst_mul_sinhHalfDivHalf hΛ hprod n
  have hn0 : n ≠ 0 := by omega
  rw [gl11Lambda, coeff_mk, if_neg hn0, hn.neg_one_pow] at hfin
  have h2' : (2 : k) ≠ 0 := two_ne_zero
  have : (2 : k) * coeff n a = 2 * (modifiedBernoulli n : k) := by linear_combination -hfin
  exact mul_left_cancel₀ h2' this

end Duflo

end LieSuper
