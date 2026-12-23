import Canon.Lemmas.KashiwaraVergne.JacSeries

/-!
# Some tangential derivations in two variables and functionals on cyclic words

The tuples `r = (y, 0)`, `t = (y, x)` and `([x, y], 0)` in the variables `x`, `y` are tangential
derivations, over every field. The functionals on series that add the coefficients of the
rotations of `x y`, and of `x y x y`, descend to the space `tr_2` of cyclic words. These serve
to compute values of the divergence and of the cocycle `j`.

## Main results

* `KV.gen_one_zero_mem_tder`, `KV.gen_one_gen_zero_mem_tder`, `KV.lie_gen_zero_mem_tder`: the
  three tuples lie in `KV.tder K 2`.
* `KV.tr.exists_coeff_xy`, `KV.tr.exists_coeff_xyxy`: the two functionals on `tr_2`.
* `KV.div_lie_gen_zero`: the divergence of `([x, y], 0)` is `-tr (x y)`.
* `KV.coeff_xy_jac_smul_lie_gen_zero`, `KV.coeff_xyxy_jac_smul_lie_gen_zero`: for
  `u = s ([x, y], 0)`, the cyclic word `x y` has coefficient `-s` and the cyclic word
  `x y x y` has coefficient `s ^ 2` in `j(exp u)`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- The tuple `r = (y, 0)` is a tangential derivation. -/
theorem gen_one_zero_mem_tder : (![gen 1, 0] : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := by
  refine mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨gen_mem_lie 1, by simp [coeff_gen]⟩
  · exact ⟨(lie K (Fin 2)).zero_mem', by simp⟩

/-- The tuple `t = (y, x)` is a tangential derivation. -/
theorem gen_one_gen_zero_mem_tder : (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := by
  refine mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨gen_mem_lie 1, by simp [coeff_gen]⟩
  · exact ⟨gen_mem_lie 0, by simp [coeff_gen]⟩

/-- The tuple `([x, y], 0)` is a tangential derivation. -/
theorem lie_gen_zero_mem_tder :
    (![gen 0 * gen 1 - gen 1 * gen 0, 0] : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := by
  refine mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨mul_sub_mul_mem_lie (gen_mem_lie 0) (gen_mem_lie 1),
      by simp [coeff_gen_mul, coeff_gen]⟩
  · exact ⟨(lie K (Fin 2)).zero_mem', by simp⟩

/-- The functional on series that adds the coefficients of `x y` and `y x` descends to cyclic
words. -/
theorem tr.exists_coeff_xy :
    ∃ φ : tr K (Fin 2) →ₗ[K] K, ∀ f, φ (tr.mk f) = coeff [0, 1] f + coeff [1, 0] f := by
  have h1 : (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) 1 = 0 := by
    simp [coeff_one]
  have hc : ∀ a b : Ass K (Fin 2),
      (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) (a * b) =
      (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) (b * a) := by
    intro a b
    simp [coeff_mul, Finset.sum_range_succ]
    ring
  obtain ⟨φ, hφ⟩ := tr.exists_lift _ h1 hc
  exact ⟨φ, fun f => by rw [hφ, LinearMap.add_apply]⟩

/-- The functional on series that adds the coefficients of `x y x y` and `y x y x` descends to
cyclic words. -/
theorem tr.exists_coeff_xyxy :
    ∃ ψ : tr K (Fin 2) →ₗ[K] K,
      ∀ f, ψ (tr.mk f) = coeff [0, 1, 0, 1] f + coeff [1, 0, 1, 0] f := by
  have h1 : (coeff [0, 1, 0, 1] + coeff [1, 0, 1, 0] : Ass K (Fin 2) →ₗ[K] K) 1 = 0 := by
    simp [coeff_one]
  have hc : ∀ a b : Ass K (Fin 2),
      (coeff [0, 1, 0, 1] + coeff [1, 0, 1, 0] : Ass K (Fin 2) →ₗ[K] K) (a * b) =
      (coeff [0, 1, 0, 1] + coeff [1, 0, 1, 0] : Ass K (Fin 2) →ₗ[K] K) (b * a) := by
    intro a b
    simp [coeff_mul, Finset.sum_range_succ]
    ring
  obtain ⟨ψ, hψ⟩ := tr.exists_lift _ h1 hc
  exact ⟨ψ, fun f => by rw [hψ, LinearMap.add_apply]⟩

/-- For the tuple `s ([x, y], 0)` the series `∑ k, x_k (∂_k a_k)` is `-s x y`. -/
theorem sum_gen_mul_partialDeriv_smul_lie_gen_zero (s : K) :
    ∑ k, gen k * partialDeriv k
      ((s • (![gen 0 * gen 1 - gen 1 * gen 0, 0] : Fin 2 → Ass K (Fin 2))) k) =
      -(s • (gen 0 * gen 1)) := by
  have e0 : partialDeriv 0 (gen 0 * gen 1 - gen 1 * gen 0 : Ass K (Fin 2)) = -gen 1 := by
    rw [map_sub, partialDeriv_mul_gen, partialDeriv_mul_gen, if_neg (by decide), if_pos rfl,
      zero_sub]
  rw [Fin.sum_univ_two]
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero, map_zero,
    mul_zero, add_zero, map_smul, e0]
  rw [mul_smul_comm]
  exact (congrArg (s • ·) (mul_neg (gen 0 : Ass K (Fin 2)) (gen 1))).trans (smul_neg _ _)

/-- The divergence of `([x, y], 0)` is `-tr (x y)`. -/
theorem div_lie_gen_zero :
    div (![gen 0 * gen 1 - gen 1 * gen 0, 0] : Fin 2 → Ass K (Fin 2)) =
      -tr.mk (gen 0 * gen 1) := by
  have h := sum_gen_mul_partialDeriv_smul_lie_gen_zero (K := K) 1
  rw [one_smul, one_smul] at h
  rw [div_apply, h, map_neg]

/-- The first terms of `j(exp u)` for `u = s ([x, y], 0)`: up to the class of a series that
starts in degree six, it is `-s tr (x y)` plus half the class of `u (-s x y)`. -/
theorem exists_jac_smul_lie_gen_zero [CharZero K] (s : K) :
    ∃ R ∈ degreeGE (gradedPart K (Fin 2)) 6,
      jac (s • (![gen 0 * gen 1 - gen 1 * gen 0, 0] : Fin 2 → Ass K (Fin 2))) =
        -(s • tr.mk (gen 0 * gen 1)) +
          (2 : K)⁻¹ • tr.mk (tupleDer (s • (![gen 0 * gen 1 - gen 1 * gen 0, 0] :
            Fin 2 → Ass K (Fin 2))) (-(s • (gen 0 * gen 1)))) + tr.mk R := by
  have h01 := Ass.mul_mem_degreeGE (gen_mem_degreeGE_one (K := K) (0 : Fin 2))
    (gen_mem_degreeGE_one (1 : Fin 2))
  have h10 := Ass.mul_mem_degreeGE (gen_mem_degreeGE_one (K := K) (1 : Fin 2))
    (gen_mem_degreeGE_one (0 : Fin 2))
  have ha : ∀ k, (s • (![gen 0 * gen 1 - gen 1 * gen 0, 0] : Fin 2 → Ass K (Fin 2))) k ∈
      degreeGE (gradedPart K (Fin 2)) 2 := by
    intro k
    fin_cases k
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h01 h10)
    · simp
  have hS := sum_gen_mul_partialDeriv_smul_lie_gen_zero s
  obtain ⟨R, hR, h⟩ := exists_jac_eq (e := 2) (d := 2) (by norm_num) ha
    (hS ▸ Submodule.neg_mem _ (Submodule.smul_mem _ _ h01))
  refine ⟨R, hR, ?_⟩
  rw [h, hS, div_apply, hS, map_neg, map_smul]

/-- For `u = s ([x, y], 0)` the cyclic word `x y` has coefficient `-s` in `j(exp u)`: the term
of degree two of `j(exp u)` is `div u = -s tr (x y)`. -/
theorem coeff_xy_jac_smul_lie_gen_zero [CharZero K] (s : K) (φ : tr K (Fin 2) →ₗ[K] K)
    (hφ : ∀ f, φ (tr.mk f) = coeff [0, 1] f + coeff [1, 0] f) :
    φ (jac (s • (![gen 0 * gen 1 - gen 1 * gen 0, 0] : Fin 2 → Ass K (Fin 2)))) = -s := by
  obtain ⟨R, hR, h⟩ := exists_jac_smul_lie_gen_zero s
  have hR1 := mem_degreeGE_iff_coeff.mp hR [0, 1] (by simp)
  have hR2 := mem_degreeGE_iff_coeff.mp hR [1, 0] (by simp)
  rw [h, map_add, map_add, map_neg, map_smul, map_smul, hφ, hφ, hφ, hR1, hR2]
  simp [tupleDer_mul, tupleDer_gen, coeff_gen_mul, coeff_gen, mul_sub, sub_mul, mul_assoc]

/-- For `u = s ([x, y], 0)` the cyclic word `x y x y` has coefficient `s ^ 2` in `j(exp u)`:
`u · div u = 2 s ^ 2 (tr (x y x y) - tr (x x y y))` enters with the factor `1 / 2`. -/
theorem coeff_xyxy_jac_smul_lie_gen_zero [CharZero K] (s : K) (ψ : tr K (Fin 2) →ₗ[K] K)
    (hψ : ∀ f, ψ (tr.mk f) = coeff [0, 1, 0, 1] f + coeff [1, 0, 1, 0] f) :
    ψ (jac (s • (![gen 0 * gen 1 - gen 1 * gen 0, 0] : Fin 2 → Ass K (Fin 2)))) = s ^ 2 := by
  obtain ⟨R, hR, h⟩ := exists_jac_smul_lie_gen_zero s
  have hR1 := mem_degreeGE_iff_coeff.mp hR [0, 1, 0, 1] (by simp)
  have hR2 := mem_degreeGE_iff_coeff.mp hR [1, 0, 1, 0] (by simp)
  rw [h, map_add, map_add, map_neg, map_smul, map_smul, hψ, hψ, hψ, hR1, hR2]
  simp [tupleDer_mul, tupleDer_gen, coeff_gen_mul, coeff_gen, mul_sub, sub_mul, mul_assoc]
  field_simp
  ring

end KV
