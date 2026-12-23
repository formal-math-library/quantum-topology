/-
Verlinde numbers of the special linear algebra of rank one.
-/
import Canon.Lemmas.Verlinde.Numbers
import Canon.Lemmas.Verlinde.TypeA1

/-!
# Verlinde numbers of rank one

## Main results

* `FurtherNotions.number_typeA_one`: the sum over the weights.
* `FurtherNotions.number_typeA_one_level_one`, `FurtherNotions.number_typeA_one_level_two`: values.
-/

open Finset QuantumGroup Verlinde

namespace FurtherNotions

/-- The Verlinde numbers of `sl(2)` as sums over the weights `0, …, k`. -/
theorem number_typeA_one (k g : ℕ) :
    number (CartanDatum.typeA 1) k g = ∑ n ∈ range (k + 1),
      ((2 / (k + 2) * Real.sin (Real.pi * (n + 1) / (k + 2)) ^ 2 : ℝ) : ℂ) *
        ((2 / (k + 2) * Real.sin (Real.pi * (n + 1) / (k + 2)) ^ 2 : ℝ) : ℂ)⁻¹ ^ g := by
  have hmem (x : Fin 1 → ℤ) : x ∈ levelWeights (CartanDatum.typeA 1) k ↔ 0 ≤ x 0 ∧ x 0 ≤ k := by
    rw [levelWeights, CartanDatum.levelWeights_eq_alcoveLong, dif_pos (TypeA1.alcoveLong_finite _),
      Set.Finite.mem_toFinset, TypeA1.mem_alcoveLong, TypeA1.dualCoxeterNumber_eq]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have htr (n : ℕ) : projectorTrace (CartanDatum.typeA 1) k (fun _ => n) =
      2 / (k + 2) * Real.sin (Real.pi * (n + 1) / (k + 2)) ^ 2 := by
    have hk : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [projectorTrace, TypeA1.finprod_mem_positiveRoots, TypeA1.rootNorm_highestRoot,
      TypeA1.dualCoxeterNumber_eq, TypeA1.det_cartan, TypeA1.form_eq]
    simp only [Pi.add_apply, CartanDatum.rho, one_mul, Fintype.card_fin, pow_one, univ_unique,
      TypeA1.d_apply, prod_singleton]
    rw [show Real.pi * (2 * ((n + 1 : ℤ) : ℝ)) / (((2 : ℤ) : ℝ) * (k + ((2 : ℕ) : ℝ))) =
      Real.pi * (n + 1) / (k + 2) by push_cast; field_simp]
    push_cast
    field_simp
  rw [LevelWeights.number_eq_sum, sum_coe_sort (levelWeights (CartanDatum.typeA 1) k) fun σ =>
      (projectorTrace (CartanDatum.typeA 1) k σ : ℂ) *
        (projectorTrace (CartanDatum.typeA 1) k σ : ℂ)⁻¹ ^ g,
    TypeA1.eq_image_range_of_mem_iff _ k hmem, sum_image fun m _ n _ h => by
      simpa using congrFun h 0]
  exact sum_congr rfl fun n _ => by rw [htr]

/-- At level one the numbers of `sl(2)` are the powers of two. -/
theorem number_typeA_one_level_one (g : ℕ) : number (CartanDatum.typeA 1) 1 g = 2 ^ g := by
  have h1 : Real.pi * 2 / 3 = Real.pi - Real.pi / 3 := by ring
  have h2 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (x := 3) (by norm_num)
  rw [number_typeA_one, sum_range_succ, sum_range_one]
  norm_num [h1, Real.sin_pi_sub, div_pow, h2]
  ring

/-- At level two and genus two the number of `sl(2)` is ten. -/
theorem number_typeA_one_level_two : number (CartanDatum.typeA 1) 2 2 = 10 := by
  have h1 : Real.pi * 2 / 4 = Real.pi / 2 := by ring
  have h2 : Real.pi * 3 / 4 = Real.pi - Real.pi / 4 := by ring
  rw [number_typeA_one, sum_range_succ, sum_range_succ, sum_range_one]
  norm_num [h1, h2, Real.sin_pi_sub, div_pow]

end FurtherNotions
