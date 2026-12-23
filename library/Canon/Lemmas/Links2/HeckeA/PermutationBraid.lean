import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Links2.HeckeA.StandardBasis
import Canon.Published2.HeckeA.Crossing

/-!
# Positive permutation braids in the Hecke algebra

* `Published2.HeckeA.permutationBraidBasis_apply_word`: the product of the crossings along a reduced
  word.
* `Published2.HeckeA.standardTrace_permutationBraidBasis_mul`: for `x = 1` the positive permutation
  braids of `π` and `π⁻¹` are dual bases for the standard trace.
* `Published2.HeckeA.toPermAlgebra_permutationBraidBasis`: for `s = x = 1` they are the inverses of
  the permutations in the group algebra.
-/

open Garside.Perm StandardForms.JimboHecke

namespace Published2.HeckeA

variable {R : Type*} [CommRing R] (s x : Rˣ) {n : ℕ}

/-- The positive permutation braid of a permutation in terms of the standard basis. -/
theorem permutationBraidBasis_apply (π : Equiv.Perm (Fin n)) :
    permutationBraidBasis s x n π =
      ((x * ↑s⁻¹ : R) ^ invCount π) • standardBasis ((s : R) ^ 2 - 1) ((s : R) ^ 2) n π⁻¹ := by
  rw [permutationBraidBasis, Module.Basis.reindex_apply, Equiv.inv_symm, Equiv.inv_apply,
    Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_mul,
    invCount_inv]

/-- The positive permutation braid of the inverse of a permutation is the product of the crossings
along any reduced word. -/
theorem permutationBraidBasis_apply_word {π : Equiv.Perm (Fin n)} {w : List (Fin (n - 1))}
    (h : IsReducedWord π w) :
    permutationBraidBasis s x n π⁻¹ = ↑(w.map (crossing s x)).prod := by
  have key : ∀ v : List (Fin (n - 1)), ((v.map (crossing s x)).prod :
      HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) =
        ((x * ↑s⁻¹ : R) ^ v.length) • (v.map (HeckeAlgebraB.T _ _)).prod := by
    intro v
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, List.prod_cons,
        List.length_cons, pow_succ' (x * ↑s⁻¹ : R), crossing, smul_mul_smul_comm]
  rw [key, permutationBraidBasis_apply, inv_inv, invCount_inv, standardBasis_apply _ _ h,
    length_eq_invCount h]

/-- For `x = 1` the positive permutation braids of `π` and `π⁻¹` are dual to each other for the
standard trace. -/
theorem standardTrace_permutationBraidBasis_mul (π ρ : Equiv.Perm (Fin n)) :
    standardTrace _ _ n (permutationBraidBasis s 1 n π * permutationBraidBasis s 1 n ρ) =
      if π * ρ = 1 then 1 else 0 := by
  have h' : π⁻¹ * ρ⁻¹ = 1 ↔ π * ρ = 1 := by
    rw [← mul_inv_rev, inv_eq_one, mul_eq_one_iff_eq_inv, mul_eq_one_iff_eq_inv']
  rw [permutationBraidBasis_apply, permutationBraidBasis_apply, smul_mul_smul_comm, map_smul,
    standardTrace_mul, if_congr h' rfl rfl]
  split_ifs with h
  · have hs : (↑s⁻¹ * ↑s⁻¹ * (s : R) ^ 2) = 1 := by
      rw [sq, mul_mul_mul_comm, Units.inv_mul, one_mul]
    rw [eq_inv_of_mul_eq_one_left h, inv_inv, invCount_inv, ← mul_pow, smul_eq_mul, ← mul_pow,
      Units.val_one, one_mul, hs, one_pow]
  · rw [smul_zero]

/-- The expansion of an element in the basis dual to the positive permutation braids. -/
theorem sum_standardTrace_smul (g : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) :
    ∑ π, standardTrace _ _ n (g * permutationBraidBasis s 1 n π) •
      permutationBraidBasis s 1 n π⁻¹ = g := by
  have h : ∑ π, ((standardTrace _ _ n ∘ₗ
      LinearMap.mulRight R (permutationBraidBasis s 1 n π)).smulRight
        (permutationBraidBasis s 1 n π⁻¹)) = LinearMap.id :=
    (permutationBraidBasis s 1 n).ext fun ρ => by
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
        LinearMap.mulRight_apply, standardTrace_permutationBraidBasis_mul, LinearMap.id_apply,
        mul_eq_one_iff_inv_eq, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), inv_inv]
  simpa using LinearMap.congr_fun h g

/-- For `s = x = 1` the Hecke algebra is the group algebra of the symmetric group, and the positive
permutation braid of a permutation is its inverse. -/
theorem toPermAlgebra_permutationBraidBasis {K : Type*} [Field K]
    (h : ((1 : Kˣ) : K) ^ 2 - 1 = 0) (h' : ((1 : Kˣ) : K) ^ 2 = 1) (π : Equiv.Perm (Fin n)) :
    HeckeAlgebraB.toPermAlgebra _ _ h h' (permutationBraidBasis 1 1 n π) =
      MonoidAlgebra.of K _ π⁻¹ := by
  obtain ⟨w, hw⟩ := exists_isReducedWord π⁻¹
  have hc : (((1 : Kˣ) : K) * ↑(1 : Kˣ)⁻¹) = 1 := Units.mul_inv _
  rw [permutationBraidBasis_apply, hc, one_pow, one_smul, standardBasis_apply _ _ hw, ← hw.1,
    map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Braid.BraidGroup.toPerm_σ,
      HeckeAlgebraB.toPermAlgebra_T]
    rfl)

end Published2.HeckeA
