/-
The tuple of a conjugated tangential derivation.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.TupleAction
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Conjugation of tangential derivations

For a tuple `u` without constant terms, `adTuple u w` is the tuple of `exp u ∘ w ∘ exp (-u)`.

## Main results

* `GoldmanTuraev.tupleDer_adTuple_tanExp`: the conjugation rule.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] {n : ℕ} {u : Fin n → Ass K (Fin n)}

theorem mem_degreeGE_zero {X : Type*} (f : Ass K X) : f ∈ degreeGE (gradedPart K X) 0 := by
  rw [degreeGE_zero]
  exact Submodule.mem_top

/-- The iterated brackets with a tuple without constant terms raise the degree. -/
theorem bracketTuple_pow_mem (hu : ∀ k, Ass.coeff [] (u k) = 0) (w : Fin n → Ass K (Fin n))
    (j : ℕ) : (bracketTuple u ^ j) w ∈ tupleDegGE K n j := by
  induction j with
  | zero => exact mem_tupleDegGE_iff.2 fun k => mem_degreeGE_zero _
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, bracketTuple_apply, Nat.add_comm]
    exact tbr_mem_tupleDegGE (mem_tupleDegGE_iff.2 fun k => Ass.mem_degreeGE_one_iff.2 (hu k)) ih

/-- The value `adTuple u w` up to a high degree. -/
theorem adTuple_sub_sum_mem (hu : ∀ k, Ass.coeff [] (u k) = 0) (w : Fin n → Ass K (Fin n))
    (N : ℕ) :
    adTuple u w - ∑ j ∈ range N, (j.factorial : K)⁻¹ • (bracketTuple u ^ j) w ∈
      tupleDegGE K n N := by
  refine mem_tupleDegGE_iff.2 fun k => ?_
  rw [Pi.sub_apply, Finset.sum_apply]
  exact Ass.sum_sub_partial_mem_degreeGE (fun j => Submodule.smul_mem _ _
    (mem_tupleDegGE_iff.1 (bracketTuple_pow_mem hu w j) k)) N

/-- The powers of `u` moved past a derivation. -/
theorem tupleDer_pow_mul (u w : Fin n → Ass K (Fin n)) (m : ℕ) :
    tupleDer u ^ m * tupleDer w = ∑ p ∈ antidiagonal m,
      m.choose p.1 • (tupleDer ((bracketTuple u ^ p.1) w) * tupleDer u ^ p.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : ∀ j, tupleDer u * tupleDer ((bracketTuple u ^ j) w) =
        tupleDer ((bracketTuple u ^ (j + 1)) w) +
          tupleDer ((bracketTuple u ^ j) w) * tupleDer u := fun j => by
      rw [pow_succ' (bracketTuple u), Module.End.mul_apply, bracketTuple_apply, tupleDer_tbr]
      refine LinearMap.ext fun g => ?_
      simp
    rw [pow_succ', mul_assoc, ih, mul_sum,
      sum_antidiagonal_choose_succ_nsmul
        (fun a b => tupleDer ((bracketTuple u ^ a) w) * tupleDer u ^ b)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hc : m.choose p.1 = m.choose p.2 := by
      rw [mem_antidiagonal] at hp
      rw [← hp, Nat.choose_symm_add]
    rw [mul_smul_comm, ← mul_assoc, step, add_mul, smul_add, pow_succ' (tupleDer u), mul_assoc,
      add_comm, ← hc]

variable [CharZero K]

/-- **Conjugation.**  `exp u` carries the derivation `w` to `adTuple u w`. -/
theorem tupleDer_adTuple_tanExp (hu : ∀ k, Ass.coeff [] (u k) = 0) (w : Fin n → Ass K (Fin n))
    (f : Ass K (Fin n)) :
    tupleDer (adTuple u w) (tanExp u f) = tanExp u (tupleDer w f) := by
  apply Ass.eq_of_forall_sub_mem_degreeGE
  intro N
  let F : ℕ → ℕ → Ass K (Fin n) := fun i j => ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) •
    tupleDer ((bracketTuple u ^ i) w) ((tupleDer u ^ j) f)
  have hF : ∀ i j, N ≤ i + j → F i j ∈ degreeGE (gradedPart K (Fin n)) N := fun i j hij =>
    Submodule.smul_mem _ _ (Ass.degreeGE_antitone (by omega : N ≤ j + i)
      (tupleDer_mem_degreeGE_add _ (mem_tupleDegGE_iff.1 (bracketTuple_pow_mem hu w i))
        (by simpa using tupleDer_pow_mem_degreeGE u j (mem_degreeGE_zero f))))
  have hA : tupleDer (adTuple u w) (tanExp u f) - ∑ i ∈ range N, ∑ j ∈ range N, F i j ∈
      degreeGE (gradedPart K (Fin n)) N := by
    set A := ∑ i ∈ range N, (i.factorial : K)⁻¹ • (bracketTuple u ^ i) w with hA'
    set B := ∑ j ∈ range N, (j.factorial : K)⁻¹ • (tupleDer u ^ j) f with hB'
    have hB : tupleDer A B = ∑ i ∈ range N, ∑ j ∈ range N, F i j := by
      let L : (Fin n → Ass K (Fin n)) →ₗ[K] Module.End K (Ass K (Fin n)) :=
        { toFun := tupleDer, map_add' := tupleDer_add, map_smul' := tupleDer_smul }
      change L A B = _
      simp only [hA', hB', map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum,
        smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]; rfl
    rw [← hB]
    have e : tupleDer (adTuple u w) (tanExp u f) - tupleDer A B =
        tupleDer (adTuple u w - A) (tanExp u f) + tupleDer A (tanExp u f - B) := by
      rw [map_sub, tupleDer_sub, LinearMap.sub_apply]
      abel
    rw [e]
    exact Submodule.add_mem _
      (Ass.degreeGE_antitone (by omega) (tupleDer_mem_degreeGE_add _
        (mem_tupleDegGE_iff.1 (adTuple_sub_sum_mem hu w N)) (mem_degreeGE_zero _)))
      (tupleDer_mem_degreeGE _ (tanExp_sub_sum_mem_degreeGE u f N))
  have hC : tanExp u (tupleDer w f) - ∑ k ∈ range N, ∑ m ∈ range (k + 1), F m (k - m) ∈
      degreeGE (gradedPart K (Fin n)) N := by
    have e : ∑ k ∈ range N, ∑ m ∈ range (k + 1), F m (k - m) =
        ∑ k ∈ range N, (k.factorial : K)⁻¹ • (tupleDer u ^ k) (tupleDer w f) := by
      refine sum_congr rfl fun k _ => ?_
      rw [← Module.End.mul_apply, tupleDer_pow_mul, LinearMap.sum_apply,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [LinearMap.smul_apply, Module.End.mul_apply, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        inv_factorial_mul_choose_cast (Nat.lt_succ_iff.mp (mem_range.mp hm))]
    rw [e]
    exact tanExp_sub_sum_mem_degreeGE u _ N
  have h := Submodule.add_mem _ (Submodule.sub_mem _ hA hC)
    (sum_range_sum_range_sub_sum_diag_mem (degreeGE (gradedPart K (Fin n)) N) F N hF)
  convert h using 1
  abel

end GoldmanTuraev

end
