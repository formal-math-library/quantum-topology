/-
The tangential field of a tuple in exponential coordinates.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.AdSeries
import Canon.Lemmas.GoldmanTuraev.Algebra.Gradient

/-!
# The field in exponential coordinates

For a tuple `v` of series with the extra letter the tangential derivation `expField v` sends
`e^{xₖ}` to `S_k e^{xₖ} - e^{xₖ} S_{k+1}`, where `S_m` is the sum of the `[xⱼ, vⱼ]` with `j < m`.
So it sends `e^{x₁} ⋯ e^{xₙ}` to `- e^{x₁} ⋯ e^{xₙ} S_n`.  At the gradient of a series this is the
derivation of Goldman's bracket with that series.

## Main definitions

* `GoldmanTuraev.partialMoment v m`: the sum `S_m`.
* `GoldmanTuraev.expField v`: the tuple.

## Main results

* `GoldmanTuraev.tupleDer_exp_gen`: a tangential derivation on the exponential of a letter.
* `GoldmanTuraev.tupleDer_expField_exp_gen`, `GoldmanTuraev.tupleDer_expField_prod`.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The sum of the commutators `[xⱼ, vⱼ]` over `j < m`. -/
def partialMoment (v : Fin n → Ass K (Fin (n + 1))) (m : ℕ) : Ass K (Fin (n + 1)) :=
  ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < m),
    (Ass.gen j.castSucc * v j - v j * Ass.gen j.castSucc)

theorem partialMoment_zero (v : Fin n → Ass K (Fin (n + 1))) : partialMoment v 0 = 0 := by
  simp [partialMoment]

theorem partialMoment_succ (v : Fin n → Ass K (Fin (n + 1))) (k : Fin n) :
    partialMoment v ((k : ℕ) + 1) =
      partialMoment v k + (Ass.gen k.castSucc * v k - v k * Ass.gen k.castSucc) := by
  have e : univ.filter (fun j : Fin n => (j : ℕ) < k + 1) =
      insert k (univ.filter fun j : Fin n => (j : ℕ) < k) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  simp only [partialMoment, e]
  rw [sum_insert (by simp)]
  abel

theorem partialMoment_self (v : Fin n → Ass K (Fin (n + 1))) :
    partialMoment v n = ∑ j, (Ass.gen j.castSucc * v j - v j * Ass.gen j.castSucc) := by
  rw [partialMoment, filter_true_of_mem fun j _ => j.isLt]

variable [CharZero K]

/-- The tuple of the derivation `e^{xₖ} ↦ S_k e^{xₖ} - e^{xₖ} S_{k+1}`. -/
def expField (v : Fin n → Ass K (Fin (n + 1))) : Fin (n + 1) → Ass K (Fin (n + 1)) :=
  Fin.snoc (fun k => -adSeries (toddSeries K) (Ass.gen k.castSucc) (v k) - partialMoment v k) 0

/-- A tangential derivation sends `e^x`, for a letter `x`, to `[e^x, a]`. -/
theorem tupleDer_exp_gen {m : ℕ} (a : Fin m → Ass K (Fin m)) (i : Fin m) :
    tupleDer a (exp (Ass.gen i)) = exp (Ass.gen i) * a i - a i * exp (Ass.gen i) := by
  have hp : ∀ k : ℕ, tupleDer a ((Ass.gen i : Ass K (Fin m)) ^ k) =
      Ass.gen i ^ k * a i - a i * Ass.gen i ^ k := by
    intro k
    induction k with
    | zero => simp [tupleDer_one]
    | succ k ih =>
      rw [pow_succ, tupleDer_mul, tupleDer_gen, ih]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
  apply Ass.eq_of_forall_sub_mem_degreeGE
  intro N
  have hi : Ass.coeff [] (Ass.gen i : Ass K (Fin m)) = 0 := by simp [Ass.coeff_gen]
  set B := ∑ k ∈ range N, (k.factorial : K)⁻¹ • (Ass.gen i : Ass K (Fin m)) ^ k
  have hB : tupleDer a B = B * a i - a i * B := by
    rw [map_sum, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, hp, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h := Ass.exp_sub_sum_mem_degreeGE hi N
  have e : tupleDer a (exp (Ass.gen i)) - (exp (Ass.gen i) * a i - a i * exp (Ass.gen i)) =
      tupleDer a (exp (Ass.gen i) - B) -
        ((exp (Ass.gen i) - B) * a i - a i * (exp (Ass.gen i) - B)) := by
    rw [map_sub, hB, sub_mul, mul_sub]
    abel
  rw [e]
  exact Submodule.sub_mem _ (tupleDer_mem_degreeGE a h)
    (Submodule.sub_mem _ (Ass.mul_mem_degreeGE_left h _) (Ass.mul_mem_degreeGE_right _ h))

theorem tupleDer_expField_exp_gen (v : Fin n → Ass K (Fin (n + 1))) (k : Fin n) :
    tupleDer (expField v) (exp (Ass.gen k.castSucc)) =
      partialMoment v k * exp (Ass.gen k.castSucc) -
        exp (Ass.gen k.castSucc) * partialMoment v ((k : ℕ) + 1) := by
  have hx : Ass.coeff [] (Ass.gen k.castSucc : Ass K (Fin (n + 1))) = 0 := by simp [Ass.coeff_gen]
  rw [tupleDer_exp_gen, expField, Fin.snoc_castSucc, partialMoment_succ]
  set A := adSeries (toddSeries K) (Ass.gen k.castSucc) (v k) with hA
  set c : Ass K (Fin (n + 1)) := exp (Ass.gen k.castSucc) with hc
  have h : c * A - A * c = c * (Ass.gen k.castSucc * v k - v k * Ass.gen k.castSucc) :=
    exp_commutator_toddSeries hx (v k)
  have e : ∀ a S : Ass K (Fin (n + 1)), c * (-a - S) - (-a - S) * c =
      S * c - c * S - (c * a - a * c) := fun a S => by
    refine Subtype.ext ?_
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_neg]
    noncomm_ring
  rw [e, h, mul_add, sub_add_eq_sub_sub]

/-- The field on the product of the exponentials of the letters. -/
theorem tupleDer_expField_prod (v : Fin n → Ass K (Fin (n + 1))) :
    tupleDer (expField v)
        (List.ofFn fun i : Fin n => exp (Ass.gen i.castSucc : Ass K (Fin (n + 1)))).prod =
      -((List.ofFn fun i : Fin n => exp (Ass.gen i.castSucc : Ass K (Fin (n + 1)))).prod *
        partialMoment v n) := by
  set L : List (Ass K (Fin (n + 1))) :=
    List.ofFn fun i : Fin n => exp (Ass.gen i.castSucc : Ass K (Fin (n + 1))) with hL
  suffices h : ∀ m ≤ n, tupleDer (expField v) (L.take m).prod =
      -((L.take m).prod * partialMoment v m) by
    simpa [L, List.take_of_length_le] using h n le_rfl
  intro m hm
  induction m with
  | zero => simp [tupleDer_one, partialMoment_zero]
  | succ m ih =>
    have hl : m < L.length := by simp [L]; omega
    have hg : L[m]'hl = exp (Ass.gen (⟨m, by omega⟩ : Fin n).castSucc) := by simp [L]
    have e : ∀ a c S S' : Ass K (Fin (n + 1)), a * (S * c - c * S') + -(a * S) * c =
        -(a * c * S') := fun a c S S' => by
      refine Subtype.ext ?_
      simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_neg]
      noncomm_ring
    rw [List.prod_take_succ L m hl, hg, tupleDer_mul, ih (by omega),
      tupleDer_expField_exp_gen v ⟨m, by omega⟩]
    exact e _ _ _ _

end GoldmanTuraev

end
