/-
The substitution of one letter: the Jacobian on the powers of a letter.
-/
import Canon.Lemmas.GoldmanTuraev.Centre.Center
import Canon.Lemmas.GoldmanTuraev.Solutions.Jacobian

/-!
# The powers of a letter

A tangential derivation has no coefficient on the powers of a letter, so the Jacobian of a tuple
of Lie series has no coefficient on `|xₖ^L|` for `L ≠ 1`, and the linear one is that of `uₖ` at
`xₖ`.  A central series of cyclic words without such terms is
`|∑ i, h(xᵢ) - h(x₁ + ⋯ + xₙ)|` for one power series `h`.

## Main results

* `GoldmanTuraev.leftJacobian_apply_replicate`: the Jacobian on the powers of a letter.
* `GoldmanTuraev.leftJacobian_add_smul_gen`: the effect of a change by multiples of the letters.
* `GoldmanTuraev.exists_powerSeries_of_central`: one series for all letters.
-/

open Finset

noncomputable section

namespace KV

variable {K : Type*} [Field K]

/-- The class of a series at a power of a letter is its coefficient there. -/
theorem Ass.cyclicClass_apply_replicate {X : Type*} [DecidableEq X] (f : Ass K X) (L : ℕ)
    (x : X) :
    Ass.cyclicClass f ↑(List.replicate L x) = Ass.coeff (List.replicate L x) f := by
  rw [Ass.cyclicClass_apply, sum_eq_single (List.replicate L x)]
  · intro b hb hne
    obtain ⟨k, rfl⟩ := (Cycle.coe_eq_coe.1
      (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hb))).symm
    exact absurd (List.rotate_replicate x L k) hne
  · intro h
    exact absurd (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl)) h

variable {n : ℕ}

/-- A tangential derivation has no coefficient on the powers of a letter. -/
theorem coeff_replicate_tupleDer (u : Fin n → Ass K (Fin n)) (k : Fin n) (L : ℕ)
    (f : Ass K (Fin n)) : Ass.coeff (List.replicate L k) (tupleDer u f) = 0 := by
  have hgen : ∀ (i : Fin n) (m : ℕ),
      Ass.coeff (List.replicate m k) (tupleDer u (Ass.gen i)) = 0 := by
    intro i m
    rw [tupleDer_gen, map_sub, Ass.coeff_gen_mul, Ass.coeff_mul_gen]
    rcases m with _ | m
    · simp
    · rw [List.replicate_succ]
      have h1 : (k :: List.replicate m k).getLast? = some k := by
        rw [← List.replicate_succ, List.getLast?_replicate]
        simp
      have h2 : (k :: List.replicate m k).dropLast = List.replicate m k := by
        rw [← List.replicate_succ, List.replicate_succ', List.dropLast_concat]
      simp [h1, h2]
  induction L using Nat.strong_induction_on generalizing f with
  | _ L ih =>
    rw [Ass.eq_algebraMap_add_sum_partialDeriv f, map_add, Algebra.algebraMap_eq_smul_one,
      map_smul, tupleDer_one, smul_zero, zero_add, map_sum, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [tupleDer_mul, map_add, Ass.coeff_mul, Ass.coeff_mul_gen,
      sum_eq_zero fun j _ => ?_, zero_add]
    · rcases L with _ | L
      · simp
      · rw [List.replicate_succ', List.dropLast_concat, ih L (Nat.lt_succ_self _)]
        simp
    · rw [List.drop_replicate, hgen, mul_zero]

/-- The powers of a tangential derivation have no coefficient on the powers of a letter. -/
theorem coeff_replicate_tupleDer_pow (u : Fin n → Ass K (Fin n)) (k : Fin n) (L m : ℕ)
    (f : Ass K (Fin n)) :
    Ass.coeff (List.replicate L k) ((tupleDer u ^ (m + 1)) f) = 0 := by
  rw [pow_succ', Module.End.mul_apply, coeff_replicate_tupleDer]

/-- A tangential automorphism keeps the coefficients on the powers of a letter. -/
theorem coeff_replicate_tanExp (u : Fin n → Ass K (Fin n)) (k : Fin n) (L : ℕ)
    (f : Ass K (Fin n)) :
    Ass.coeff (List.replicate L k) (tanExp u f) = Ass.coeff (List.replicate L k) f := by
  rw [coeff_tanExp, sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [coeff_replicate_tupleDer_pow]
    simp
  · simp

end KV

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
/-- **The Jacobian on the powers of a letter**: it only sees the linear term of `uₖ` in `xₖ`. -/
theorem leftJacobian_apply_replicate {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (k : Fin n) (L : ℕ) :
    leftJacobian u ↑(List.replicate L k) = if L = 1 then Ass.coeff [k] (u k) else 0 := by
  rw [leftJacobian, cyclicClass_sum_apply, sum_eq_single 0]
  · simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
      Module.End.one_apply, Ass.cyclicClass_apply_replicate, map_sum, Ass.coeff_gen_mul]
    rcases L with _ | L
    · simp
    · simp only [List.replicate_succ, List.head?_cons, Option.some.injEq, List.tail_cons,
        sum_ite_eq, mem_univ, if_true, coeff_leftDeriv]
      rw [← List.replicate_succ]
      split_ifs with h
      · rw [h, List.replicate_one]
      · exact coeff_replicate_of_mem_lie (hu k) k h
  · intro m _ hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [map_smul, Pi.smul_apply, Ass.cyclicClass_apply_replicate, coeff_replicate_tupleDer_pow,
      smul_zero]
  · simp

omit [CharZero K] in
/-- A change of a tuple by multiples of its letters keeps its derivation. -/
theorem tupleDer_add_smul_gen (u : Fin n → Ass K (Fin n)) (c : Fin n → K) :
    tupleDer (fun i => u i + c i • Ass.gen i) = tupleDer u := by
  symm
  refine tupleDer_unique _ _ (tupleDer_mul u) fun i => ?_
  rw [tupleDer_gen, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  abel

omit [CharZero K] in
/-- A change of a tuple by multiples of its letters adds their classes to the Jacobian. -/
theorem leftJacobian_add_smul_gen (u : Fin n → Ass K (Fin n)) (c : Fin n → K) :
    leftJacobian (fun i => u i + c i • Ass.gen i) =
      leftJacobian u + Ass.cyclicClass (∑ i, c i • Ass.gen i : Ass K (Fin n)) := by
  have hD := tupleDer_add_smul_gen u c
  have hgen : ∑ i, Ass.gen i * leftDeriv i (c i • Ass.gen i : Ass K (Fin n)) =
      ∑ i, c i • Ass.gen i := by
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_smul_comm]
    congr 1
    refine (congrArg (Ass.gen i * ·) (Ass.ext fun w => ?_)).trans (mul_one _)
    rw [coeff_leftDeriv, Ass.coeff_gen, Ass.coeff_one]
    simp
  ext v
  rw [leftJacobian, leftJacobian, Pi.add_apply, cyclicClass_sum_apply, cyclicClass_sum_apply, hD]
  simp only [map_add, mul_add, sum_add_distrib, hgen, smul_add, Pi.add_apply]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [map_smul, pow_succ, Module.End.mul_apply, map_sum, map_sum, map_sum,
      sum_eq_zero fun i _ => ?_]
    · simp
    · rw [map_smul, map_smul, map_smul, tupleDer_gen, map_sub, map_sub,
        cyclicClass_tupleDer_pow_mul_comm, sub_self, smul_zero]
  · simp

/-- **One series for all letters**: a central series of cyclic words without terms on the powers
of a letter is `|∑ i, h(xᵢ) - h(x₁ + ⋯ + xₙ)|`. -/
theorem exists_powerSeries_of_central (j : CyclicSeries K (Fin n))
    (hj : ∀ a, necklaceBracket a j = 0) (h0 : j ↑([] : List (Fin n)) = 0)
    (hk : ∀ (k : Fin n) (L : ℕ), j ↑(List.replicate (L + 1) k) = 0) :
    ∃ h : PowerSeries K, j = Ass.cyclicClass
      ((∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h (∑ i, Ass.gen i)) := by
  obtain ⟨H, H₀, e⟩ := exists_eq_of_forall_necklaceBracket_eq_zero j hj
  have he : ∀ (k : Fin n) (L : ℕ),
      PowerSeries.coeff (L + 1) (H k) = PowerSeries.coeff (L + 1) H₀ := by
    intro k L
    have h := rotationCount_mul_cyclicClass_sum_evalSeries H H₀ (List.replicate (L + 1) k)
    rw [← e, hk, mul_zero, List.length_replicate, sum_eq_single k, if_pos rfl] at h
    · have hL : ((L + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero L)
      exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hL)
    · intro i _ hi
      rw [if_neg]
      rw [List.replicate_succ, List.replicate_succ]
      exact fun e => hi (List.cons.inj e).1.symm
    · simp
  let h : PowerSeries K :=
    PowerSeries.mk fun L => if L = 0 then 0 else PowerSeries.coeff L H₀
  refine ⟨h, funext fun z => ?_⟩
  induction z using Quotient.inductionOn with | h v => ?_
  change j (↑v : Cycle (Fin n)) = Ass.cyclicClass _ (↑v : Cycle (Fin n))
  rcases eq_or_ne v [] with rfl | hv
  · rw [h0, show (↑([] : List (Fin n)) : Cycle (Fin n)) = ↑([] : List (Fin n)) from rfl,
      Ass.cyclicClass_apply, sum_eq_zero]
    intro w hw
    rw [List.length_eq_zero_iff.1 (show w.length = 0 by
      rw [← Cycle.length_coe w, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]
      simp)]
    simp [Ass.coeff_evalSeries_gen, Ass.coeff_evalSeries_sum_gen, h]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (rotationCount_pos hv).ne' :
    (rotationCount v : K) ≠ 0) ?_
  rw [e, rotationCount_mul_cyclicClass_sum_evalSeries, rotationCount_mul_cyclicClass_sum_evalSeries]
  obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.2 hv).ne'
  simp [hL, h, he]

end GoldmanTuraev

end
