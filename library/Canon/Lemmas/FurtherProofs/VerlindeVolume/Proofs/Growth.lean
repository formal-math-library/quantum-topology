/-
The growth of the Verlinde numbers with the level.
-/
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.FactorConstant
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Fibre

/-!
# The growth of the Verlinde numbers

For a simple Lie algebra of rank `r` with `N` positive roots, the Verlinde number of genus `p + 1`
and level `k` over `k ^ (p (r + 2 N))` is `O(1/k)` away from Witten's mass of the simple factor.

## Main results

* `FurtherProofs.VerlindeVolume.exists_isBigO_number_div_sub`
-/

open QuantumGroup Finset Real Filter Asymptotics WittenVolume

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- A product of sequences that are `O(u)` away from constants is `O(u)` away from the product of
the constants. -/
theorem isBigO_mul_sub {f f' u : ℕ → ℝ} {a a' : ℝ} (hu : u =O[atTop] fun _ => (1 : ℝ))
    (h : (fun k => f k - a) =O[atTop] u) (h' : (fun k => f' k - a') =O[atTop] u) :
    (fun k => f k * f' k - a * a') =O[atTop] u := by
  have h₁ : (fun k => (f k - a) * (f' k - a')) =O[atTop] u := by simpa using h.mul (h'.trans hu)
  exact ((h₁.add (h.const_mul_left a')).add (h'.const_mul_left a)).congr_left fun k => by ring

/-- The same for a finite product. -/
theorem isBigO_prod_sub {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ} {u : ℕ → ℝ}
    (hu : u =O[atTop] fun _ => (1 : ℝ)) (h : ∀ i ∈ s, (fun k => f i k - a i) =O[atTop] u) :
    (fun k => ∏ i ∈ s, f i k - ∏ i ∈ s, a i) =O[atTop] u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero _ _
  | insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact isBigO_mul_sub hu (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The sum over the weights with one chosen vertex, over the power of the shifted level. -/
theorem isBigO_sum_vertexFibre (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {p : ℕ}
    (hp : 1 ≤ p) (o : Option I) [Decidable (IsSpecialVertex C o)] :
    (fun k : ℕ => (∑ σ ∈ vertexFibre C k o, sineTerm C k p σ) /
        (((k : ℝ) + C.dualCoxeterNumber) ^ (2 * p)) ^ C.positiveRoots.ncard -
      if IsSpecialVertex C o then (∑' n, limitTerm C p n) /
        ((2 * π) ^ (2 * p)) ^ C.positiveRoots.ncard else 0) =O[atTop] fun k : ℕ => (k : ℝ)⁻¹ := by
  have hN : C.positiveRoots.ncard = hC.finite_positiveRoots.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hC.finite_positiveRoots
  rw [hN]
  set N := hC.finite_positiveRoots.toFinset.card
  have hle : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ k + C.dualCoxeterNumber := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact ⟨Nat.one_le_cast.2 hk, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
  split_ifs with ho
  · obtain ⟨c, hc, h⟩ := exists_abs_sum_fibre_sub_le hC hI ho hp
    refine IsBigO.of_bound (c / ((2 * π) ^ (2 * p)) ^ N) ?_
    filter_upwards [hle] with k hk
    have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk.1
    set K := (k : ℝ) + C.dualCoxeterNumber
    have hK : 0 < K := hk0.trans_le hk.2
    have hQ : 0 < (K ^ (2 * p)) ^ N := by positivity
    have h1 := h k
    rw [div_pow K, div_pow (K ^ (2 * p))] at h1
    rw [norm_of_nonneg (inv_nonneg.2 hk0.le), Real.norm_eq_abs, div_sub' hQ.ne', abs_div,
      abs_of_pos hQ, div_le_iff₀ hQ]
    refine ((congrArg abs ?_).le.trans h1).trans ?_
    · ring
    · rw [div_eq_mul_inv _ K, mul_div_assoc']
      have h2 := mul_le_mul_of_nonneg_left (inv_anti₀ hk0 hk.2)
        (by positivity : 0 ≤ c * (K ^ (2 * p)) ^ N / ((2 * π) ^ (2 * p)) ^ N)
      refine h2.trans_eq ?_
      ring
  · obtain ⟨c, hc, h⟩ := exists_abs_sum_fibre_le hC hI ho hp
    have hN1 : N ≠ 0 := (card_pos.2 ⟨_, single_mem_positiveRoots hC hI.1.some⟩).ne'
    refine IsBigO.of_bound c ?_
    filter_upwards [hle] with k hk
    have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk.1
    have h1 := h k
    set K := (k : ℝ) + C.dualCoxeterNumber
    have hK : 0 < K := hk0.trans_le hk.2
    rw [sub_zero, norm_of_nonneg (inv_nonneg.2 hk0.le), Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < (K ^ (2 * p)) ^ N), div_le_iff₀ (by positivity),
      ← pow_sub_one_mul hN1 (K ^ (2 * p))]
    refine h1.trans ?_
    have h2 : 1 ≤ (k : ℝ)⁻¹ * K ^ (2 * p) := by
      rw [inv_mul_eq_div, one_le_div hk0]
      exact hk.2.trans (le_self_pow₀ (hk.1.trans hk.2) (by omega))
    calc c * (K ^ (2 * p)) ^ (N - 1) = c * (K ^ (2 * p)) ^ (N - 1) * 1 := (mul_one _).symm
      _ ≤ c * (K ^ (2 * p)) ^ (N - 1) * ((k : ℝ)⁻¹ * K ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

omit [DecidableEq I] in
/-- The number of special vertices of the alcove. -/
theorem card_isSpecialVertex [DecidablePred (IsSpecialVertex C)] :
    #{o | IsSpecialVertex C o} = 1 + {i | C.highestRoot i = 1}.ncard := by
  classical
  have h : IsSpecialVertex C none := fun j h => (Option.not_mem_none j h).elim
  rw [card_filter, Fintype.sum_option, if_pos h, ← card_filter, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]
  simp [IsSpecialVertex]

/-- The Verlinde number as a sum over the weights of the level. -/
theorem number_eq_mul_sum (hC : C.IsFiniteType) (p k : ℕ) :
    Verlinde.number C k (p + 1) =
      (((((k : ℝ) + C.dualCoxeterNumber) ^ Fintype.card I * ((C.cartan.det : ℝ) *
        ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ)))) ^ p *
          ∑ σ ∈ Verlinde.levelWeights C k, sineTerm C k p σ : ℝ) : ℂ) := by
  rw [Verlinde.LevelWeights.number_eq_sum, mul_sum, Complex.ofReal_sum,
    ← sum_coe_sort (Verlinde.levelWeights C k)]
  refine sum_congr rfl fun σ _ => ?_
  have hσ := Verlinde.LevelWeights.projectorTrace_pos C k σ.2
  rw [pow_succ', mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hσ.ne'), ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, Verlinde.projectorTrace, inv_div, div_pow, ← mul_assoc,
    WittenVolume.sineTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots,
    finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots, div_eq_mul_inv, ← prod_pow,
    ← prod_inv_distrib]
  simp_rw [rootValue_shiftedPoint_natCoord (mem_levelWeights_iff_sum.1 σ.2).2.2.1, pow_mul,
    mul_div_assoc', div_div]

omit [DecidableEq I] in
/-- The inverse powers of Weyl's dimensions in terms of the limit series. -/
theorem inv_prod_div_pow_eq (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (p : ℕ) (n : I → ℕ) :
    ((∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β ((fun i => (n i : ℤ)) + C.rho) : ℝ)) /
        ∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β C.rho : ℝ))⁻¹ ^ (2 * p) =
      (∏ β ∈ hC.finite_positiveRoots.toFinset,
        (2 * (C.form β C.rho : ℝ) / (C.rootNorm C.highestRoot : ℝ))) ^ (2 * p) *
          limitTerm C p n := by
  have hΘ : (C.rootNorm C.highestRoot : ℝ) ≠ 0 :=
    Int.cast_ne_zero.2 (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1).ne'
  rw [limitTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots, ← prod_div_distrib,
    ← prod_inv_distrib, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun β _ => ?_
  have h := rootValue_shiftedPoint_natCoord (C := C) (fun i => Int.natCast_nonneg (n i)) β
  rw [show natCoord (fun i => (n i : ℤ)) = n from funext fun i => Int.toNat_natCast _] at h
  rw [h, ← inv_pow, ← mul_pow]
  congr 1
  field_simp

/-- **The growth of the Verlinde numbers of a simple Lie algebra.**  Over the power of the level
they tend to Witten's mass of the simple factor, with an error that is inverse to the level. -/
theorem exists_isBigO_number_div_sub (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {p : ℕ}
    (hp : 1 ≤ p) :
    ∃ f : ℕ → ℝ, (∀ k, Verlinde.number C k (p + 1) = f k) ∧
      (fun k : ℕ => f k / (k : ℝ) ^ (p * (Fintype.card I + 2 * C.positiveRoots.ncard)) -
        ((1 + {i | C.highestRoot i = 1}.ncard : ℕ) : ℝ) *
          ((2 * π) ^ (Fintype.card I + C.positiveRoots.ncard) *
            √((C.cartan.det : ℝ) * ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ))) /
            ∏ β ∈ hC.finite_positiveRoots.toFinset,
              (2 * (C.form β C.rho : ℝ) / (C.rootNorm C.highestRoot : ℝ))) ^ (2 * p) *
          ((2 * π) ^ (2 * (p * (Fintype.card I + 2 * C.positiveRoots.ncard))))⁻¹ *
          ∑' n : I → ℕ, ((∏ β ∈ hC.finite_positiveRoots.toFinset,
              (C.form β ((fun i => (n i : ℤ)) + C.rho) : ℝ)) /
            ∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β C.rho : ℝ))⁻¹ ^ (2 * p)) =O[atTop]
        fun k : ℕ => (k : ℝ)⁻¹ := by
  classical
  refine ⟨_, number_eq_mul_sum hC p, ?_⟩
  simp_rw [inv_prod_div_pow_eq hC hI, tsum_mul_left]
  set D := (C.cartan.det : ℝ) * ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ))
  set P := ∏ β ∈ hC.finite_positiveRoots.toFinset,
    (2 * (C.form β C.rho : ℝ) / (C.rootNorm C.highestRoot : ℝ))
  set N := C.positiveRoots.ncard
  set r := Fintype.card I
  set L := ∑' n, limitTerm C p n
  have hΘ : (0 : ℝ) < (C.rootNorm C.highestRoot : ℝ) :=
    Int.cast_pos.2 (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1)
  have hD : 0 ≤ D := mul_nonneg (Int.cast_nonneg hC.det_cartan_pos.le)
    (prod_nonneg fun i _ => div_nonneg hΘ.le (by positivity))
  have hP : P ≠ 0 := prod_ne_zero_iff.2 fun β hβ => div_ne_zero
    (mul_ne_zero two_ne_zero (prod_ne_zero_iff.1 (prod_form_pos (x := C.rho) hC
      fun _ => Int.one_pos).ne' β hβ)) hΘ.ne'
  have hu : (fun k : ℕ => (k : ℝ)⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
    tendsto_inv_atTop_nhds_zero_nat.isBigO_one ℝ
  have h1 : (fun k : ℕ => (∑ σ ∈ Verlinde.levelWeights C k, WittenVolume.sineTerm C k p σ) /
        (((k : ℝ) + C.dualCoxeterNumber) ^ (2 * p)) ^ N -
      ((1 + {i | C.highestRoot i = 1}.ncard : ℕ) : ℝ) * (L / ((2 * π) ^ (2 * p)) ^ N)) =O[atTop]
        fun k : ℕ => (k : ℝ)⁻¹ := by
    refine (IsBigO.sum fun o (_ : o ∈ univ) =>
      isBigO_sum_vertexFibre hC hI hp o).congr_left fun k => ?_
    rw [Finset.sum_apply, sum_sub_distrib, ← sum_div, ← sum_filter, sum_const, nsmul_eq_mul,
      card_isSpecialVertex]
    exact congrArg (· / _ - _) (sum_fiberwise _ _ _)
  have h2 : (fun k : ℕ => ∏ _i ∈ range (p * (r + 2 * N)), ((k : ℝ) + C.dualCoxeterNumber) / k -
      ∏ _i ∈ range (p * (r + 2 * N)), 1) =O[atTop] fun k : ℕ => (k : ℝ)⁻¹ := by
    refine isBigO_prod_sub _ hu fun _ _ => ?_
    refine ((isBigO_refl _ _).const_mul_left (C.dualCoxeterNumber : ℝ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_atTop 0] with k hk
    field_simp
    ring
  simp_rw [prod_const, card_range, one_pow] at h2
  have h3 := (isBigO_mul_sub hu h1 h2).const_mul_left (D ^ p)
  refine h3.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hK : (k : ℝ) + C.dualCoxeterNumber ≠ 0 := by positivity
  have hsqrt : √D ^ (2 * p) = D ^ p := by rw [pow_mul, sq_sqrt hD]
  rw [div_pow _ P, div_pow _ (k : ℝ), mul_pow _ √D, hsqrt]
  field_simp
  ring

end FurtherProofs.VerlindeVolume

end
