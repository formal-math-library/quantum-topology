/-
The symmetries and the denominators of the BPS functions from those of the moments.
-/
import Canon.Lemmas.LMOV.Assembly.IntegralValues
import Canon.Lemmas.LMOV.Assembly.Regularity

/-!
# The symmetries and the denominators of the BPS functions

If the power-sum coefficient of `W` at a monomial of total size `E` with `l` parts has the sign
`(-1) ^ E` under `q ↦ -q` and `(-1) ^ (E - l)` under `q ↦ -q⁻¹`, and becomes an element of
`intDenomRing` after multiplication by the symmetry factor, then `z² P_B` is fixed by `q ↦ -q`
and by `q ↦ q⁻¹`, and a positive multiple of it is in that ring.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.map_bps_mul_sq`: the two symmetries;
* `LMOV.Assembly.exists_natCast_mul_bps_mem`: the denominators;
* `LMOV.Assembly.mem_intDenomRing_of_forall_primeRing`: no denominator is a prime number.
-/

noncomputable section

open Finset Homfly MvPolynomial
open scoped ArithmeticFunction.Moebius

namespace LMOV.Assembly

/-! ### The automorphisms and the operations -/

/-- Two endomorphisms of `ℚ(a, q)` that agree on `a` and `q` are equal. -/
theorem ringHom_ext_var {φ ψ : AQField →+* AQField}
    (ha : φ (AQField.a : AQField) = ψ (AQField.a : AQField))
    (hq : φ (AQField.q : AQField) = ψ (AQField.q : AQField)) : φ = ψ := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
    (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_)
  · exact DFunLike.congr_fun (RingHom.ext_rat
      ((φ.comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)).comp C)
      ((ψ.comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)).comp C)) c
  · fin_cases i
    · exact ha
    · exact hq

/-- The operation `adams d` on `a` and `q`. -/
theorem adams_a_q {d : ℕ} (hd : d ≠ 0) :
    AQField.adams d (AQField.a : AQField) = (AQField.a : AQField) ^ d ∧
      AQField.adams d (AQField.q : AQField) = (AQField.q : AQField) ^ d :=
  ⟨QuiverSeries.adams_var hd 0, QuiverSeries.adams_var hd 1⟩

variable {σ τ : AQField →+* AQField}

/-- The substitution `q ↦ q⁻¹` commutes with the operations. -/
theorem inv_adams (ha : σ (AQField.a : AQField) = AQField.a)
    (hq : σ (AQField.q : AQField) = (AQField.q : AQField)⁻¹) {d : ℕ} (hd : d ≠ 0) :
    σ.comp (AQField.adams d) = (AQField.adams d).comp σ := by
  refine ringHom_ext_var ?_ ?_ <;> simp [adams_a_q hd, ha, hq]

/-- The substitution `q ↦ -q` commutes with the odd operations and fixes the even ones. -/
theorem neg_adams (ha : τ (AQField.a : AQField) = AQField.a)
    (hq : τ (AQField.q : AQField) = -(AQField.q : AQField)) {d : ℕ} (hd : d ≠ 0) :
    τ.comp (AQField.adams d) =
      if Odd d then (AQField.adams d).comp τ else AQField.adams d := by
  split_ifs with h
  · refine ringHom_ext_var ?_ ?_ <;> simp [adams_a_q hd, ha, hq, h.neg_pow]
  · refine ringHom_ext_var ?_ ?_ <;>
      simp [adams_a_q hd, ha, hq, (Nat.not_odd_iff_even.1 h).neg_pow]

variable {k : ℕ}

/-! ### Monomials -/

/-- The symmetry factor is a natural number. -/
theorem symmetryFactor_eq_natCast (n : Fin k × ℕ →₀ ℕ) :
    Cumulant.symmetryFactor partSize n =
      ((∏ i, SymmetricFunction.cycleTypeCentralizer (n.curry i) : ℕ) : AQField) := by
  rw [Nat.cast_prod, prod_cycleTypeCentralizer_eq]

/-- A weighted number of parts as a sum over the parts. -/
theorem sum_exponentOf_fst (w : Fin k × ℕ → ℕ) (S : Finset (Σ _ : Fin k × ℕ, ℕ)) :
    ((Cumulant.exponentOf Sigma.fst S).sum fun p e => e * w p) = ∑ x ∈ S, w x.1 := by
  classical
  rw [Cumulant.exponentOf, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  simp

/-- The total size after division of the parts. -/
theorem sum_mul_size_divideParts {d : ℕ} {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0)
    (h : d ∣ partsGcd n) :
    (n.sum fun p e => e * (p.2 + 1)) =
      d * (divideParts d n).sum fun p e => e * (p.2 + 1) := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos h (partsGcd_pos hn)
  conv_lhs => rw [← mapDomain_scalePart_divideParts h]
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [scalePart_snd_add_one hd]
  ring

/-- The sign of a cumulant of the moments under an endomorphism that signs the coefficients. -/
theorem map_cumulant_moments {W : (Fin k → YoungDiagram) → AQField} {φ : AQField →+* AQField}
    (w : Fin k × ℕ → ℕ)
    (hφ : ∀ m, φ (partitionFunction W m) =
      (-1) ^ (m.sum fun p e => e * w p) * partitionFunction W m)
    (n : Fin k × ℕ →₀ ℕ) :
    φ (partsCumulant W n) = (-1) ^ (n.sum fun p e => e * w p) * partsCumulant W n := by
  unfold partsCumulant
  classical
  conv_rhs => rw [← Cumulant.exponentOf_fst_parts n, sum_exponentOf_fst,
    Cumulant.exponentOf_fst_parts, ← prod_pow_eq_pow_sum, ← Cumulant.cumulant_prod_mul]
  rw [Cumulant.map_cumulant]
  refine Cumulant.cumulant_congr fun B _ _ => ?_
  rw [map_mul, symmetryFactor_eq_natCast, map_natCast, hφ, sum_exponentOf_fst,
    prod_pow_eq_pow_sum]
  ring

/-- The factor `φ` changes by the sign of the number of parts under `q ↦ q⁻¹`. -/
theorem inv_partsFactor (hq : σ (AQField.q : AQField) = (AQField.q : AQField)⁻¹)
    (n : Fin k × ℕ →₀ ℕ) :
    σ (partsFactor n) = (-1) ^ (Cumulant.parts n).card * partsFactor n := by
  rw [card_parts_eq_sum, partsFactor, map_finsuppProd, Finsupp.sum, ← prod_pow_eq_pow_sum,
    Finsupp.prod, Finsupp.prod, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_pow, map_sub, map_inv₀, hq,
    inv_pow, inv_inv, ← mul_pow]
  ring

/-- The factor `φ` changes by the sign of the total size under `q ↦ -q`. -/
theorem neg_partsFactor (hq : τ (AQField.q : AQField) = -(AQField.q : AQField))
    (n : Fin k × ℕ →₀ ℕ) :
    τ (partsFactor n) = (-1) ^ (n.sum fun p e => e * (p.2 + 1)) * partsFactor n := by
  rw [partsFactor, map_finsuppProd, Finsupp.sum, ← prod_pow_eq_pow_sum,
    Finsupp.prod, Finsupp.prod, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_pow, map_sub, map_inv₀, hq,
    mul_comm _ (p.2 + 1), pow_mul, ← mul_pow]
  congr 1
  rcases Nat.even_or_odd (p.2 + 1) with h | h
  · rw [h.neg_pow, h.neg_one_pow, one_mul]
  · rw [h.neg_pow, h.neg_one_pow, inv_neg]
    ring

/-! ### The two symmetries -/

/-- A quotient of two elements of the same sign is fixed. -/
theorem map_div_of_sign (φ : AQField →+* AQField) {x y : AQField} {m : ℕ}
    (hx : φ x = (-1) ^ m * x) (hy : φ y = (-1) ^ m * y) : φ (x / y) = x / y := by
  rw [map_div₀, hx, hy, mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))]

/-- An endomorphism that signs the coefficients of `f` as it signs `φ` fixes `P`. -/
theorem map_bps_eq {f P : (Fin k → YoungDiagram) → AQField} (hfP : IsBPSFamily f P)
    (φ : AQField →+* AQField) (e : (Fin k × ℕ →₀ ℕ) → ℕ)
    (hf : ∀ n, n ≠ 0 → φ (partitionFunction f n) = (-1) ^ e n * partitionFunction f n)
    (hparts : ∀ n, φ (partsFactor n) = (-1) ^ e n * partsFactor n)
    {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥) : φ (P B) = P B := by
  rw [eq_sum_tupleExpansion_mul hfP hB, map_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [map_mul, Criterion.map_algebraMap_rat, map_div_of_sign φ
    (hf n (ne_zero_of_mem_monomialsOfSize hB hn)) (hparts n)]

variable {W f P : (Fin k → YoungDiagram) → AQField}

/-- A sign of the cumulants that passes to the multiples of the monomials is one of `f`. -/
theorem map_partitionFunction_eq (hWf : IsFreeEnergyFamily W f) (φ : AQField →+* AQField)
    {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) {m : ℕ}
    (h : ∀ d ∈ (partsGcd n).divisors,
      φ (AQField.adams d (partsCumulant W (divideParts d n))) =
        (-1) ^ m * AQField.adams d (partsCumulant W (divideParts d n))) :
    φ (partitionFunction f n) = (-1) ^ m * partitionFunction f n := by
  refine mul_left_cancel₀ (symmetryFactor_partSize_ne_zero n) ?_
  rw [show Cumulant.symmetryFactor partSize n * φ (partitionFunction f n) =
    φ (Cumulant.symmetryFactor partSize n * partitionFunction f n) by
      rw [map_mul, symmetryFactor_eq_natCast, map_natCast],
    mul_left_comm, symmetryFactor_mul_partitionFunction_eq hWf hn, map_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [map_mul, map_mul, map_intCast, map_pow, map_natCast, ← partsCumulant, h d hd]
  ring

/-- **The symmetries of the BPS functions.**  Here `σ` is `q ↦ -q⁻¹` and `τ` is `q ↦ -q`. -/
theorem map_bps_mul_sq (hWf : IsFreeEnergyFamily W f) (hfP : IsBPSFamily f P)
    (hσa : σ (AQField.a : AQField) = AQField.a)
    (hσq : σ (AQField.q : AQField) = -((AQField.q⁻¹ : AQFieldˣ) : AQField))
    (hτa : τ (AQField.a : AQField) = AQField.a)
    (hτq : τ (AQField.q : AQField) = -(AQField.q : AQField))
    (hσ : ∀ m, σ (partitionFunction W m) =
      (-1) ^ (m.sum fun p e => e * p.2) * partitionFunction W m)
    (hτ : ∀ m, τ (partitionFunction W m) =
      (-1) ^ (m.sum fun p e => e * (p.2 + 1)) * partitionFunction W m)
    {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥) :
    τ (P B * genusVariable ^ 2) = P B * genusVariable ^ 2 ∧
      σ.comp τ (P B * genusVariable ^ 2) = P B * genusVariable ^ 2 := by
  have hia : σ.comp τ (AQField.a : AQField) = AQField.a := by simp [hτa, hσa]
  have hiq : σ.comp τ (AQField.q : AQField) = (AQField.q : AQField)⁻¹ := by simp [hτq, hσq]
  have hι : ∀ m, σ.comp τ (partitionFunction W m) =
      (-1) ^ (m.sum fun p e => e * 1) * partitionFunction W m := fun m => by
    rw [RingHom.comp_apply, hτ, map_mul, map_pow, map_neg, map_one, hσ, ← mul_assoc, ← pow_add]
    congr 1
    rw [show (m.sum fun p e => e * (p.2 + 1)) + (m.sum fun p e => e * p.2) =
        2 * (m.sum fun p e => e * p.2) + m.sum fun p e => e * 1 by
      simp only [Finsupp.sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  constructor
  · rw [map_mul, map_bps_eq hfP τ _ (fun n hn => map_partitionFunction_eq hWf τ hn fun d hd => ?_)
      (neg_partsFactor hτq) hB, map_pow, genusVariable, map_sub, Units.val_inv_eq_inv_val,
      map_inv₀, hτq, inv_neg]
    · ring
    have hdg := Nat.dvd_of_mem_divisors hd
    rw [sum_mul_size_divideParts hn hdg, ← RingHom.comp_apply τ,
      neg_adams hτa hτq (Nat.pos_of_mem_divisors hd).ne']
    split_ifs with h
    · rw [RingHom.comp_apply, map_cumulant_moments _ hτ, map_mul, map_pow, map_neg, map_one,
        pow_mul, h.neg_one_pow]
    · rw [pow_mul, (Nat.not_odd_iff_even.1 h).neg_one_pow, one_pow, one_mul]
  · rw [map_mul, map_bps_eq hfP (σ.comp τ) _ (fun n hn => map_partitionFunction_eq hWf (σ.comp τ)
      hn fun d hd => ?_) (inv_partsFactor hiq) hB, map_pow, genusVariable, map_sub,
      Units.val_inv_eq_inv_val, map_inv₀, hiq, inv_inv]
    · ring
    rw [← RingHom.comp_apply, inv_adams hia hiq (Nat.pos_of_mem_divisors hd).ne',
      RingHom.comp_apply, map_cumulant_moments _ hι, map_mul, map_pow, map_neg, map_one,
      ← card_parts_divideParts d, card_parts_eq_sum]
    simp

/-! ### Denominators -/

/-- The ring is stable under the operations. -/
theorem adams_mem_intDenomRing {d : ℕ} (hd : 0 < d) {g : AQField} (hg : g ∈ intDenomRing) :
    AQField.adams d g ∈ intDenomRing := by
  obtain ⟨S, p, x, hS, hp, h⟩ := hasCyclotomicDenominators_iff.1 hg
  obtain ⟨p₀, rfl⟩ := hp
  refine hasCyclotomicDenominators_iff.2 ⟨S.map (d * ·), expand d (map (Int.castRingHom ℚ) p₀),
    (d : ℤ) • x, fun m hm => ?_, ⟨expand d p₀, map_expand ..⟩, ?_⟩
  · obtain ⟨m', hm', rfl⟩ := Multiset.mem_map.1 hm
    exact Nat.mul_pos hd (hS m' hm')
  have hden : Criterion.denom (S.map (d * ·)) = expand d (Criterion.denom S) := by
    rw [Criterion.denom, Criterion.denom, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun m _ => ?_)
    simp [pow_mul]
  rw [hden, ← adams_algebraMap hd, ← adams_algebraMap hd, ← map_mul, h, map_mul, Criterion.mono,
    Criterion.mono, QuiverSeries.adams_monomial hd.ne']
  congr 1
  rw [← Units.val_pow_eq_pow_val, mul_pow]
  simp only [← zpow_natCast, ← zpow_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_comm (d : ℤ)]

/-- The cumulants of moments in the ring are in it. -/
theorem cumulant_mem {ι : Type*} [DecidableEq ι] {V : Finset ι → AQField}
    (hV : ∀ S, V S ∈ intDenomRing) (S : Finset ι) :
    Cumulant.cumulant V S ∈ intDenomRing :=
  sum_mem fun _ _ => mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _))
    (prod_mem fun B _ => hV B)

/-- The inverse of the factor `φ` is in the ring. -/
theorem inv_partsFactor_mem (n : Fin k × ℕ →₀ ℕ) : (partsFactor n)⁻¹ ∈ intDenomRing := by
  rw [partsFactor, Finsupp.prod, ← prod_inv_distrib]
  refine prod_mem fun p _ => ?_
  rw [← inv_pow, show ((((AQField.q ^ (p.2 + 1))⁻¹ : AQFieldˣ) : AQField) -
      (AQField.q : AQField) ^ (p.2 + 1)) = -Congruence.skeinE AQField.q (p.2 + 1) by
    simp [Congruence.skeinE], inv_neg]
  exact pow_mem (neg_mem (inv_skeinE_mem p.2.succ_pos)) _

/-- **The denominators of the BPS functions.** -/
theorem exists_natCast_mul_bps_mem (hWf : IsFreeEnergyFamily W f) (hfP : IsBPSFamily f P)
    (hW : ∀ m, Cumulant.symmetryFactor partSize m * partitionFunction W m ∈ intDenomRing)
    {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥) :
    ∃ b : ℕ, 0 < b ∧ (b : AQField) * (P B * genusVariable ^ 2) ∈ intDenomRing := by
  rw [eq_sum_tupleExpansion_mul hfP hB, sum_mul]
  refine sum_induction _ (fun x => ∃ b : ℕ, 0 < b ∧ (b : AQField) * x ∈ intDenomRing) ?_
    ⟨1, one_pos, by simp⟩ fun n hn => ?_
  · rintro x y ⟨b, hb, hx⟩ ⟨c, hc, hy⟩
    refine ⟨b * c, Nat.mul_pos hb hc, ?_⟩
    rw [Nat.cast_mul, mul_add, show (b : AQField) * c * x = c * (b * x) by ring, mul_assoc]
    exact add_mem (mul_mem (natCast_mem _ _) hx) (mul_mem (natCast_mem _ _) hy)
  set r := tupleExpansion n B
  refine ⟨r.den * ∏ i, SymmetricFunction.cycleTypeCentralizer (n.curry i),
    Nat.mul_pos r.pos (prod_pos fun i _ => SymmetricFunction.cycleTypeCentralizer_pos _), ?_⟩
  have hr : (r.den : AQField) * algebraMap ℚ AQField r = (r.num : AQField) := by
    rw [← map_natCast (algebraMap ℚ AQField), ← map_mul, Rat.den_mul_eq_num, map_intCast]
  rw [Nat.cast_mul, ← symmetryFactor_eq_natCast, show (r.den : AQField) *
      Cumulant.symmetryFactor partSize n * (algebraMap ℚ AQField r *
        (partitionFunction f n / partsFactor n) * genusVariable ^ 2) =
      (r.num : AQField) * (Cumulant.symmetryFactor partSize n * partitionFunction f n) *
        (partsFactor n)⁻¹ * genusVariable ^ 2 by rw [← hr]; ring,
    symmetryFactor_mul_partitionFunction_eq hWf (ne_zero_of_mem_monomialsOfSize hB hn)]
  refine mul_mem (mul_mem (mul_mem (intCast_mem _ _) (sum_mem fun d hd => ?_))
    (inv_partsFactor_mem n)) (pow_mem ?_ 2)
  · exact mul_mem (mul_mem (intCast_mem _ _) (pow_mem (natCast_mem _ _) _))
      (adams_mem_intDenomRing (Nat.pos_of_mem_divisors hd) (cumulant_mem (fun S => hW _) _))
  · exact sub_mem (by simpa [Criterion.mono] using mono_mem (0, 1))
      (by simpa [Criterion.mono] using mono_mem (0, -1))

/-- A multiple of an element by a prime number. -/
theorem mem_intDenomRing_of_prime_mul {l : ℕ} [hl : Fact l.Prime] {y : AQField}
    (h : (l : AQField) * y ∈ intDenomRing) (hy : y ∈ primeRing l) : y ∈ intDenomRing := by
  obtain ⟨S, p, x, hS, ⟨p₀, rfl⟩, h⟩ := hasCyclotomicDenominators_iff.1 h
  obtain ⟨-, ⟨r, rfl⟩, hr⟩ := exists_mono_mul_toAQ (x := x) (y := x ⊓ 0) inf_le_left
  obtain ⟨-, ⟨M, rfl⟩, hM⟩ :=
    exists_mono_mul_toAQ (x := -(x ⊓ 0)) (y := 0)
      ⟨neg_nonneg.2 inf_le_right, neg_nonneg.2 inf_le_right⟩
  obtain ⟨D, hD⟩ := denom_mem_intPolys S
  obtain ⟨p', d, hd, hy⟩ := hy
  rw [Criterion.mono_zero, one_mul] at hM
  have hx : Criterion.mono (-(x ⊓ 0)) * Criterion.mono (x ⊓ 0) = 1 := by
    rw [← Criterion.mono_add, neg_add_cancel, Criterion.mono_zero]
  have hmain : intMap M * ((l : AQField) * y) * intMap D = intMap (r * p₀) := by
    rw [show intMap D = Criterion.toAQ (Criterion.denom S) from congrArg Criterion.toAQ hD,
      mul_assoc, h, hr,
      map_mul, show intMap M = _ from hM.symm]
    simp only [intMap, RingHom.comp_apply]
    linear_combination (Criterion.toAQ (map (Int.castRingHom ℚ) r) *
      Criterion.toAQ (map (Int.castRingHom ℚ) p₀)) * hx
  obtain ⟨u, hu⟩ : C (l : ℤ) ∣ r * p₀ := by
    refine ((prime_C_natCast hl.out).dvd_or_dvd ⟨M * p' * D, intMap_injective ?_⟩).resolve_right hd
    rw [map_mul _ (r * p₀) d, ← hmain, map_mul, map_mul, map_mul, ← hy,
      show intMap (C (l : ℤ)) = (l : AQField) by rw [map_natCast, map_natCast]]
    ring
  have hlne : (l : AQField) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  refine hasCyclotomicDenominators_iff.2
    ⟨S, map (Int.castRingHom ℚ) u, x ⊓ 0, hS, ⟨u, rfl⟩, mul_left_cancel₀ hlne ?_⟩
  rw [hu, map_mul, show intMap (C (l : ℤ)) = (l : AQField) by rw [map_natCast, map_natCast],
    show intMap D = Criterion.toAQ (Criterion.denom S) from congrArg Criterion.toAQ hD,
    show intMap M = _ from hM.symm] at hmain
  rw [show (l : AQField) * (y * Criterion.toAQ (Criterion.denom S)) = Criterion.mono (x ⊓ 0) *
      (Criterion.mono (-(x ⊓ 0)) * ((l : AQField) * y) * Criterion.toAQ (Criterion.denom S)) by
    linear_combination (-(l : AQField) * y * Criterion.toAQ (Criterion.denom S)) * hx, hmain]
  simp only [intMap, RingHom.comp_apply]
  ring

/-- **An element with cyclotomic denominators in every valuation ring of a prime number has an
integral numerator.** -/
theorem mem_intDenomRing_of_forall_primeRing {g : AQField}
    (h : ∃ b : ℕ, 0 < b ∧ (b : AQField) * g ∈ intDenomRing)
    (hg : ∀ (l : ℕ) [Fact l.Prime], g ∈ primeRing l) : g ∈ intDenomRing := by
  obtain ⟨b, hb, h⟩ := h
  induction b using induction_on_primes generalizing g with
  | zero => exact absurd hb (lt_irrefl 0)
  | one => simpa using h
  | prime_mul l a hl ih =>
    have : Fact l.Prime := ⟨hl⟩
    rw [Nat.cast_mul, mul_assoc] at h
    exact ih hg (Nat.pos_of_mul_pos_left hb)
      (mem_intDenomRing_of_prime_mul h (mul_mem (natCast_mem _ _) (hg l)))

end LMOV.Assembly
