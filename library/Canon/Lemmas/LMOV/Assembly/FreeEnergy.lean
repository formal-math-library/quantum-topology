/-
The BPS functions through the cumulants of the power-sum coefficients of the coloured invariants.
-/
import Canon.Lemmas.LMOV.Assembly.Moebius
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.LMOV.Cumulant.LogSeries
import Canon.Lemmas.LMOV.Families

/-!
# The free energy in power sums

Write `[n] f` for `LMOV.partitionFunction f n`, the coefficient of the monomial `n` in
`∑_A f_A ∏_α s_(A α)`.  The BPS functions are the transforms of `[n] f / φ n` by the characters,
with `φ n = ∏ (q⁻ᵐ - qᵐ) ^ e` over the parts `m` of `n` with multiplicities `e`.  The coefficient
of `n` in the logarithm of the generating series is `∑ (1/d) ψ_d [n/d] f` over the `d` dividing all
parts, so Möbius inversion gives `[n] f` through the cumulants of the coefficients of the series.

## Main results

* `LMOV.eq_sum_tupleExpansion_mul`: the BPS functions through the characters.
* `LMOV.plethysticSum_eq_sum_divisors`: the coefficients of the logarithm.
* `LMOV.symmetryFactor_mul_partitionFunction_eq`: the Möbius transform of the cumulants.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Finset Homfly SymmetricFunction
open scoped ArithmeticFunction.Moebius

namespace LMOV

/-- The coefficient of `s_A` in `p_t` is `z_t` times that of `p_t` in `s_A`. -/
theorem expansionCoeff_eq_mul_schurCoeff (t : ℕ →₀ ℕ) (A : YoungDiagram) :
    expansionCoeff t A = cycleTypeCentralizer t * schurCoeff A t :=
  expansionCoeff_eq_symmetricCharacter t A

variable {k : ℕ}

/-- The size `m + 1` of the part `p_(m+1)(x^α)`. -/
def partSize (p : Fin k × ℕ) : AQField :=
  (p.2 : AQField) + 1

/-- The product `∏ (q⁻ᵐ - qᵐ) ^ e` over the parts of a monomial. -/
def partsFactor (n : Fin k × ℕ →₀ ℕ) : AQField :=
  n.prod fun p e =>
    (((AQField.q ^ (p.2 + 1))⁻¹ : AQFieldˣ) - (AQField.q : AQField) ^ (p.2 + 1)) ^ e

/-- A product over the parts of a monomial, family by family. -/
theorem prod_curry {M : Type*} [CommMonoid M] (n : Fin k × ℕ →₀ ℕ) (g : ℕ → ℕ → M) :
    ∏ i, (n.curry i).prod g = n.prod fun p e => g p.2 e := by
  simp only [Finsupp.prod]
  rw [prod_finset_product n.support univ (fun i => (n.curry i).support) fun p => by
    simp [Finsupp.curry_apply]]
  simp [Finsupp.curry_apply]

/-- The product of the factors `z_μ` is the symmetry factor. -/
theorem prod_cycleTypeCentralizer_eq (n : Fin k × ℕ →₀ ℕ) :
    (∏ i, (cycleTypeCentralizer (n.curry i) : AQField)) = Cumulant.symmetryFactor partSize n := by
  simp only [cycleTypeCentralizer, Nat.cast_finsuppProd]
  rw [prod_curry n (fun m e => (((m + 1) ^ e * Nat.factorial e : ℕ) : AQField))]
  exact Finsupp.prod_congr fun p _ => by simp [partSize, mul_comm]

/-- The diagonal entries split into the symmetry factor and the powers of `q`. -/
theorem prod_cycleFactor (n : Fin k × ℕ →₀ ℕ) :
    ∏ i, cycleFactor (n.curry i) = Cumulant.symmetryFactor partSize n * partsFactor n := by
  simp only [cycleFactor, prod_mul_distrib, map_natCast, prod_cycleTypeCentralizer_eq, partsFactor]
  rw [prod_curry n (fun m e =>
    (((AQField.q ^ (m + 1))⁻¹ : AQFieldˣ) - (AQField.q : AQField) ^ (m + 1)) ^ e)]

/-- The symmetry factor is not zero. -/
theorem symmetryFactor_partSize_ne_zero (n : Fin k × ℕ →₀ ℕ) :
    Cumulant.symmetryFactor partSize n ≠ 0 := by
  rw [← prod_cycleTypeCentralizer_eq]
  exact prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos _).ne'

/-- The product of the powers of `q` is not zero. -/
theorem partsFactor_ne_zero (n : Fin k × ℕ →₀ ℕ) : partsFactor n ≠ 0 :=
  right_ne_zero_of_mul (prod_cycleFactor n ▸
    prod_ne_zero_iff.2 fun i _ => cycleFactor_ne_zero (n.curry i))

/-- The coefficient of a tuple in a monomial is the symmetry factor times that of the monomial. -/
theorem algebraMap_tupleExpansion (n : Fin k × ℕ →₀ ℕ) (A : Fin k → YoungDiagram) :
    algebraMap ℚ AQField (tupleExpansion n A) =
      Cumulant.symmetryFactor partSize n * algebraMap ℚ AQField (tupleCoeff A n) := by
  simp only [tupleExpansion, tupleCoeff, expansionCoeff_eq_mul_schurCoeff, map_prod, map_mul,
    map_natCast, prod_mul_distrib, prod_cycleTypeCentralizer_eq]

/-- The product of the coefficients `M` of a pair of tuples. -/
theorem prod_transitionCoefficient (A B : Fin k → YoungDiagram) :
    ∏ i, transitionCoefficient (A i) (B i) = ∑ n ∈ monomialsOfSize (fun i => (A i).card),
      algebraMap ℚ AQField (tupleCoeff A n * tupleCoeff B n) *
        (Cumulant.symmetryFactor partSize n * partsFactor n) := by
  simp only [transitionCoefficient_eq]
  rw [prod_univ_sum, monomialsOfSize, sum_image (fun t _ t' _ h => by
    simpa using congrArg (fun f : Fin k × ℕ →₀ ℕ => (f.curry : Fin k → ℕ →₀ ℕ)) h)]
  refine sum_congr rfl fun t _ => ?_
  rw [← prod_cycleFactor]
  simp only [tupleCoeff, Finsupp.curry_uncurry, Finsupp.coe_equivFunOnFinite_symm, map_mul,
    map_prod, prod_mul_distrib]

/-- The power-sum coefficients of `f` are those of the BPS functions times `φ`. -/
theorem partitionFunction_eq_partsFactor_mul {f P : (Fin k → YoungDiagram) → AQField}
    (h : IsBPSFamily f P) {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) :
    partitionFunction f n = partsFactor n * partitionFunction P n := by
  classical
  have hne : ∀ A ∈ tuplesOfSize (familyDegree n), A ≠ fun _ => ⊥ := by
    rintro A hA rfl
    rw [mem_tuplesOfSize] at hA
    refine hn ?_
    rw [← n.uncurry_curry]
    suffices n.curry = 0 by rw [this]; exact Finsupp.ext fun p => by simp [Finsupp.uncurry_apply]
    refine Finsupp.ext fun i => ?_
    have h0 : Finsupp.weight partWeight (n.curry i) = 0 := (hA i).symm
    rw [Finsupp.weight_apply, Finsupp.sum, sum_eq_zero_iff] at h0
    ext m
    by_contra hm
    have := h0 m (Finsupp.mem_support_iff.2 hm)
    simp [partWeight] at this
    exact hm (by simpa using this)
  have hterm : ∀ A ∈ tuplesOfSize (familyDegree n),
      f A * algebraMap ℚ AQField (tupleCoeff A n) =
        ∑ B ∈ tuplesOfSize (familyDegree n), ∑ m ∈ monomialsOfSize (familyDegree n),
          P B * algebraMap ℚ AQField (tupleCoeff B m) * partsFactor m *
            algebraMap ℚ AQField (tupleExpansion m A * tupleCoeff A n) := fun A hA => by
    rw [h.2 A (hne A hA), finsum_transition, funext (mem_tuplesOfSize.1 hA), sum_mul]
    refine sum_congr rfl fun B _ => ?_
    rw [prod_transitionCoefficient, funext (mem_tuplesOfSize.1 hA), mul_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, algebraMap_tupleExpansion]
    ring
  rw [partitionFunction_apply, sum_congr rfl hterm, sum_comm, partitionFunction_apply, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm, sum_eq_single n]
  · rw [← mul_sum, ← map_sum, sum_expansion_mul_schurCoeff, if_pos rfl, map_one]
    ring
  · intro m hm hmn
    rw [← mul_sum, ← map_sum, ← mem_monomialsOfSize.1 hm, sum_expansion_mul_schurCoeff,
      if_neg hmn, map_zero, mul_zero]
  · exact fun h' => absurd (mem_monomialsOfSize.2 rfl) h'

/-- A family is the transform of its power-sum coefficients by the characters. -/
theorem eq_sum_tupleExpansion (P : (Fin k → YoungDiagram) → AQField) (B : Fin k → YoungDiagram) :
    P B = ∑ n ∈ monomialsOfSize (fun i => (B i).card),
      algebraMap ℚ AQField (tupleExpansion n B) * partitionFunction P n := by
  classical
  rw [sum_congr rfl fun n hn => show _ = ∑ A ∈ tuplesOfSize (fun i => (B i).card),
      P A * algebraMap ℚ AQField (tupleCoeff A n * tupleExpansion n B) by
    rw [partitionFunction_apply, mem_monomialsOfSize.1 hn, mul_sum]
    exact sum_congr rfl fun A _ => by rw [map_mul]; ring, sum_comm, sum_eq_single B]
  · rw [← mul_sum, ← map_sum, sum_schurCoeff_mul_expansion, if_pos rfl, map_one, mul_one]
  · intro A hA hAB
    rw [← mul_sum, ← map_sum, ← funext (mem_tuplesOfSize.1 hA), sum_schurCoeff_mul_expansion,
      if_neg hAB, map_zero, mul_zero]
  · simp

/-- The monomials of the sizes of a tuple other than the empty one are not `1`. -/
theorem ne_zero_of_mem_monomialsOfSize {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥)
    {n : Fin k × ℕ →₀ ℕ} (hn : n ∈ monomialsOfSize fun i => (B i).card) : n ≠ 0 := by
  rintro rfl
  exact hB (funext fun i => card_eq_zero_iff.1
    ((congrFun (mem_monomialsOfSize.1 hn) i).symm.trans (congrFun familyDegree_zero i)))

/-- **The BPS functions through the characters.** -/
theorem eq_sum_tupleExpansion_mul {f P : (Fin k → YoungDiagram) → AQField} (h : IsBPSFamily f P)
    {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥) :
    P B = ∑ n ∈ monomialsOfSize (fun i => (B i).card),
      algebraMap ℚ AQField (tupleExpansion n B) * (partitionFunction f n / partsFactor n) := by
  rw [eq_sum_tupleExpansion P B]
  refine sum_congr rfl fun n hn => ?_
  rw [partitionFunction_eq_partsFactor_mul h (ne_zero_of_mem_monomialsOfSize hB hn),
    mul_div_cancel_left₀ _ (partsFactor_ne_zero n)]

/-- The parts of a monomial multiplied by `d`. -/
def scalePart (d : ℕ) (p : Fin k × ℕ) : Fin k × ℕ := (p.1, d * (p.2 + 1) - 1)

/-- The monomial with all parts divided by `d`. -/
def divideParts (d : ℕ) (n : Fin k × ℕ →₀ ℕ) : Fin k × ℕ →₀ ℕ :=
  n.mapDomain fun p => (p.1, (p.2 + 1) / d - 1)

/-- The greatest common divisor of the parts of a monomial. -/
def partsGcd (n : Fin k × ℕ →₀ ℕ) : ℕ := n.support.gcd fun p => p.2 + 1

/-- A part multiplied by `d`. -/
theorem scalePart_snd_add_one {d : ℕ} (hd : 0 < d) (p : Fin k × ℕ) :
    (scalePart d p).2 + 1 = d * (p.2 + 1) :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hd.ne' p.2.succ_ne_zero))

/-- Multiplying the parts is injective. -/
theorem scalePart_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (scalePart (k := k) d) := fun p p' h =>
  Prod.ext (congrArg Prod.fst h :) (Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hd
    (by rw [← scalePart_snd_add_one hd, ← scalePart_snd_add_one hd, h])))

/-- The gcd of the parts of a monomial other than `1` is positive. -/
theorem partsGcd_pos {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) : 0 < partsGcd n := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hn
  exact Nat.pos_of_ne_zero fun h => p.2.succ_ne_zero (gcd_eq_zero_iff.1 h p hp)

/-- A divisor of all parts comes from multiplying them. -/
theorem mapDomain_scalePart_divideParts {d : ℕ} {n : Fin k × ℕ →₀ ℕ} (h : d ∣ partsGcd n) :
    (divideParts d n).mapDomain (scalePart d) = n := by
  rw [divideParts, ← Finsupp.mapDomain_comp]
  refine (Finsupp.mapDomain_congr fun p hp => ?_).trans Finsupp.mapDomain_id
  have hdvd : d ∣ p.2 + 1 := h.trans (Finset.gcd_dvd hp)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd p.2.succ_pos
  have h1 : 0 < (p.2 + 1) / d := Nat.div_pos (Nat.le_of_dvd p.2.succ_pos hdvd) hd
  refine Prod.ext rfl ?_
  simp only [Function.comp_apply, scalePart, id_eq, Nat.sub_add_cancel h1,
    Nat.mul_div_cancel' hdvd]
  omega

/-- The gcd after multiplying the parts. -/
theorem partsGcd_mapDomain_scalePart {d : ℕ} (hd : 0 < d) (n : Fin k × ℕ →₀ ℕ) :
    partsGcd (n.mapDomain (scalePart d)) = d * partsGcd n := by
  classical
  rw [partsGcd, Finsupp.mapDomain_support_of_injective (scalePart_injective hd),
    Finset.gcd_image]
  rw [partsGcd, show ((fun p : Fin k × ℕ => p.2 + 1) ∘ scalePart d) =
    fun p => d * (p.2 + 1) from funext fun p => scalePart_snd_add_one hd p,
    Finset.gcd_mul_left, normalize_eq]

/-- Successive divisions. -/
theorem divideParts_divideParts {a b : ℕ} {n : Fin k × ℕ →₀ ℕ} (ha : a ∣ partsGcd n) :
    divideParts b (divideParts a n) = divideParts (a * b) n := by
  rw [divideParts, divideParts, divideParts, ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun p hp => Prod.ext rfl ?_
  have hdvd : a ∣ p.2 + 1 := ha.trans (Finset.gcd_dvd hp)
  have h1 : 0 < (p.2 + 1) / a := Nat.div_pos (Nat.le_of_dvd p.2.succ_pos hdvd)
    (Nat.pos_of_dvd_of_pos hdvd p.2.succ_pos)
  simp only [Function.comp_apply, Nat.sub_add_cancel h1, Nat.div_div_eq_div_mul]

/-- The gcd after dividing the parts. -/
theorem partsGcd_divideParts {d : ℕ} {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) (h : d ∣ partsGcd n) :
    partsGcd (divideParts d n) = partsGcd n / d := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos h (partsGcd_pos hn)
  conv_rhs => rw [← mapDomain_scalePart_divideParts h, partsGcd_mapDomain_scalePart hd,
    Nat.mul_div_cancel_left _ hd]

/-- The number of parts is the sum of the multiplicities. -/
theorem card_parts_eq_sum (n : Fin k × ℕ →₀ ℕ) :
    (Cumulant.parts n).card = n.sum fun _ e => e := by
  simp [Cumulant.parts, Finset.card_sigma, Finsupp.sum]

/-- The symmetry factor after multiplying the parts. -/
theorem symmetryFactor_mapDomain_scalePart {d : ℕ} (hd : 0 < d) (n : Fin k × ℕ →₀ ℕ) :
    Cumulant.symmetryFactor partSize (n.mapDomain (scalePart d)) =
      (d : AQField) ^ (Cumulant.parts n).card * Cumulant.symmetryFactor partSize n := by
  rw [Cumulant.symmetryFactor, Finsupp.prod_mapDomain_index_inj (scalePart_injective hd),
    card_parts_eq_sum, Finsupp.sum, ← prod_pow_eq_pow_sum, Cumulant.symmetryFactor,
    Finsupp.prod, Finsupp.prod, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [show partSize (scalePart d p) = (d : AQField) * partSize p by
    simp only [partSize, ← Nat.cast_add_one, scalePart_snd_add_one hd, Nat.cast_mul]]
  rw [mul_pow]
  ring

/-- The symmetry factor after dividing the parts. -/
theorem symmetryFactor_eq_pow_mul {d : ℕ} {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0)
    (h : d ∣ partsGcd n) :
    Cumulant.symmetryFactor partSize n =
      (d : AQField) ^ (Cumulant.parts n).card *
        Cumulant.symmetryFactor partSize (divideParts d n) := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos h (partsGcd_pos hn)
  have hs := symmetryFactor_mapDomain_scalePart hd (divideParts d n)
  rw [mapDomain_scalePart_divideParts h] at hs
  rw [hs]
  congr 2
  rw [card_parts_eq_sum, card_parts_eq_sum, divideParts,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

/-- The factor `φ` after dividing the parts. -/
theorem adams_partsFactor_divideParts {d : ℕ} {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0)
    (h : d ∣ partsGcd n) : AQField.adams d (partsFactor (divideParts d n)) = partsFactor n := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos h (partsGcd_pos hn)
  conv_rhs => rw [← mapDomain_scalePart_divideParts h]
  rw [partsFactor, partsFactor, Finsupp.prod_mapDomain_index_inj (scalePart_injective hd),
    map_finsuppProd]
  refine Finsupp.prod_congr fun p _ => ?_
  rw [map_pow, map_sub, scalePart_snd_add_one hd, Units.val_inv_eq_inv_val, map_inv₀,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow,
    AQField.q, QuiverSeries.adams_var hd.ne', pow_mul]

/-- Multiplying the parts in a product of Schur functions. -/
theorem schurProduct_eq_rename {d : ℕ} (A : Fin k → YoungDiagram) :
    schurProduct d A = MvPolynomial.rename (scalePart d) (schurProduct 1 A) := by
  simp only [schurProduct, map_prod, one_mul]
  refine prod_congr rfl fun i _ => ?_
  rw [specializePowerSum_eq_aeval, specializePowerSum_eq_aeval]
  generalize powerSumExpansion (A i) = p
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p m hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.rename_X, Nat.add_sub_cancel,
      scalePart]

/-- The coefficients in the powers `d` are those of the divided monomials. -/
theorem sum_schurProduct_eq {d : ℕ} {n : Fin k × ℕ →₀ ℕ} (hd : d ∣ partsGcd n) (hn : n ≠ 0)
    (g : (Fin k → YoungDiagram) → AQField) :
    ∑ᶠ A : Fin k → YoungDiagram, g A * (schurProduct d A).coeff n =
      partitionFunction g (divideParts d n) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (partsGcd_pos hn)
  refine finsum_congr fun A => congrArg _ ?_
  conv_lhs => rw [schurProduct_eq_rename, ← mapDomain_scalePart_divideParts hd]
  exact MvPolynomial.coeff_rename_mapDomain _ (scalePart_injective hd0) _ _

/-- The powers that do not divide all parts do not contribute. -/
theorem coeff_schurProduct_eq_zero_of_not_dvd {d : ℕ} (hd : 0 < d) {n : Fin k × ℕ →₀ ℕ}
    (h : ¬ d ∣ partsGcd n) (A : Fin k → YoungDiagram) : (schurProduct d A).coeff n = 0 := by
  rw [schurProduct_eq_rename]
  refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ h
  rw [← hu, partsGcd_mapDomain_scalePart hd]
  exact dvd_mul_right _ _

/-- **The coefficients of the logarithm** through those of `f` at the divided monomials. -/
theorem plethysticSum_eq_sum_divisors (f : (Fin k → YoungDiagram) → AQField)
    {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) :
    plethysticSum f n = ∑ d ∈ (partsGcd n).divisors,
      (d : AQField)⁻¹ * AQField.adams d (partitionFunction f (divideParts d n)) := by
  classical
  have hmap : ∀ d : ℕ, d ∣ partsGcd n →
      AQField.adams d (partitionFunction f (divideParts d n)) =
        ∑ᶠ A : Fin k → YoungDiagram, AQField.adams d (f A) * (schurProduct d A).coeff n := by
    intro d hd
    rw [sum_schurProduct_eq hd hn]
    simp only [partitionFunction_apply, map_sum, map_mul,
      show ∀ r : ℚ, AQField.adams d (algebraMap ℚ AQField r) = algebraMap ℚ AQField r from
        fun r => DFunLike.congr_fun (RingHom.ext_rat ((AQField.adams d).comp (algebraMap ℚ AQField))
          (algebraMap ℚ AQField)) r]
  rw [plethysticSum, finsum_eq_sum_of_support_subset _ (s := (partsGcd n).divisors)]
  · refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    simp only [if_neg (Nat.pos_of_mem_divisors hd).ne', mul_assoc]
    rw [← mul_finsum, hmap d hd']
  · intro d hd
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨by_contra fun hdvd => hd (finsum_eq_zero_of_forall_eq_zero fun A => ?_),
      (partsGcd_pos hn).ne'⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · exact if_pos rfl
    · rw [if_neg hd0, coeff_schurProduct_eq_zero_of_not_dvd (Nat.pos_of_ne_zero hd0) hdvd,
        mul_zero]

/-- The power-sum coefficients of `f` by Möbius inversion of the logarithm. -/
theorem partitionFunction_eq_sum_moebius (f : (Fin k → YoungDiagram) → AQField)
    {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) :
    partitionFunction f n = ∑ d ∈ (partsGcd n).divisors,
      (μ d : AQField) *
        ((d : AQField)⁻¹ * AQField.adams d (plethysticSum f (divideParts d n))) := by
  set g := partsGcd n
  have hg0 : 0 < g := partsGcd_pos hn
  -- the values at the monomials with gcd `e`, carried back to `n`
  let F : ℕ → AQField := fun e =>
    ((g / e : ℕ) : AQField)⁻¹ * AQField.adams (g / e) (partitionFunction f (divideParts (g / e) n))
  let G : ℕ → AQField := fun e =>
    ((g / e : ℕ) : AQField)⁻¹ * AQField.adams (g / e) (plethysticSum f (divideParts (g / e) n))
  have hsum : ∀ e > 0, e ∈ {e | e ∣ g} → ∑ i ∈ e.divisors, F i = G e := by
    intro e he (heg : e ∣ g)
    have hc : g / e ∣ g := Nat.div_dvd_of_dvd heg
    have hc0 : 0 < g / e := Nat.pos_of_dvd_of_pos hc hg0
    have hne : divideParts (g / e) n ≠ 0 := fun h => hn (by
      rw [← mapDomain_scalePart_divideParts hc, h, Finsupp.mapDomain_zero])
    simp only [G]
    rw [plethysticSum_eq_sum_divisors f hne, map_sum, mul_sum, partsGcd_divideParts hn hc,
      Nat.div_div_self heg hg0.ne', ← Nat.sum_div_divisors e]
    refine sum_congr rfl fun i hi => ?_
    have hie : i ∣ e := Nat.dvd_of_mem_divisors hi
    have hi0 : 0 < i := Nat.pos_of_mem_divisors hi
    have hci : g / e * i ∣ g := by
      conv_rhs => rw [← Nat.div_mul_cancel heg]
      exact Nat.mul_dvd_mul_left _ hie
    have hdiv : g / (e / i) = g / e * i :=
      Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd he hie) hi0) (by
        rw [mul_assoc, Nat.mul_div_cancel' hie, Nat.div_mul_cancel heg])
    simp only [F, hdiv]
    rw [map_mul, map_inv₀, map_natCast, Assembly.adams_adams hc0 hi0,
      divideParts_divideParts hc, Nat.cast_mul, mul_inv]
    ring
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on {e | e ∣ g}
    fun a b hab (hb : b ∣ g) => hab.trans hb).1 hsum g hg0 dvd_rfl
  rw [show F g = partitionFunction f n by
    simp [F, Nat.div_self hg0, QuiverSeries.adams_one, divideParts, ← Function.id_def]] at key
  rw [← key, Nat.sum_divisorsAntidiagonal fun a b => (μ a : AQField) * G b]
  refine sum_congr rfl fun d hd => ?_
  simp only [G, Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hg0.ne']

/-- **The power-sum coefficients of `f` through the cumulants** of those of the generating
series. -/
theorem symmetryFactor_mul_partitionFunction_eq {W f : (Fin k → YoungDiagram) → AQField}
    (hWf : IsFreeEnergyFamily W f) {n : Fin k × ℕ →₀ ℕ} (hn : n ≠ 0) :
    Cumulant.symmetryFactor partSize n * partitionFunction f n =
      ∑ d ∈ (partsGcd n).divisors,
        (μ d : AQField) * (d : AQField) ^ ((Cumulant.parts n).card - 1) *
          AQField.adams d (Cumulant.cumulant
            (fun S => Cumulant.symmetryFactor partSize (Cumulant.exponentOf Sigma.fst S) *
              partitionFunction W (Cumulant.exponentOf Sigma.fst S))
            (Cumulant.parts (divideParts d n))) := by
  classical
  rw [partitionFunction_eq_sum_moebius f hn, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hdg := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : AQField) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hd).ne'
  have hne : divideParts d n ≠ 0 := fun h => hn (by
    rw [← mapDomain_scalePart_divideParts hdg, h, Finsupp.mapDomain_zero])
  have hcard : (Cumulant.parts n).card = ((Cumulant.parts n).card - 1) + 1 :=
    (Nat.sub_add_cancel (Cumulant.parts_nonempty hn).card_pos).symm
  have hcum := Cumulant.cumulant_symmetryFactor_mul_coeff_exp (partSize (k := k)) Sigma.fst
    (constantCoeff_plethysticSum hWf.1) (Cumulant.parts_nonempty hne)
  rw [← hWf.2, Cumulant.exponentOf_fst_parts] at hcum
  change Cumulant.cumulant
    (fun S => Cumulant.symmetryFactor partSize (Cumulant.exponentOf Sigma.fst S) *
      partitionFunction W (Cumulant.exponentOf Sigma.fst S))
    (Cumulant.parts (divideParts d n)) = _ at hcum
  rw [hcum, map_mul, symmetryFactor_eq_pow_mul hn hdg, hcard, pow_succ, Nat.add_sub_cancel,
    show AQField.adams d (Cumulant.symmetryFactor partSize (divideParts d n)) =
      Cumulant.symmetryFactor partSize (divideParts d n) by
      rw [← prod_cycleTypeCentralizer_eq, map_prod]
      exact prod_congr rfl fun i _ => map_natCast _ _]
  field_simp
  rfl

end LMOV
