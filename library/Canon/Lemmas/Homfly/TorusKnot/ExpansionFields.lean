/-
The unstable terms, the symmetries and the insertion identity of the expansion coefficients.
-/
import Canon.Lemmas.Homfly.TorusKnot.ExpansionCoefficient
import Canon.Lemmas.Homfly.TorusKnot.Junction
import Canon.Lemmas.Homfly.TorusKnot.LogCumulant
import Canon.Lemmas.Homfly.TorusKnot.Weight

/-!
# Properties of the expansion coefficients

The connected insertion is the sum over splittings of the products of two extended cumulants,
over all exponents, plus the cumulants with one more exponent.  The powers of the coupling of
evaluated cumulants increase in steps of `2`, so the coefficient of a product is the sum over the
genera, and the insertion identity of the cumulants becomes that of the coefficients.

## Main results

* `Homfly.TorusKnot.expansionCoeff_one_point`, `Homfly.TorusKnot.expansionCoeff_one_point_nonpos`,
  `Homfly.TorusKnot.expansionCoeff_two_point_nonpos`,
  `Homfly.TorusKnot.expansionCoeff_stable_nonpos`: the unstable terms and the supports.
* `Homfly.TorusKnot.expansionCoeff_perm`, `Homfly.TorusKnot.expansionCoeff_swap`: symmetry.
* `Homfly.TorusKnot.insertionCoeff_insertion`: the insertion identity.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction TopologicalRecursion Finset

variable {f : ℂ}

/-! ### Powers of the coupling -/

/-- The coefficient of a product of series with powers in steps of `2`. -/
theorem HasPowersFrom.coeff_mul_antidiagonal {R : Type*} [CommRing R] {d e : ℤ}
    {c c' : LaurentSeries R}
    (hc : HasPowersFrom d c) (hc' : HasPowersFrom e c') (g : ℕ) :
    (c * c').coeff (d + e + 2 * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal g,
      c.coeff (d + 2 * x.1) * c'.coeff (e + 2 * x.2) := by
  rw [HahnSeries.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => (d + 2 * (x.1 : ℤ), e + 2 * (x.2 : ℤ)))
    (fun x hx h => ?_) (fun x _ _ y _ _ hxy => ?_) (fun y hy h => ?_) fun _ _ _ => rfl
  · rw [Finset.mem_antidiagonal]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, by omega⟩
  · simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨k, hk⟩ := hc y.1 (left_ne_zero_of_mul h)
    obtain ⟨k', hk'⟩ := hc' y.2 (right_ne_zero_of_mul h)
    have := (Finset.mem_antidiagonal.1 hy).2.2
    exact ⟨(k, k'), Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega),
      by rw [← hk, ← hk']; exact h, by simp [← hk, ← hk']⟩

/-- The empty sum of exponents. -/
@[simp]
theorem exponentSum_nil : exponentSum [] = 0 := rfl

/-- One more exponent. -/
@[simp]
theorem exponentSum_cons (k : ℕ+) (K : List ℕ+) :
    exponentSum (k :: K) = ((k : ℕ) : ℤ) + exponentSum K := by
  simp [exponentSum]

/-- The sum of exponents does not depend on their order. -/
theorem exponentSum_perm {K K' : List ℕ+} (h : K.Perm K') : exponentSum K = exponentSum K' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y L => simp [add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The exponents of two sides of a splitting. -/
theorem exponentSum_of_mem_splits {K : List ℕ+} {S : List ℕ+ × List ℕ+} (hS : S ∈ splits K) :
    exponentSum S.1 + exponentSum S.2 = exponentSum K := by
  induction K generalizing S with
  | nil => simp [splits] at hS; simp [hS]
  | cons k K ih =>
    simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hS
    obtain ⟨T, hT, rfl | rfl⟩ := hS <;>
    · simp only [exponentSum_cons]
      linarith [ih hT]

/-- A sum of positive exponents is not negative. -/
theorem exponentSum_nonneg : ∀ K : List ℕ+, 0 ≤ exponentSum K
  | [] => le_rfl
  | k :: K => by
    rw [exponentSum_cons]
    have := exponentSum_nonneg K
    positivity

/-- The cumulants at positive exponents are cumulants of framed products. -/
theorem cumulant_gPos (f : ℂ) (x : ℕ+) (K : List ℕ+) :
    cumulant (gPos f) x K = cumulant (framedProduct f) (x : ℤ) (toInts K) :=
  (cumulant_map (fun k : ℕ+ => (k : ℤ)) (framedProduct f) (framedProduct_nil f) x K).symm

/-- The powers of an evaluated cumulant. -/
theorem hasPowersFrom_evalScaled_cumulant (f : ℂ) (l : ℂˣ) (lam : ℂ) (x : ℕ+) (K : List ℕ+) :
    HasPowersFrom ((K.length : ℤ) - 1) (evalScaled l lam (cumulant (gPos f) x K)) := by
  have h := hasPowersFrom_evalScaled l lam (hasWeight_cumulant f (x : ℤ) (toInts K))
  rwa [toInts, List.length_map, ← toInts, ← cumulant_gPos] at h

/-- The weight of one exponent as a series. -/
theorem hasPowersFrom_negWeight (m : ℤ) (A : List ℕ+) :
    HasPowersFrom ((A.length : ℤ) - 1) (negWeight m A) := by
  rcases A with _ | ⟨k, _ | ⟨x, A⟩⟩
  · exact .zero
  · simp only [negWeight, List.length_cons, List.length_nil]
    split_ifs
    · simpa using HasPowersFrom.C ((k : ℕ) : ℂ)
    · exact .zero
  · exact .zero

/-- The evaluation of a constant. -/
theorem evalScaled_C (l : ℂˣ) (lam : ℂ) (c : LaurentSeries ℂ) :
    evalScaled l lam (MvPolynomial.C c) = c :=
  MvPolynomial.eval_C c

/-- The powers of an evaluated extended cumulant. -/
theorem hasPowersFrom_evalScaled_fullCumulant (f : ℂ) (l : ℂˣ) (lam : ℂ) (m : ℤ) (K : List ℕ+) :
    HasPowersFrom ((K.length : ℤ) - 1) (evalScaled l lam (fullCumulant f m K)) := by
  rw [fullCumulant, map_add, evalScaled_C]
  refine .add ?_ (hasPowersFrom_negWeight m K)
  split_ifs
  · exact hasPowersFrom_evalScaled_cumulant f l lam _ K
  · rw [map_zero]
    exact .zero

/-! ### Exponents that are not positive -/

/-- Only the annulus reaches exponents that are not positive. -/
theorem expansionCoeff_eq_of_nonpos (f : ℂ) (l : ℂˣ) (lam : ℂ) (g : ℕ) {m : ℤ} (hm : m ≤ 0)
    (K : List ℕ+) :
    expansionCoeff f l lam g m K =
      (l : ℂ) ^ (m + exponentSum K) * (negWeight m K).coeff (2 * (g : ℤ) - 1 + K.length) := by
  rw [expansionCoeff, genusCoeff, fullCumulant, if_neg (not_lt.2 hm), zero_add, evalScaled_C]

/-- The disc has no other exponents. -/
theorem expansionCoeff_one_point_nonpos (f : ℂ) (l : ℂˣ) (lam : ℂ) {m : ℤ} (hm : m ≤ 0) :
    expansionCoeff f l lam 0 m [] = 0 := by
  rw [expansionCoeff_eq_of_nonpos f l lam 0 hm]
  simp [negWeight]

/-- The singular part of the annulus. -/
theorem expansionCoeff_two_point_nonpos (f : ℂ) (l : ℂˣ) (lam : ℂ) (k : ℕ+) {m : ℤ} (hm : m ≤ 0) :
    expansionCoeff f l lam 0 m [k] = if m = -((k : ℕ) : ℤ) then ((k : ℕ) : ℂ) else 0 := by
  rw [expansionCoeff_eq_of_nonpos f l lam 0 hm]
  simp only [negWeight]
  split_ifs with h
  · simp [h, HahnSeries.C_apply, -map_natCast]
  · simp

/-- Stable coefficients have positive exponents. -/
theorem expansionCoeff_stable_nonpos (f : ℂ) (l : ℂˣ) (lam : ℂ) (g : ℕ) (K : List ℕ+)
    (hs : 2 ≤ 2 * g + K.length) {m : ℤ} (hm : m ≤ 0) : expansionCoeff f l lam g m K = 0 := by
  rw [expansionCoeff_eq_of_nonpos f l lam g hm]
  refine mul_eq_zero_of_right _ ?_
  rcases K with _ | ⟨k, _ | ⟨x, K⟩⟩
  · simp [negWeight]
  · simp only [List.length_cons, List.length_nil] at hs ⊢
    simp only [negWeight]
    split_ifs
    · exact HahnSeries.coeff_single_of_ne (by push_cast; omega)
    · rfl
  · simp [negWeight]

/-! ### Symmetry -/

/-- The exponents in `K` are unordered. -/
theorem expansionCoeff_perm (hf : f ≠ 0) (l : ℂˣ) (lam : ℂ) (g : ℕ) (m : ℤ) {K K' : List ℕ+}
    (h : K.Perm K') : expansionCoeff f l lam g m K = expansionCoeff f l lam g m K' := by
  have hneg : negWeight m K = negWeight m K' := by
    rcases K with _ | ⟨k, _ | ⟨x, A⟩⟩
    · rw [List.nil_perm.1 h]
    · rw [List.singleton_perm.1 h]
    · have := h.length_eq
      rcases K' with _ | ⟨k', _ | ⟨x', A'⟩⟩
      · simp at this
      · simp at this
      · rfl
  rw [expansionCoeff, expansionCoeff, genusCoeff, genusCoeff, exponentSum_perm h,
    h.length_eq, fullCumulant, fullCumulant, hneg,
    cumulant_perm (gPos f) (fun L L' hL => gPos_perm hf hL) _ h]

/-- The first exponent may change places with the others. -/
theorem expansionCoeff_swap (hf : f ≠ 0) (l : ℂˣ) (lam : ℂ) (g : ℕ) (i j : ℕ+) (K : List ℕ+) :
    expansionCoeff f l lam g (i : ℕ) (j :: K) = expansionCoeff f l lam g (j : ℕ) (i :: K) := by
  have hpos : ∀ k : ℕ+, posPart ((k : ℕ) : ℤ) = k := fun k => by
    simp [posPart]
  have hneg : ∀ (k : ℕ+) (A : List ℕ+), negWeight ((k : ℕ) : ℤ) A = 0 := fun k A => by
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩
    · rfl
    · simp only [negWeight]
      rw [if_neg (by have := k.pos; have := x.pos; omega)]
    · rfl
  rw [expansionCoeff, expansionCoeff, genusCoeff, genusCoeff, fullCumulant, fullCumulant,
    if_pos (by exact_mod_cast i.pos), if_pos (by exact_mod_cast j.pos), hneg, hneg, hpos, hpos,
    cumulant_exchange (gPos f) (gPos_nil f) i j
      (fun L => gPos_perm hf (List.Perm.swap j i L)) K]
  simp only [exponentSum_cons, List.length_cons]
  rw [add_left_comm]

/-! ### The disc -/

/-- The lowest coefficient of a series divided by `ς`. -/
theorem coeff_neg_one_inv_varsigma_mul {a : ℂ} (ha : a ≠ 0) (φ : PowerSeries ℂ) :
    ((varsigma a)⁻¹ * HahnSeries.ofPowerSeries ℤ ℂ φ).coeff (-1) =
      PowerSeries.constantCoeff φ / a := by
  have h0 : PowerSeries.constantCoeff (sinhSeries a) ≠ 0 := by rwa [constantCoeff_sinhSeries]
  have hinv : (varsigma a)⁻¹ =
      HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ ℂ (sinhSeries a)⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [varsigma_eq, map_mul, HahnSeries.ofPowerSeries_X, mul_mul_mul_comm,
      HahnSeries.single_mul_single, ← map_mul, PowerSeries.mul_inv_cancel _ h0]
    simp
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ))
    (x := HahnSeries.ofPowerSeries ℤ ℂ ((sinhSeries a)⁻¹ * φ)) (a := ((0 : ℕ) : ℤ)) (b := -1)
  rw [hinv, mul_assoc, ← map_mul]
  simp only [Nat.cast_zero, zero_add, one_mul] at h
  rw [h]
  have e := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) ((sinhSeries a)⁻¹ * φ) 0
  rw [Nat.cast_zero] at e
  rw [e, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    constantCoeff_sinhSeries, div_eq_inv_mul]

/-- The lowest coefficient of the vertex series. -/
theorem constantCoeff_vertexSeries (c a : ℂ) (n : ℕ) :
    PowerSeries.constantCoeff (vertexSeries c a n) =
      PowerSeries.coeff n (completeSeries fun k => a * (c ^ k - 1)) := by
  rw [vertexSeries_eq, ringHom_completeOfPowerSum, coeff_completeSeries]
  refine completeOfPowerSum_congr (fun k _ => ?_) n
  have hq : ∀ b : ℂ, PowerSeries.constantCoeff (qRatio b k) = b := fun b => by
    rw [qRatio, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_kernelSeries]
  rw [map_add, map_mul, PowerSeries.constantCoeff_C, hq, hq]
  ring

/-- The disc at positive exponents. -/
theorem expansionCoeff_one_point (hf : f ≠ 0) (l : ℂˣ) (lam : ℂ) {m : ℤ} (hm : 0 < m) :
    expansionCoeff f l lam 0 m [] =
      residue (fun s => vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 / (f * m) := by
  lift m to ℕ using hm.le
  have hm' : 0 < m := by exact_mod_cast hm
  set a := f * ((m : ℤ) : ℂ) with ha
  have ha0 : a ≠ 0 := mul_ne_zero hf (Int.cast_ne_zero.2 hm.ne')
  have hval : evalScaled l lam (fullCumulant f (m : ℤ) []) = HahnSeries.C ((l : ℂ) ^ (-(m : ℤ))) *
      ((varsigma a)⁻¹ * HahnSeries.ofPowerSeries ℤ ℂ (vertexSeries lam a m)) := by
    have hpos : ((posPart (m : ℤ) : ℕ+) : ℤ) = (m : ℤ) := by
      simp [posPart, Nat.toPNat'_coe, hm']
    have hc : cumulant (framedProduct f) (m : ℤ) [] = framedProduct f [(m : ℤ)] := by
      rw [cumulant, connectedPart_eq, splitSum_nil, if_pos rfl, sub_zero]
    rw [fullCumulant, if_pos hm, cumulant_gPos, hpos, toInts, List.map_nil, hc,
      framedProduct_cons, framedProduct_nil, map_add, map_mul, evalScaled_C,
      show vertexOp a (m : ℤ) 1 = vertexCoeff a m by
        show (shift a 1).sum _ = _
        rw [map_one, ← Polynomial.C_1, Polynomial.sum_C_index (by simp)]
        simp [vertexCoeffInt],
      show negWeight (m : ℤ) [] = 0 from rfl, map_zero, map_zero, add_zero,
      ← evalScaled_vertexCoeff,
      mul_left_comm (HahnSeries.C _)]
    refine congrArg _ ?_
    rw [mul_left_comm, ← map_mul, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ l.ne_zero), map_one, mul_one]
  have hres : residue (fun s => vPow lam a s * (s ^ ((m : ℤ) + 1))⁻¹) 0 =
      PowerSeries.coeff m (completeSeries fun k => a * (lam ^ k - 1)) := by
    rw [residue_mul_inv_zpow (analyticAt_vPow _ a), if_pos (Int.natCast_nonneg m),
      Int.toNat_natCast, taylorSeries_vPow]
  rw [expansionCoeff, genusCoeff, hval, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul, hres, ← constantCoeff_vertexSeries]
  simp only [exponentSum_nil, add_zero, List.length_nil, Nat.cast_zero,
    mul_zero, zero_sub]
  rw [coeff_neg_one_inv_varsigma_mul ha0, ← mul_assoc, ← zpow_add₀ l.ne_zero, add_neg_cancel,
    zpow_zero, one_mul]

/-! ### The insertion identity -/

/-- The product of two weights of one exponent, over all exponents. -/
theorem splitSum_sum_negWeight_mul (m : ℤ) (K : List ℕ+) {S : ℤ} (hS : exponentSum K ≤ S) :
    splitSum K (fun A B => ∑ i ∈ Finset.Icc (-S) (m + S),
      negWeight i A * negWeight (m - i) B) = pairWeight m K := by
  rcases K with _ | ⟨k, _ | ⟨x, _ | ⟨y, K⟩⟩⟩
  · simp [negWeight, pairWeight]
  · simp [negWeight, pairWeight]
  · have hkx : ∀ k x : ℕ+, ((k : ℕ) : ℤ) + (x : ℕ) ≤ S →
        (∑ i ∈ Finset.Icc (-S) (m + S), negWeight i [k] * negWeight (m - i) [x]) =
          if m + (k : ℕ) + (x : ℕ) = 0 then HahnSeries.C (((k : ℕ) : ℂ) * (x : ℕ)) else 0 := by
      intro k x hle
      split_ifs with h
      · rw [Finset.sum_eq_single_of_mem (-((k : ℕ) : ℤ)) (Finset.mem_Icc.2 (by omega))
          fun i _ hi => by simp [negWeight, hi]]
        simp only [negWeight, if_true]
        rw [if_pos (show m - -((k : ℕ) : ℤ) = -((x : ℕ) : ℤ) by omega), map_mul]
      · refine Finset.sum_eq_zero fun i _ => ?_
        simp only [negWeight]
        split_ifs with h1 h2
        · exact absurd (by omega) h
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
    simp only [exponentSum_cons, exponentSum_nil, add_zero] at hS
    simp only [splitSum_cons, splitSum_nil]
    rw [hkx k x hS, hkx x k (by omega)]
    simp only [negWeight, pairWeight, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    simp only [show m + ((x : ℕ) : ℤ) + (k : ℕ) = m + (k : ℕ) + (x : ℕ) by ring]
    split_ifs
    · rw [← map_add]
      exact congrArg _ (by ring)
    · exact add_zero _
  · rw [splitSum, show pairWeight m (k :: x :: y :: K) = 0 from rfl]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨⟨A, B⟩, hmem, rfl⟩ := List.mem_map.1 hv
    have hlen := length_of_mem_splits hmem
    simp only [List.length_cons] at hlen
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases A with _ | ⟨a, _ | ⟨b, A⟩⟩
    · exact zero_mul _
    · rcases B with _ | ⟨c, _ | ⟨d, B⟩⟩
      · exact mul_zero _
      · simp at hlen
      · exact mul_zero _
    · exact zero_mul _

/-- A weight of one exponent times a cumulant, over all exponents. -/
theorem sum_negWeight_mul_cumulant (m : ℤ) (A B : List ℕ+) {S : ℤ} (hA : exponentSum A ≤ S) :
    (∑ i ∈ Finset.Icc (-S) (m + S), MvPolynomial.C (negWeight i A) *
      if 0 < m - i then cumulant (gPos f) (posPart (m - i)) B else 0) =
        moveTerm (cumulant (gPos f)) m A B := by
  rcases A with _ | ⟨k, _ | ⟨x, A⟩⟩
  · simp [negWeight, moveTerm]
  · simp only [exponentSum_cons, exponentSum_nil, add_zero] at hA
    simp only [negWeight, moveTerm]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem (-((k : ℕ) : ℤ)) (Finset.mem_Icc.2 (by omega))
        fun i _ hi => by simp [hi]]
      simp [h, sub_neg_eq_add]
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = -((k : ℕ) : ℤ)
      · rw [if_neg (show ¬ 0 < m - i by omega), mul_zero]
      · rw [if_neg hi, map_zero, zero_mul]
  · simp [negWeight, moveTerm]

variable (f) in
/-- The products of extended cumulants, over all exponents, give the connected insertion. -/
theorem splitSum_fullCumulant_mul (m : ℤ) (K : List ℕ+) :
    splitSum K (fun A B => ∑ i ∈ Finset.Icc (-exponentSum K) (m + exponentSum K),
      fullCumulant f i A * fullCumulant f (m - i) B) =
    ∑ i ∈ Finset.Icc 1 (m - 1), splitSum K (fun U W =>
        cumulant (gPos f) (posPart i) U * cumulant (gPos f) (posPart (m - i)) W) +
      2 * splitSum K (moveTerm (cumulant (gPos f)) m) + MvPolynomial.C (pairWeight m K) := by
  set S := exponentSum K with hSdef
  have hS0 : 0 ≤ S := exponentSum_nonneg K
  have hpos : ∀ A B : List ℕ+, (∑ i ∈ Finset.Icc (-S) (m + S),
      (if 0 < i then cumulant (gPos f) (posPart i) A else 0) *
        (if 0 < m - i then cumulant (gPos f) (posPart (m - i)) B else 0)) =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        cumulant (gPos f) (posPart i) A * cumulant (gPos f) (posPart (m - i)) B := fun A B => by
    rw [← Finset.sum_subset (s₁ := Finset.Icc 1 (m - 1)) (fun i hi => by
      rw [Finset.mem_Icc] at hi ⊢; omega) fun i hi hi' => by
        rw [Finset.mem_Icc] at hi hi'
        by_cases h : 0 < i
        · rw [if_neg (show ¬ 0 < m - i by omega), mul_zero]
        · rw [if_neg h, zero_mul]]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [if_pos (by omega), if_pos (by omega)]
  have hpoint : ∀ T ∈ splits K, (∑ i ∈ Finset.Icc (-S) (m + S),
      fullCumulant f i T.1 * fullCumulant f (m - i) T.2) =
      (∑ i ∈ Finset.Icc 1 (m - 1),
        cumulant (gPos f) (posPart i) T.1 * cumulant (gPos f) (posPart (m - i)) T.2) +
      (moveTerm (cumulant (gPos f)) m T.1 T.2 + moveTerm (cumulant (gPos f)) m T.2 T.1 +
        MvPolynomial.C (∑ i ∈ Finset.Icc (-S) (m + S),
          negWeight i T.1 * negWeight (m - i) T.2)) := by
    intro T hT
    have h := exponentSum_of_mem_splits hT
    have h1 := exponentSum_nonneg T.1
    have h2 := exponentSum_nonneg T.2
    rw [← sum_negWeight_mul_cumulant m T.1 T.2 (S := S) (by omega),
      ← sum_negWeight_mul_cumulant m T.2 T.1 (S := S) (by omega), ← hpos, map_sum]
    conv_rhs => rw [Finset.sum_nbij' (s := Finset.Icc (-S) (m + S))
      (t := Finset.Icc (-S) (m + S))
      (f := fun i => MvPolynomial.C (negWeight i T.2) *
        if 0 < m - i then cumulant (gPos f) (posPart (m - i)) T.1 else 0)
      (g := fun i => MvPolynomial.C (negWeight (m - i) T.2) *
        if 0 < i then cumulant (gPos f) (posPart i) T.1 else 0)
      (fun i => m - i) (fun i => m - i)
      (fun i hi => by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun i hi => by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun i _ => sub_sub_cancel m i) (fun i _ => sub_sub_cancel m i)
      fun i _ => by simp only [sub_sub_cancel]]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fullCumulant, map_mul]
    ring
  refine (congrArg List.sum (List.map_congr_left hpoint)).trans ?_
  show splitSum K (fun A B =>
    (∑ i ∈ Finset.Icc 1 (m - 1),
      cumulant (gPos f) (posPart i) A * cumulant (gPos f) (posPart (m - i)) B) +
    (moveTerm (cumulant (gPos f)) m A B + moveTerm (cumulant (gPos f)) m B A +
      MvPolynomial.C (∑ i ∈ Finset.Icc (-S) (m + S), negWeight i A * negWeight (m - i) B))) = _
  rw [splitSum_add, splitSum_add, splitSum_add, splitSum_finset,
    splitSum_swap K (moveTerm (cumulant (gPos f)) m),
    ← splitSum_sum_negWeight_mul m K (S := S) le_rfl]
  rw [show MvPolynomial.C (splitSum K fun A B => ∑ i ∈ Finset.Icc (-S) (m + S),
      negWeight i A * negWeight (m - i) B) = splitSum K fun A B => MvPolynomial.C
        (∑ i ∈ Finset.Icc (-S) (m + S), negWeight i A * negWeight (m - i) B) from
    map_splitSum (MvPolynomial.C (R := LaurentSeries ℂ) (σ := ℕ)).toAddMonoidHom _ _, two_mul]
  abel

/-- The connected insertion through extended cumulants. -/
theorem connInsertion_eq (f : ℂ) (m : ℤ) (K : List ℕ+) :
    connInsertion f m K =
      splitSum K (fun A B => ∑ i ∈ Finset.Icc (-exponentSum K) (m + exponentSum K),
        fullCumulant f i A * fullCumulant f (m - i) B) +
      ∑ i ∈ Finset.Icc 1 (m - 1), fullCumulant f i (posPart (m - i) :: K) -
      if K = [] ∧ m = 0 then MvPolynomial.C (HahnSeries.C (1 / 12 : ℂ)) else 0 := by
  have hfull : ∀ i ∈ Finset.Icc 1 (m - 1), fullCumulant f i (posPart (m - i) :: K) =
      cumulant (gPos f) (posPart i) (posPart (m - i) :: K) := fun i hi => by
    rw [Finset.mem_Icc] at hi
    rw [fullCumulant, if_pos (by omega)]
    rcases K with _ | ⟨x, K⟩
    · rw [show negWeight i [posPart (m - i)] = 0 from
        if_neg (by have := (posPart (m - i)).pos; omega), map_zero, add_zero]
    · rw [show negWeight i (posPart (m - i) :: x :: K) = 0 from rfl, map_zero, add_zero]
  rw [splitSum_fullCumulant_mul, Finset.sum_congr rfl hfull, connInsertion,
    Finset.sum_add_distrib]
  abel

/-- The coefficient of a product of two extended cumulants is a sum over the genera. -/
theorem coeff_evalScaled_fullCumulant_mul (f : ℂ) (l : ℂˣ) (lam : ℂ) (g : ℕ) (i j : ℤ)
    (A B : List ℕ+) :
    (l : ℂ) ^ (i + j + (exponentSum A + exponentSum B)) *
        (evalScaled l lam (fullCumulant f i A * fullCumulant f j B)).coeff
          (2 * (g : ℤ) - 2 + (A.length + B.length)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal g,
        expansionCoeff f l lam x.1 i A * expansionCoeff f l lam x.2 j B := by
  rw [map_mul, show 2 * (g : ℤ) - 2 + (A.length + B.length) =
      ((A.length : ℤ) - 1) + ((B.length : ℤ) - 1) + 2 * g by ring,
    (hasPowersFrom_evalScaled_fullCumulant f l lam i A).coeff_mul_antidiagonal
      (hasPowersFrom_evalScaled_fullCumulant f l lam j B), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [expansionCoeff, genusCoeff]
  rw [show i + j + (exponentSum A + exponentSum B) = (i + exponentSum A) + (j + exponentSum B) by
    ring, zpow_add₀ l.ne_zero,
    show 2 * (x.1 : ℤ) - 1 + A.length = (A.length : ℤ) - 1 + 2 * x.1 by ring,
    show 2 * (x.2 : ℤ) - 1 + B.length = (B.length : ℤ) - 1 + 2 * x.2 by ring]
  ring

/-- **The insertion identity of the coefficients.** -/
theorem insertionCoeff_insertion (hb : IsInsertionBase f) (hf : f ≠ 0) (l : ℂˣ) (lam : ℂ) (g : ℕ)
    (K : List ℕ+) (hs : 2 ≤ 2 * g + K.length) (m : ℤ) :
    2 * insertionCoeff f l lam g m K =
      ((splits K).map fun S => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal g,
        ∑ i ∈ Finset.Icc (-((K.map fun k => ((k : ℕ) : ℤ)).sum))
          (m + (K.map fun k => ((k : ℕ) : ℤ)).sum),
          expansionCoeff f l lam x.1 i S.1 * expansionCoeff f l lam x.2 (m - i) S.2).sum +
      (if g = 0 then 0 else ∑ i ∈ Finset.Icc 1 (m - 1),
        expansionCoeff f l lam (g - 1) i ((m - i).toNat.toPNat' :: K)) -
      if g = 1 ∧ K = [] ∧ m = 0 then 1 / 12 else 0 := by
  let φ : MvPolynomial ℕ (LaurentSeries ℂ) →+ ℂ :=
    AddMonoidHom.mk' (fun H => (l : ℂ) ^ (m + exponentSum K) *
      (evalScaled l lam H).coeff (2 * (g : ℤ) - 2 + K.length)) fun H H' => by
        rw [map_add, HahnSeries.coeff_add, mul_add]
  have h2 : 2 * insertionCoeff f l lam g m K = φ (connInsertion f m K) := by
    have h := congrArg (evalScaled l lam) (hb.two_mul_uPart_one_connShifted hf m K)
    rw [map_mul, map_mul, map_ofNat, evalScaled_C] at h
    have h' := congrArg (fun c => HahnSeries.coeff c (2 * (g : ℤ) - 2 + K.length + 1)) h
    simp only [HahnSeries.coeff_single_mul_add, one_mul, two_mul, HahnSeries.coeff_add] at h'
    simp only [φ, AddMonoidHom.mk'_apply, insertionCoeff, genusCoeff]
    rw [show 2 * (g : ℤ) - 2 + K.length = (g : ℤ) + g - 2 + K.length by ring, ← h',
      show (g : ℤ) + g - 2 + K.length + 1 = 2 * (g : ℤ) - 1 + K.length by ring]
    ring
  rw [h2, connInsertion_eq, map_sub, map_add]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [map_splitSum]
    refine congrArg List.sum (List.map_congr_left fun S hS => ?_)
    beta_reduce
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coeff_evalScaled_fullCumulant_mul]
    simp only [φ, AddMonoidHom.mk'_apply]
    rw [add_sub_cancel, exponentSum_of_mem_splits hS]
    congr 2
    rw [← length_of_mem_splits hS]
    push_cast
    ring
  · rw [map_sum]
    split_ifs with hg
    · subst hg
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
      by_contra hne
      obtain ⟨k, hk⟩ := hasPowersFrom_evalScaled_fullCumulant f l lam i _ _ hne
      simp only [List.length_cons] at hk
      push_cast at hk
      omega
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      have hp : ((posPart (m - i) : ℕ) : ℤ) = m - i := by
        simp only [posPart, Nat.toPNat'_coe]
        split_ifs <;> omega
      simp only [φ, AddMonoidHom.mk'_apply, expansionCoeff, genusCoeff, posPart, exponentSum_cons,
        List.length_cons] at hp ⊢
      rw [hp, show i + (m - i + exponentSum K) = m + exponentSum K by ring]
      congr 2
      push_cast
      omega
  · by_cases hK : K = [] ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hK
      simp only [φ, AddMonoidHom.mk'_apply, and_self, if_true, exponentSum_nil,
        add_zero, zpow_zero, one_mul, List.length_nil, Nat.cast_zero, evalScaled_C,
        and_true]
      simp only [List.length_nil] at hs
      rw [HahnSeries.C_apply]
      split_ifs with hg
      · subst hg
        simp
      · exact HahnSeries.coeff_single_of_ne (by omega)
    · rw [if_neg hK, if_neg fun h => hK h.2, map_zero]

end Homfly.TorusKnot
