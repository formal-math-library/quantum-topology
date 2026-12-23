/-
The corner of the box idempotent of a cap.
-/
import Canon.KLR.CupCap
import Canon.Lemmas.FloerLinks.Webster.BoxVectors
import Canon.Lemmas.FloerLinks.Webster.Proofs.StandardVectorCriteria
import Canon.Lemmas.RootSystem.LongestRotation

/-!
# The corner of the box idempotent

The twisted Shapovalov forms of the standard vectors of the triples of the box give the graded
dimensions of the diagrams between them. It follows that the corner of the box idempotent is the
field, and that a diagram from the box to itself through a triple with one black strand on the
right of both red strands is zero (Webster, Lemma 7.3).

## Main results

* `FloerLinks.Webster.exists_boxTriple`: the triple of the box and its splitting.
* `FloerLinks.Webster.exists_boxIdem_mul_eq_smul`: the corner is the field.
* `FloerLinks.Webster.boxIdem_mul_idem_mul_boxIdem`: no diagram through the triples with one
  strand on the right.
-/

noncomputable section

universe u v

open scoped TensorProduct RatFunc LaurentPolynomial
open QuantumGroup QuantumGroup.IntegrableModule KLR KLR.CupCap LaurentPolynomial
open QuantumGroup.IntegrableModule.RootForm (extremalVector lowerGen)

namespace FloerLinks.Webster

section Series

/-- The value of a Laurent polynomial at `X`. -/
def toRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)

/-- The value at `X` of a power of the variable. -/
theorem toRatFunc_T (a : ℤ) : toRatFunc (T a) = (RatFunc.X : RatFunc ℚ) ^ a := by
  rw [toRatFunc, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The expansion of the value at `X` has the coefficients of the polynomial. -/
theorem coeff_toRatFunc (p : ℤ[T;T⁻¹]) (m : ℤ) :
    ((toRatFunc p : RatFunc ℚ) : LaurentSeries ℚ).coeff m = (p.coeff m : ℚ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, HahnSeries.coeff_add, hp, hq]
    simp
  | C_mul_T a c =>
    conv_rhs => rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    rw [map_mul, toRatFunc, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, map_mul,
      eq_intCast, map_intCast, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀,
      RatFunc.coe_X, ← RatFunc.single_zpow, ← zsmul_eq_mul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single]
    rcases eq_or_ne m a with h | h
    · subst h
      simp
    · simp [h]

/-- The coefficient of a sum of monomials counts them. -/
theorem coeff_sum_T {ι : Type*} [Fintype ι] (δ : ι → ℤ) (m : ℤ) :
    (∑ j, T (δ j) : ℤ[T;T⁻¹]).coeff m = (Finset.univ.filter fun j => δ j = m).card := by
  rw [show (∑ j, T (δ j) : ℤ[T;T⁻¹]).coeff = ∑ j, (T (δ j) : ℤ[T;T⁻¹]).coeff from
    map_sum (AddMonoidHom.mk' (fun p : ℤ[T;T⁻¹] => p.coeff) fun _ _ => rfl) _ _,
    Finset.sum_apply', Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

/-- A sum of monomials of degrees between `0` and `top` that attains each end once. -/
def HasEnds (P : ℤ[T;T⁻¹]) (top : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (δ : ι → ℤ), ∑ j, T (δ j) = P ∧
    (∀ j, 0 ≤ δ j ∧ δ j ≤ top) ∧ (∃! j, δ j = 0) ∧ ∃! j, δ j = top

/-- The unit has the degree `0` alone. -/
theorem hasEnds_one : HasEnds 1 0 :=
  ⟨Unit, inferInstance, fun _ => 0, by simp, fun _ => ⟨le_rfl, le_rfl⟩,
    ⟨(), rfl, fun _ _ => rfl⟩, ⟨(), rfl, fun _ _ => rfl⟩⟩

/-- Products add the top degrees. -/
theorem HasEnds.mul {P P' : ℤ[T;T⁻¹]} {a a' : ℤ} (h : HasEnds P a) (h' : HasEnds P' a') :
    HasEnds (P * P') (a + a') := by
  obtain ⟨ι, i1, δ, hP, hδ, ⟨j0, hj0, hu0⟩, jt, hjt, hut⟩ := h
  obtain ⟨ι', i1', δ', hP', hδ', ⟨j0', hj0', hu0'⟩, jt', hjt', hut'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun p => δ p.1 + δ' p.2, ?_, fun p => ?_,
    ⟨(j0, j0'), by simp [hj0, hj0'], fun p hp => ?_⟩,
    ⟨(jt, jt'), by simp [hjt, hjt'], fun p hp => ?_⟩⟩
  · rw [← hP, ← hP', Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => LaurentPolynomial.T_add _ _
  · have := hδ p.1
    have := hδ' p.2
    show 0 ≤ δ p.1 + δ' p.2 ∧ δ p.1 + δ' p.2 ≤ a + a'
    omega
  · have := hδ p.1
    have := hδ' p.2
    replace hp : δ p.1 + δ' p.2 = 0 := hp
    exact Prod.ext (hu0 _ (show δ p.1 = 0 by omega)) (hu0' _ (show δ' p.2 = 0 by omega))
  · have := hδ p.1
    have := hδ' p.2
    replace hp : δ p.1 + δ' p.2 = a + a' := hp
    exact Prod.ext (hut _ (show δ p.1 = a by omega)) (hut' _ (show δ' p.2 = a' by omega))

/-- The sums `1 + q + ⋯ + q ^ j` have both ends once. -/
theorem hasEnds_geom (c : ℤ) (hc : 0 < c) (j : ℕ) :
    HasEnds (∑ s ∈ Finset.range (j + 1), (T c : ℤ[T;T⁻¹]) ^ s) (j * c) := by
  refine ⟨Fin (j + 1), inferInstance, fun s => (s : ℕ) * c, ?_, fun s => ⟨by positivity, ?_⟩,
    ⟨0, by simp, fun s hs => ?_⟩, ⟨Fin.last j, by simp, fun s hs => ?_⟩⟩
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ => (T_pow _ _).symm
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 s.isLt) hc.le
  · exact Fin.ext (by have := mul_eq_zero.1 hs; simpa [hc.ne'] using this)
  · exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hc.ne' hs)

/-- The degrees of a family with the generating function of `HasEnds`. -/
theorem HasEnds.of_sum {P : ℤ[T;T⁻¹]} {top : ℤ} (h : HasEnds P top) :
    (∀ m, (m < 0 ∨ top < m) → P.coeff m = 0) ∧ P.coeff 0 = 1 ∧ P.coeff top = 1 := by
  classical
  obtain ⟨ι, i1, δ, hP, hδ, h0, ht⟩ := h
  subst hP
  refine ⟨fun m hm => ?_, ?_, ?_⟩
  · rw [coeff_sum_T, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ e
    have := hδ j
    omega
  all_goals
    rw [coeff_sum_T, Nat.cast_eq_one, Finset.card_eq_one]
  · obtain ⟨j, hj, hu⟩ := h0
    exact ⟨j, Finset.ext fun l => by simp; exact ⟨hu l, fun e => e ▸ hj⟩⟩
  · obtain ⟨j, hj, hu⟩ := ht
    exact ⟨j, Finset.ext fun l => by simp; exact ⟨hu l, fun e => e ▸ hj⟩⟩

/-- A family with the same generating function keeps to the degrees and reaches both ends. -/
theorem HasEnds.mem {P : ℤ[T;T⁻¹]} {top : ℤ} (h : HasEnds P top) {ι : Type*} [Fintype ι]
    {δ : ι → ℤ} (hδ : ∑ j, T (δ j) = P) :
    (∀ j, 0 ≤ δ j ∧ δ j ≤ top) ∧ (∃ j, δ j = 0) ∧ ∃ j, δ j = top := by
  classical
  obtain ⟨h1, h2, h3⟩ := h.of_sum
  subst hδ
  refine ⟨fun j => ?_, ?_, ?_⟩
  · by_contra hj
    have h4 := h1 (δ j) (by omega)
    rw [coeff_sum_T, Nat.cast_eq_zero, Finset.card_eq_zero] at h4
    exact Finset.notMem_empty j (h4 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)
  all_goals
    by_contra hne
    simp only [not_exists] at hne
  · rw [coeff_sum_T] at h2; simp [hne] at h2
  · rw [coeff_sum_T] at h3; simp [hne] at h3

/-- Multiplication by a power of the variable shifts the coefficients. -/
theorem HasEnds.coeff_T_mul {P : ℤ[T;T⁻¹]} {top : ℤ} (h : HasEnds P top) (a : ℤ) :
    (∀ m, (m < a ∨ a + top < m) → (T a * P).coeff m = 0) ∧ (T a * P).coeff (a + top) = 1 := by
  classical
  obtain ⟨ι, i1, δ, hP, hδ, -, j, hj, hu⟩ := h
  subst hP
  have he : (T a * ∑ j, T (δ j) : ℤ[T;T⁻¹]) = ∑ j, T (a + δ j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => (LaurentPolynomial.T_add _ _).symm
  rw [he]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [coeff_sum_T, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ e
    have := hδ l
    omega
  · rw [coeff_sum_T, Nat.cast_eq_one, Finset.card_eq_one]
    refine ⟨j, Finset.ext fun l => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, add_right_inj]
    exact ⟨hu l, fun e => e ▸ hj⟩

variable {I : Type*} (C : CartanDatum I)

/-- The factor of a divided-power sequence is `X ^ σ` times the product of its factorials. -/
theorem toRatFunc_dividedFactor (L : List (I × ℕ)) :
    toRatFunc (dividedFactor C.pairing L) =
      (RatFunc.X : RatFunc ℚ) ^ (dividedShift C L : ℤ) * divFactorial C L := by
  induction L with
  | nil => simp [dividedFactor, dividedShift, divFactorial]
  | cons p L ih =>
    have h1 : ∀ a : ℕ, toRatFunc (∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1),
        (T (C.pairing p.1 p.1) : ℤ[T;T⁻¹]) ^ s) =
          (RatFunc.X : RatFunc ℚ) ^ ((C.d p.1 * a.choose 2 : ℕ) : ℤ) *
            qFactorial (qVar C p.1) a := by
      intro a
      induction a with
      | zero => simp [qFactorial]
      | succ a ih =>
        have h3 := QuantumGroup.qInt_natCast (qVar C p.1) (a + 1)
        have hfac : qFactorial (qVar C p.1) (a + 1) =
            qFactorial (qVar C p.1) a * qInt (qVar C p.1) ((a + 1 : ℕ) : ℤ) := by
          unfold qFactorial
          rw [Finset.prod_range_succ]
          push_cast
          rfl
        rw [Finset.prod_range_succ, map_mul, ih, hfac, h3, map_sum, Nat.choose_succ_succ' a 1,
          Nat.choose_one_right, mul_add, Nat.cast_add, zpow_add₀ RatFunc.X_ne_zero]
        conv_lhs => rw [← Finset.sum_range_reflect]
        simp only [Finset.mul_sum, ← mul_assoc]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsa : a + 1 - 1 - s = a - s := rfl
        rw [hsa]
        rw [map_pow, toRatFunc_T, CartanPairing.pairing_self C p.1, Units.val_zpow_eq_zpow_val,
          Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
          ← zpow_mul]
        have e : ((2 : ℤ) * C.d p.1) * ((a - s : ℕ) : ℤ) =
            ((C.d p.1 * a : ℕ) : ℤ) +
              ((C.d p.1 : ℕ) : ℤ) * ((((a + 1 : ℕ) : ℤ) - 1) - 2 * (s : ℤ)) := by
          rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))]
          push_cast
          ring
        rw [e, zpow_add₀ RatFunc.X_ne_zero]
        ring
    simp only [dividedFactor, dividedShift, divFactorial, List.map_cons, List.prod_cons,
      List.sum_cons] at ih ⊢
    rw [map_mul, ih, h1, Nat.cast_add, zpow_add₀ RatFunc.X_ne_zero]
    ring

/-- The factor of a divided-power sequence has both ends once. -/
theorem hasEnds_dividedFactor (L : List (I × ℕ)) :
    HasEnds (dividedFactor C.pairing L) (2 * dividedShift C L) := by
  induction L with
  | nil => exact hasEnds_one
  | cons p L ih =>
    have h1 : ∀ a : ℕ, HasEnds (∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1),
        (T (C.pairing p.1 p.1) : ℤ[T;T⁻¹]) ^ s) (2 * (C.d p.1 * a.choose 2 : ℕ)) := by
      intro a
      induction a with
      | zero => exact hasEnds_one
      | succ a ih =>
        rw [Finset.prod_range_succ]
        have hpos : 0 < C.pairing p.1 p.1 := by
          have := C.d_pos p.1
          rw [CartanPairing.pairing_self C p.1]
          omega
        convert ih.mul (hasEnds_geom _ hpos a) using 1
        rw [CartanPairing.pairing_self C p.1, Nat.choose_succ_succ' a 1, Nat.choose_one_right]
        push_cast
        ring
    have h2 : HasEnds (dividedFactor C.pairing (p :: L))
        (2 * (C.d p.1 * p.2.choose 2 : ℕ) + 2 * dividedShift C L) := (h1 p.2).mul ih
    convert h2 using 1
    simp [dividedShift, mul_add]

end Series

/-- The twisted form of multiples of two vectors `x ⊗ v'`. -/
theorem twistedShapovalov_smul_tensorVector {J : Type*} [Fintype J] (C : CartanDatum J)
    (n : Fin 2 → J → ℕ) (a b : RatFunc ℚ) (x y : RootForm C (n 0)) :
    twistedShapovalov C n (a • tensorVector C n x) (b • tensorVector C n y) =
      ratFuncBar b * (a * Carrier.shapovalov C (n 0) y x) := by
  rw [twistedShapovalov, (Carrier.quasiRBar C n).map_smul, quasiRBar_tensorVector, map_smul,
    (Carrier.piTensorShapovalov C n).map_smulₛₗ, LinearMap.smul_apply,
    piTensorShapovalov_tensorVector, smul_eq_mul, smul_eq_mul]
  ring

/-- The twisted form of a multiple of `x ⊗ v'` with `F_i (y ⊗ v')`. -/
theorem twistedShapovalov_lowerGen_tensorVector {J : Type*} [Fintype J] (C : CartanDatum J)
    (n : Fin 2 → J → ℕ) (a : RatFunc ℚ) (i : J) (x y : RootForm C (n 0)) :
    twistedShapovalov C n (a • tensorVector C n x)
        (RootForm.lowerGen C n 2 i (tensorVector C n y)) =
      a * ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n 1 i) *
        Carrier.shapovalov C (n 0) (opF C (n 0) i y) x) := by
  rw [twistedShapovalov, (Carrier.quasiRBar C n).map_smul, quasiRBar_tensorVector, map_smul,
    piTensorShapovalov_lowerGen_tensorVector]
  rfl

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I)
  (lam : I → ℕ)

/-- The degrees of the pairing of the Cartan datum. -/
abbrev unitDeg (n : ℤ) : Set (Block C Q w lam (dualWeight C w lam)) :=
  (TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q ![lam, dualWeight C w lam]
    (content C w lam) n : Set _)

/-- The sequence `i^λ`. -/
abbrev boxList : List (I × ℕ) := extremalSequence C w fun j => (lam j : ℤ)

/-- The box idempotent at the dual weight. -/
abbrev boxElt : Block C Q w lam (dualWeight C w lam) := boxIdem C Q w lam (dualWeight C w lam)

omit [Fintype I] [DecidableEq I] in
/-- The extremal sequence of a longer word. -/
theorem extremalSequence_concat (u : List I) (i : I) (μ : I → ℤ) :
    extremalSequence C (u ++ [i]) μ =
      extremalSequence C u μ ++ [(i, (u.foldl (fun ν j => C.simpleReflection j ν) μ i).toNat)] := by
  induction u generalizing μ with
  | nil => rfl
  | cons j u ih =>
    show (j, (μ j).toNat) :: extremalSequence C (u ++ [i]) (C.simpleReflection j μ) = _
    rw [ih]
    rfl

omit [Fintype I] [DecidableEq I] in
/-- The shift of a juxtaposition. -/
theorem dividedShift_append (L L' : List (I × ℕ)) :
    dividedShift C (L ++ L') = dividedShift C L + dividedShift C L' := by
  simp [dividedShift]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The triple of the letters of the box and its splitting into the box idempotent, for the
degrees of a symmetric form. -/
theorem exists_boxTriple_of (c : I → I → ℤ) (hc : ∀ i j, c i j = c j i) (d : I → ℤ)
    (hcd : ∀ i, c i i = 2 * d i) :
    ∃ t : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (t.kappa 0 : ℕ) = 0 ∧ (t.kappa 1 : ℕ) = Multiset.card (content C w lam) ∧
        List.ofFn t.seq.1 = letters (boxList C w lam) ∧
          HasSplitting (fun n => (TensorProductAlgebra.grading c d Q ![lam, dualWeight C w lam]
              (content C w lam) n : Set (Block C Q w lam (dualWeight C w lam))))
            (TensorProductAlgebra.idem Q _ t) (boxIdem C Q w lam (dualWeight C w lam))
            (dividedFactor c (boxList C w lam)) := by
  have hr0 : (redPlaces C w lam 0 : ℕ) = 0 := rfl
  have hr1 : (redPlaces C w lam 1 : ℕ) = (boxList C w lam).length := rfl
  have h0 : StendhalAlgebra.dividedIdem.block (boxList C w lam) (redPlaces C w lam) 0 = [] := by
    simp [StendhalAlgebra.dividedIdem.block, hr0]
  have h1 : StendhalAlgebra.dividedIdem.block (boxList C w lam) (redPlaces C w lam) 1 =
      boxList C w lam := by
    simp [StendhalAlgebra.dividedIdem.block, hr0, hr1]
  have h2 : StendhalAlgebra.dividedIdem.block (boxList C w lam) (redPlaces C w lam) 2 = [] := by
    simp [StendhalAlgebra.dividedIdem.block, hr1]
  obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_triple_hasSplitting c Q hc d hcd
    ![lam, dualWeight C w lam]
    (fun j => StendhalAlgebra.dividedIdem.block (boxList C w lam) (redPlaces C w lam) j) h0
    (by rw [h2]; simp)
  rw [h1] at t1 hsplit
  rw [h1, h2, show letters ([] : List (I × ℕ)) = [] from rfl, List.append_nil] at tl
  refine ⟨t, t0, t1.trans ?_, tl, hsplit⟩
  rw [FoamCat.Webster.content_eq_divContent, ← coe_letters, Multiset.coe_card]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The triple of the letters of the box and its splitting into the box idempotent. -/
theorem exists_boxTriple :
    ∃ t : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (t.kappa 0 : ℕ) = 0 ∧ (t.kappa 1 : ℕ) = Multiset.card (content C w lam) ∧
        List.ofFn t.seq.1 = letters (boxList C w lam) ∧
          HasSplitting (unitDeg C Q w lam) (TensorProductAlgebra.idem Q _ t)
            (boxIdem C Q w lam (dualWeight C w lam))
            (dividedFactor C.pairing (boxList C w lam)) :=
  exists_boxTriple_of C Q w lam C.pairing (fun i j => by
    simp only [CartanDatum.pairing, C.symm i j]) (fun i => (C.d i : ℤ))
    (fun i => CartanPairing.pairing_self C i)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The standard vector of the triple of the box. -/
theorem standardVector_boxTriple
    {t : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (h0 : (t.kappa 0 : ℕ) = 0) (h1 : (t.kappa 1 : ℕ) = Multiset.card (content C w lam))
    (hl : List.ofFn t.seq.1 = letters (boxList C w lam)) :
    Carrier.standardVector C ![lam, dualWeight C w lam] t =
      divFactorial C (boxList C w lam) •
        tensorVector C ![lam, dualWeight C w lam] (RootForm.extremalVector C lam w.reverse) := by
  rw [standardVector_between C _ t h0 h1, hl]
  exact (congrArg (tensorVector C ![lam, dualWeight C w lam])
    (monomialVector_letters_extremalSequence C lam w)).trans (map_smul _ _ _)

variable (hC : C.IsFiniteType) (hw : C.IsLongestWord w)

/-- The lowest weight vector has norm `1`. -/
theorem shapovalov_extremalVector_reverse (hC : C.IsFiniteType) (hw : C.IsLongestWord w) :
    Carrier.shapovalov C lam (RootForm.extremalVector C lam w.reverse)
      (RootForm.extremalVector C lam w.reverse) = 1 :=
  shapovalov_extremalVector C lam hC (CartanDatum.IsLongestWord.reverse C hw).1

/-- The dimensions of the diagrams between two triples, from their form. -/
theorem finrank_hom_eq_coeff {t s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    {P : ℤ[T;T⁻¹]} (h : twistedShapovalov C _ (Carrier.standardVector C _ t)
      (Carrier.standardVector C _ s) = toRatFunc P) (m : ℤ) :
    (Module.finrank k (hom C Q ![lam, dualWeight C w lam] t s m) : ℤ) = P.coeff m := by
  have h1 := coeff_twistedShapovalov_standardVector C Q t s m
  rw [h, coeff_toRatFunc] at h1
  exact_mod_cast h1.symm

include hC hw

/-- The form of the triple of the box with itself. -/
theorem twistedShapovalov_boxTriple
    {t : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (h0 : (t.kappa 0 : ℕ) = 0) (h1 : (t.kappa 1 : ℕ) = Multiset.card (content C w lam))
    (hl : List.ofFn t.seq.1 = letters (boxList C w lam)) :
    twistedShapovalov C ![lam, dualWeight C w lam] (Carrier.standardVector C _ t)
        (Carrier.standardVector C _ t) =
      toRatFunc (T (-(2 * dividedShift C (boxList C w lam) : ℤ)) *
        (dividedFactor C.pairing (boxList C w lam) *
          dividedFactor C.pairing (boxList C w lam))) := by
  rw [standardVector_boxTriple C w lam h0 h1 hl]
  refine (twistedShapovalov_smul_tensorVector C _ _ _ _ _).trans ?_
  rw [ratFuncBar_divFactorial, map_mul, map_mul, toRatFunc_T, toRatFunc_dividedFactor]
  have hs : Carrier.shapovalov C (![lam, dualWeight C w lam] 0)
      (RootForm.extremalVector C lam w.reverse) (RootForm.extremalVector C lam w.reverse) = 1 :=
    shapovalov_extremalVector_reverse C w lam hC hw
  rw [hs]
  simp only [mul_one]
  rw [show (2 * dividedShift C (boxList C w lam) : ℤ) =
    (dividedShift C (boxList C w lam) : ℤ) + dividedShift C (boxList C w lam) by ring,
    zpow_neg, zpow_add₀ RatFunc.X_ne_zero]
  field_simp [RatFunc.X_ne_zero]

variable {t : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
  (h0 : (t.kappa 0 : ℕ) = 0) (h1 : (t.kappa 1 : ℕ) = Multiset.card (content C w lam))
  (hl : List.ofFn t.seq.1 = letters (boxList C w lam))

include h0 h1 hl in
/-- For a letter of positive dual weight the triples with this letter alone on the right have
one that generates them, its splitting, and a lower bound for the degrees from the box. -/
theorem exists_rightTriple (i : I) (hi : 0 < dualWeight C w lam i) :
    ∃ (s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)) (L : List I)
      (x : Block C Q w lam (dualWeight C w lam)) (b : List (I × ℕ)),
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) + 1 = Multiset.card (content C w lam) ∧
        List.ofFn s.seq.1 = L ++ [i] ∧ monomialVector C lam L ≠ 0 ∧
          TensorProductAlgebra.idem Q _ s ≠ 0 ∧
          HasSplitting (unitDeg C Q w lam) (TensorProductAlgebra.idem Q _ s) x
            (dividedFactor C.pairing b) ∧
          Carrier.standardVector C ![lam, dualWeight C w lam] s =
            lowerGen C ![lam, dualWeight C w lam] 2 i
              (tensorVector C ![lam, dualWeight C w lam] (monomialVector C lam L)) ∧
          ∀ m : ℤ, m < (C.d i : ℤ) - dividedShift C (boxList C w lam) - dividedShift C b →
            Module.finrank k (hom C Q ![lam, dualWeight C w lam] t s m) = 0 := by
  obtain ⟨u₀, hu₀⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
  have hw' : C.IsLongestWord (u₀.reverse ++ [i]) := by
    have := CartanDatum.IsLongestWord.reverse C hu₀
    rwa [List.reverse_cons] at this
  set μ : I → ℤ := fun j => (lam j : ℤ)
  set x0 : I → ℤ := u₀.reverse.foldl (fun ν j => C.simpleReflection j ν) μ with hx0
  -- the last exponent is the dual weight
  have hN : (x0 i).toNat = dualWeight C w lam i := by
    rw [FoamCat.Webster.dualWeight_eq_of_isLongestWord C hw hw', dualWeight, List.foldl_append]
    show _ = (-(C.simpleReflection i x0 i)).toNat
    congr 1
    simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, C.cartan_diag]
    ring
  set m₁ := dualWeight C w lam i - 1
  have hm₁ : dualWeight C w lam i = m₁ + 1 := (Nat.succ_pred_eq_of_pos hi).symm
  set b₁ : List (I × ℕ) := extremalSequence C u₀.reverse μ ++ [(i, m₁)] with hb₁
  have hL' : extremalSequence C (u₀.reverse ++ [i]) μ =
      extremalSequence C u₀.reverse μ ++ [(i, m₁ + 1)] := by
    rw [extremalSequence_concat, ← hx0, hN, hm₁]
  have hlet : letters (extremalSequence C (u₀.reverse ++ [i]) μ) = letters b₁ ++ [i] := by
    rw [hL', hb₁, letters_append, letters_append]
    simp [letters, List.replicate_succ']
  let b : Fin 3 → List (I × ℕ) := Fin.cons [] (Fin.cons b₁ (Fin.cons [(i, 1)] fun j => j.elim0))
  have hsum : ∑ j, KLRAlgebra.divContent (b j) = content C w lam := by
    rw [FoamCat.Webster.content_eq_of_isLongestWord C hw hw',
      FoamCat.Webster.content_eq_divContent, Fin.sum_univ_three]
    show KLRAlgebra.divContent [] + KLRAlgebra.divContent b₁ + KLRAlgebra.divContent [(i, 1)] = _
    rw [← coe_letters, ← coe_letters, ← coe_letters, ← coe_letters, hlet]
    simp [letters, ← Multiset.coe_add]
  obtain ⟨s, s0, s1, sl, x, hsplit⟩ :
      ∃ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
        (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = (letters b₁).length ∧
          List.ofFn s.seq.1 = letters b₁ ++ [i] ∧ ∃ x,
            HasSplitting (unitDeg C Q w lam) (TensorProductAlgebra.idem Q _ s) x
              (dividedFactor C.pairing b₁) := by
    have key : ∀ ν (_ : ∑ j, KLRAlgebra.divContent (b j) = ν),
        ∃ s : StendhalTriple ![lam, dualWeight C w lam] ν,
          (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = (letters b₁).length ∧
            List.ofFn s.seq.1 = letters b₁ ++ [i] ∧ ∃ x,
              HasSplitting (fun n => (TensorProductAlgebra.grading C.pairing
                (fun i => (C.d i : ℤ)) Q ![lam, dualWeight C w lam] ν n : Set _))
                (TensorProductAlgebra.idem Q _ s) x (dividedFactor C.pairing b₁) := by
      rintro ν rfl
      obtain ⟨s, s0, s1, sl, hs⟩ := exists_triple_hasSplitting C.pairing Q
        (fun i j => by simp only [CartanDatum.pairing, C.symm i j]) (fun i => (C.d i : ℤ))
        (fun i => CartanPairing.pairing_self C i) ![lam, dualWeight C w lam] b rfl
        (fun p hp => by rw [List.mem_singleton.1 hp])
      exact ⟨s, s0, s1,
        sl.trans (by rw [show b 1 = b₁ from rfl, show b 2 = [(i, 1)] from rfl]; simp [letters]),
        _, hs⟩
    exact key _ hsum
  have hcard : (s.kappa 1 : ℕ) + 1 = Multiset.card (content C w lam) := by
    have := congrArg List.length sl
    rw [List.length_ofFn, List.length_append, List.length_singleton] at this
    omega
  set κ := divFactorial C (extremalSequence C (u₀.reverse ++ [i]) μ)
  have hy : opF C lam i (monomialVector C lam (letters b₁)) =
      κ • extremalVector C lam w.reverse := by
    rw [← monomialVector_concat, ← hlet, monomialVector_letters_extremalSequence,
      RootForm.extremalVector_eq_of_isLongestWord C lam hC
        (CartanDatum.IsLongestWord.reverse C hw') (CartanDatum.IsLongestWord.reverse C hw)]
  have hvec := standardVector_one_right C ![lam, dualWeight C w lam] s (L := letters b₁) (i := i)
    s0 hcard sl
  have hform : twistedShapovalov C ![lam, dualWeight C w lam] (Carrier.standardVector C _ t)
      (Carrier.standardVector C _ s) =
      toRatFunc (T ((C.d i * dualWeight C w lam i : ℕ) -
          (dividedShift C (boxList C w lam) : ℤ) -
          dividedShift C (extremalSequence C (u₀.reverse ++ [i]) μ)) *
        (dividedFactor C.pairing (boxList C w lam) *
          dividedFactor C.pairing (extremalSequence C (u₀.reverse ++ [i]) μ))) := by
    rw [standardVector_boxTriple C w lam h0 h1 hl, hvec]
    refine (twistedShapovalov_lowerGen_tensorVector C _ _ i _ _).trans ?_
    have hs : Carrier.shapovalov C (![lam, dualWeight C w lam] 0)
        (opF C (![lam, dualWeight C w lam] 0) i
          (monomialVector C (![lam, dualWeight C w lam] 0) (letters b₁)))
        (extremalVector C lam w.reverse) = κ := by
      show Carrier.shapovalov C lam (opF C lam i (monomialVector C lam (letters b₁))) _ = _
      rw [hy, RootForm.shapovalov_smul_left, shapovalov_extremalVector_reverse C w lam hC hw,
        ratFuncBar_divFactorial, mul_one]
    rw [hs, map_mul, map_mul, toRatFunc_T, toRatFunc_dividedFactor, toRatFunc_dividedFactor,
      ← zpow_natCast (RatFunc.X : RatFunc ℚ) (C.d i * _), zpow_sub₀ RatFunc.X_ne_zero,
      zpow_sub₀ RatFunc.X_ne_zero]
    field_simp [RatFunc.X_ne_zero]
    rfl
  have hends := ((hasEnds_dividedFactor C (boxList C w lam)).mul
    (hasEnds_dividedFactor C (extremalSequence C (u₀.reverse ++ [i]) μ))).coeff_T_mul
      ((C.d i * dualWeight C w lam i : ℕ) - (dividedShift C (boxList C w lam) : ℤ) -
          dividedShift C (extremalSequence C (u₀.reverse ++ [i]) μ))
  refine ⟨s, letters b₁, x, b₁, s0, hcard, sl, fun h => ?_, fun h => ?_, hsplit, hvec,
    fun m hm => ?_⟩
  · rw [h, map_zero] at hy
    exact smul_ne_zero (divFactorial_ne_zero C _)
      (RootForm.extremalVector_ne_zero C lam hC (CartanDatum.IsLongestWord.reverse C hw).1) hy.symm
  · have h2 := finrank_hom_eq_coeff C Q w lam hform
      (((C.d i * dualWeight C w lam i : ℕ) - (dividedShift C (boxList C w lam) : ℤ) -
        dividedShift C (extremalSequence C (u₀.reverse ++ [i]) μ)) +
        (2 * dividedShift C (boxList C w lam) +
          2 * dividedShift C (extremalSequence C (u₀.reverse ++ [i]) μ)))
    rw [hends.2] at h2
    have hbot : hom C Q ![lam, dualWeight C w lam] t s
        (((C.d i * dualWeight C w lam i : ℕ) - (dividedShift C (boxList C w lam) : ℤ) -
          dividedShift C (extremalSequence C (u₀.reverse ++ [i]) μ)) +
          (2 * dividedShift C (boxList C w lam) +
            2 * dividedShift C (extremalSequence C (u₀.reverse ++ [i]) μ))) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun y hy => by rw [← hy.1, h, mul_zero]
    rw [hbot, finrank_bot] at h2
    exact zero_ne_one h2
  · have h2 := finrank_hom_eq_coeff C Q w lam hform m
    rw [hends.1 m (Or.inl ?_)] at h2
    · exact_mod_cast h2
    · refine lt_of_lt_of_le hm (le_of_eq ?_)
      rw [hL', hb₁, dividedShift_append, dividedShift_append, hm₁]
      simp [dividedShift, Nat.choose_succ_succ' m₁ 1]
      ring

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] hC hw in
/-- A map into the diagrams that is zero on the homogeneous ones is zero. -/
theorem eq_zero_of_forall_mem_grading {M : Type*} [AddCommMonoid M]
    (f : Block C Q w lam (dualWeight C w lam) →+ M)
    (hf : ∀ m, ∀ y ∈ unitDeg C Q w lam m, f y = 0) (x : Block C Q w lam (dualWeight C w lam)) :
    f x = 0 := by
  have hx : x ∈ ⨆ m, TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q
      ![lam, dualWeight C w lam] (content C w lam) m := by
    rw [TensorProductAlgebra.iSup_grading]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem m y hy => exact hf m y hy
  | zero => exact map_zero f
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]

omit [Fintype I] [DecidableEq I] hC hw in
/-- A splitting makes the copied element idempotent, and a factor of the idempotent. -/
theorem HasSplitting.mul_self_of_ends {A : Type*} [Ring A] {G : ℤ → Set A} {E x : A}
    {P : ℤ[T;T⁻¹]} {top : ℤ} (h : HasSplitting G E x P) (hP : HasEnds P top) : x * x = x := by
  obtain ⟨ι, _, _, a, b, δ, h1, h2, -, h4⟩ := h
  obtain ⟨j, -⟩ := (hP.mem h4).2.1
  have hj := h2 j j
  rw [if_pos rfl] at hj
  calc x * x = x * (b j * a j) := by rw [hj]
    _ = b j * a j := by rw [← mul_assoc, (h1 j).2.2.2]
    _ = x := hj

include h0 h1 hl in
/-- In the corner of the box idempotent only the degree `0` is there, with dimension at most
one, and the idempotent is not zero. -/
theorem boxCorner_deg
    (hsplit : HasSplitting (unitDeg C Q w lam) (TensorProductAlgebra.idem Q _ t) (boxElt C Q w lam)
      (dividedFactor C.pairing (boxList C w lam))) :
    (∀ m, m ≠ 0 → ∀ z ∈ unitDeg C Q w lam m,
        (boxElt C Q w lam) * z * (boxElt C Q w lam) = z → z = 0) ∧
      (∀ z ∈ unitDeg C Q w lam 0, (boxElt C Q w lam) * z * (boxElt C Q w lam) = z →
        ∃ r : k, z = r • (boxElt C Q w lam)) ∧ (boxElt C Q w lam) ≠ 0 := by
  set bE := boxElt C Q w lam
  set σ : ℤ := (dividedShift C (boxList C w lam) : ℤ)
  have hends := hasEnds_dividedFactor C (boxList C w lam)
  have hdim : (∀ m, (m < -(2 * σ) ∨ 2 * σ < m) →
      Module.finrank k (hom C Q ![lam, dualWeight C w lam] t t m) = 0) ∧
      Module.finrank k (hom C Q ![lam, dualWeight C w lam] t t (2 * σ)) = 1 := by
    have hc := (hends.mul hends).coeff_T_mul (-(2 * σ))
    have hf := finrank_hom_eq_coeff C Q w lam (twistedShapovalov_boxTriple C w lam hC hw h0 h1 hl)
    refine ⟨fun m hm => ?_, ?_⟩
    · have := hf m
      rw [hc.1 m (by omega)] at this
      exact_mod_cast this
    · have := hf (2 * σ)
      have htop := hc.2
      rw [show -(2 * σ) + (2 * σ + 2 * σ) = 2 * σ by ring] at htop
      rw [htop] at this
      exact_mod_cast this
  have hidem := hsplit.mul_self_of_ends hends
  obtain ⟨ι, _, _, a, b, δ, hab, hba, hE, hP⟩ := hsplit
  obtain ⟨hδ, ⟨j0, hj0⟩, jt, hjt⟩ := hends.mem hP
  have haE : ∀ j, TensorProductAlgebra.idem Q _ t * a j = a j := fun j => by
    rw [← hE]; erw [Finset.sum_mul]
    simp only [mul_assoc, hba, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (hab j).2.2.1
  have hbE : ∀ j, b j * TensorProductAlgebra.idem Q _ t = b j := fun j => by
    rw [← hE]; erw [Finset.mul_sum]
    simp only [← mul_assoc, hba, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (hab j).2.2.2
  have hbj : ∀ j, b j * a j = bE := fun j => (hba j j).trans (if_pos rfl)
  have hmem : ∀ (j l : ι) (m : ℤ) z, z ∈ unitDeg C Q w lam m →
      a j * z * b l ∈ hom C Q ![lam, dualWeight C w lam] t t (δ j + m + -δ l) :=
    fun j l m z hz => ⟨by
      calc TensorProductAlgebra.idem Q _ t * (a j * z * b l) * TensorProductAlgebra.idem Q _ t
          = (TensorProductAlgebra.idem Q _ t * a j) * z * (b l * TensorProductAlgebra.idem Q _ t) :=
            by simp only [mul_assoc]
        _ = a j * z * b l := by rw [haE, hbE],
      TensorProductAlgebra.mul_mem_grading Q _ _ _
        (TensorProductAlgebra.mul_mem_grading Q _ _ _ (hab j).1 hz) (hab l).2.1⟩
  have hback : ∀ (j l : ι) z, bE * z * bE = z → b j * (a j * z * b l) * a l = z :=
    fun j l z hz => by
    calc b j * (a j * z * b l) * a l = b j * a j * z * (b l * a l) := by simp only [mul_assoc]
      _ = z := by rw [hbj, hbj, hz]
  refine ⟨fun m hm z hz hze => ?_, fun z hz hze => ?_, fun he => ?_⟩
  · rcases lt_or_gt_of_ne hm with h | h
    · have h0' := eq_zero_of_finrank_hom_eq_zero C Q
        (hdim.1 _ (Or.inl (by rw [hj0, hjt]; omega))) (hmem j0 jt m z hz)
      rw [← hback j0 jt z hze, h0', mul_zero, zero_mul]
    · have h0' := eq_zero_of_finrank_hom_eq_zero C Q
        (hdim.1 _ (Or.inr (by rw [hj0, hjt]; omega))) (hmem jt j0 m z hz)
      rw [← hback jt j0 z hze, h0', mul_zero, zero_mul]
  · have h0e : bE ∈ unitDeg C Q w lam 0 := by
      have := TensorProductAlgebra.mul_mem_grading Q ![lam, dualWeight C w lam] C.pairing
        (fun i => (C.d i : ℤ)) (hab jt).2.1 (hab jt).1
      rwa [hbj, neg_add_cancel] at this
    have e1 : δ jt + 0 + -δ j0 = 2 * σ := by rw [hj0, hjt]; ring
    have hy : a jt * bE * b j0 ∈ hom C Q ![lam, dualWeight C w lam] t t (2 * σ) :=
      e1 ▸ hmem jt j0 0 bE h0e
    have hz' : a jt * z * b j0 ∈ hom C Q ![lam, dualWeight C w lam] t t (2 * σ) :=
      e1 ▸ hmem jt j0 0 z hz
    by_cases hne : (⟨_, hy⟩ : hom C Q ![lam, dualWeight C w lam] t t (2 * σ)) = 0
    · refine ⟨0, ?_⟩
      have he : bE = 0 := by
        rw [← hback jt j0 bE (by rw [hidem, hidem]),
          show a jt * bE * b j0 = 0 from congrArg Subtype.val hne, mul_zero, zero_mul]
      rw [zero_smul, ← hze, he, zero_mul, zero_mul]
    · obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim.2 hne ⟨_, hz'⟩
      refine ⟨r, ?_⟩
      have hr' : a jt * z * b j0 = r • (a jt * bE * b j0) := (congrArg Subtype.val hr).symm
      calc z = b jt * (a jt * z * b j0) * a j0 := (hback jt j0 z hze).symm
        _ = r • (b jt * (a jt * bE * b j0) * a j0) := by
          rw [hr', mul_smul_comm, smul_mul_assoc]
        _ = r • bE := by rw [hback jt j0 bE (by rw [hidem, hidem])]
  · have h1' : Module.finrank k (hom C Q ![lam, dualWeight C w lam] t t (2 * σ)) = 0 := by
      have hE0 : TensorProductAlgebra.idem Q ![lam, dualWeight C w lam] t = 0 := by
        rw [← hE]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← (hab j).2.2.1, he, mul_zero, zero_mul]
      have : ∀ y ∈ hom C Q ![lam, dualWeight C w lam] t t (2 * σ), y = 0 := fun y hy => by
        rw [← hy.1, hE0, zero_mul, zero_mul]
      rw [(Submodule.eq_bot_iff _).2 this, finrank_bot]
    omega

include h0 h1 hl in
/-- The corner of the box idempotent is the field. -/
theorem exists_boxIdem_mul_eq_smul
    (hsplit : HasSplitting (unitDeg C Q w lam) (TensorProductAlgebra.idem Q _ t) (boxElt C Q w lam)
      (dividedFactor C.pairing (boxList C w lam))) (x : Block C Q w lam (dualWeight C w lam)) :
    ∃ r : k, (boxElt C Q w lam) * x * (boxElt C Q w lam) = r • (boxElt C Q w lam) := by
  set bE := boxElt C Q w lam
  obtain ⟨hne, h0', -⟩ := boxCorner_deg C Q w lam hC hw h0 h1 hl hsplit
  have hidem := hsplit.mul_self_of_ends (hasEnds_dividedFactor C (boxList C w lam))
  suffices h : bE * x * bE ∈ Submodule.span k ({bE} : Set (Block C Q w lam (dualWeight C w lam))) by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨r, hr.symm⟩
  have hx : x ∈ ⨆ m, TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q
      ![lam, dualWeight C w lam] (content C w lam) m := by
    rw [TensorProductAlgebra.iSup_grading]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz
  | mem m y hy => ?_
  have hd : bE * y * bE ∈ unitDeg C Q w lam m := by
    have he : bE ∈ unitDeg C Q w lam 0 := by
      obtain ⟨ι, _, _, a, b, δ, hab, hba, -, hP⟩ := hsplit
      obtain ⟨j, -⟩ := ((hasEnds_dividedFactor C (boxList C w lam)).mem hP).2.1
      have := TensorProductAlgebra.mul_mem_grading Q ![lam, dualWeight C w lam] C.pairing
        (fun i => (C.d i : ℤ)) (hab j).2.1 (hab j).1
      rwa [hba, if_pos rfl, neg_add_cancel] at this
    have := TensorProductAlgebra.mul_mem_grading Q ![lam, dualWeight C w lam] C.pairing
      (fun i => (C.d i : ℤ)) (TensorProductAlgebra.mul_mem_grading Q _ _ _ he hy) he
    rwa [zero_add, add_zero] at this
  have hfix : bE * (bE * y * bE) * bE = bE * y * bE := by
    calc bE * (bE * y * bE) * bE = bE * bE * y * (bE * bE) := by simp only [mul_assoc]
      _ = bE * y * bE := by rw [hidem]
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨r, hr⟩ := h0' _ hd hfix
    exact Submodule.mem_span_singleton.2 ⟨r, hr.symm⟩
  · show bE * y * bE ∈ _
    rw [hne m hm _ hd hfix]
    exact zero_mem _

include h0 h1 hl in
/-- No diagram from the box to itself passes through a triple with one black strand on the
right of both red strands. -/
theorem boxIdem_mul_idem_mul_boxIdem
    (hsplit : HasSplitting (unitDeg C Q w lam) (TensorProductAlgebra.idem Q _ t) (boxElt C Q w lam)
      (dividedFactor C.pairing (boxList C w lam)))
    (s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam))
    (hs : (s.kappa 1 : ℕ) + 1 = Multiset.card (content C w lam))
    (p q : Block C Q w lam (dualWeight C w lam)) :
    (boxElt C Q w lam) * p * TensorProductAlgebra.idem Q _ s * q * (boxElt C Q w lam) = 0 := by
  set bE := boxElt C Q w lam
  have hnonzero : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      TensorProductAlgebra.idem Q _ s = 0 →
        ∀ p q, bE * p * TensorProductAlgebra.idem Q _ s * q * bE = 0 := fun s h p q => by
    simp [h]
  by_cases hs0 : (s.kappa 0 : ℕ) = 0
  swap
  · refine hnonzero s (TensorProductAlgebra.idem_eq_zero_of_isViolated Q _
      ⟨⟨0, by omega⟩, fun m => ?_⟩) p q
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hs0) (Fin.le_def.1 (s.kappa.monotone (Fin.zero_le m)))
  have hlist : ∃ L i, List.ofFn s.seq.1 = L ++ [i] := by
    rcases List.eq_nil_or_concat (List.ofFn s.seq.1) with h | ⟨L, i, h⟩
    · have := congrArg List.length h
      rw [List.length_ofFn, List.length_nil] at this
      omega
    · exact ⟨L, i, by rw [h, List.concat_eq_append]⟩
  obtain ⟨L, i, hL⟩ := hlist
  have hcont : ∀ (L : List I) (i : I) (s : StendhalTriple
      ![lam, dualWeight C w lam] (content C w lam)),
      List.ofFn s.seq.1 = L ++ [i] → ((L ++ [i] : List I) : Multiset I) = content C w lam :=
    fun L i s h => by
      rw [← h, ← Fin.univ_val_map]
      exact s.seq.2
  have hspan := monomialVector_mem_span_opE C lam hC hw (hcont L i s hL)
  have hvs := standardVector_one_right C ![lam, dualWeight C w lam] s (L := L) (i := i) hs0 hs hL
  rcases Nat.eq_zero_or_pos (dualWeight C w lam i) with hi | hi
  · -- the lowest weight vector is killed by `E_i`, so the standard vector vanishes
    refine hnonzero s (idem_eq_zero_of_standardVector_eq_zero C Q s ?_) p q
    obtain ⟨u₀, hu₀⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
    have hlow : extremalVector C lam w.reverse = extremalVector C lam (i :: u₀) :=
      RootForm.extremalVector_eq_of_isLongestWord C lam hC
        (CartanDatum.IsLongestWord.reverse C hw) hu₀
    obtain ⟨-, hE, -, -⟩ := RootForm.exists_extremalVector_cons C lam hC hu₀.1
    have hpos := (RootForm.extremalVector_cons C lam hC hu₀.1).2.1
    have hw' : C.IsLongestWord (u₀.reverse ++ [i]) := by
      have := CartanDatum.IsLongestWord.reverse C hu₀
      rwa [List.reverse_cons] at this
    have hN : RootForm.extremalWeight C lam u₀ i = 0 := by
      have h4 := hi
      rw [FoamCat.Webster.dualWeight_eq_of_isLongestWord C hw hw', dualWeight,
        List.foldl_append] at h4
      have h3 : u₀.reverse.foldl (fun ν j => C.simpleReflection j ν) (fun j => (lam j : ℤ)) =
          RootForm.extremalWeight C lam u₀ := by
        rw [RootForm.extremalWeight_eq_foldr, List.foldl_reverse]
      rw [h3] at h4
      simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, C.cartan_diag] at h4
      omega
    have hlow' : extremalVector C lam (i :: u₀) = extremalVector C lam u₀ := by
      rw [show extremalVector C lam (i :: u₀) =
        dividedPowerB (qVar C i) (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ)
          RatFunc.X_ne_zero) (RootDatum.rootLattice C) i) (RootForm.extremalWeight C lam u₀
            i).toNat •
            extremalVector C lam u₀ from rfl, RootForm.dividedPower_F_smul, hN,
        dividedPower_eq_inv_smul]
      simp [qFactorial]
    rw [hlow, hlow', hE, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at hspan
    rw [hvs, show monomialVector C (![lam, dualWeight C w lam] 0) L = 0 from hspan, map_zero,
      map_zero]
  · obtain ⟨g, Lg, x, b, g0, g1, gl, gne, hg0, gsplit, gvec, glow⟩ :=
      exists_rightTriple C Q w lam hC hw h0 h1 hl i hi
    have hgen : ∀ p q, bE * p * TensorProductAlgebra.idem Q _ g * q * bE = 0 := by
      have hidem := hsplit.mul_self_of_ends (hasEnds_dividedFactor C (boxList C w lam))
      obtain ⟨hne, -, -⟩ := boxCorner_deg C Q w lam hC hw h0 h1 hl hsplit
      have hxx := gsplit.mul_self_of_ends (hasEnds_dividedFactor C b)
      obtain ⟨ι, _, _, a, b', δ, hab, hba, hE, hP⟩ := hsplit
      obtain ⟨κ, _, _, c, c', ε, hcc, hcca, hEg, hQ⟩ := gsplit
      obtain ⟨hδ, ⟨j0, hj0⟩, jt, hjt⟩ := (hasEnds_dividedFactor C (boxList C w lam)).mem hP
      obtain ⟨hε, ⟨l0, hl0⟩, lt, hlt⟩ := (hasEnds_dividedFactor C b).mem hQ
      have hbj : ∀ j, b' j * a j = bE := fun j => (hba j j).trans (if_pos rfl)
      have hcl : ∀ l, c' l * c l = x := fun l => (hcca l l).trans (if_pos rfl)
      have hE1 : ∀ j, TensorProductAlgebra.idem Q _ t * a j = a j := fun j => by
        rw [← hE]; erw [Finset.sum_mul]
        simp only [mul_assoc, hba, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact (hab j).2.2.1
      have hE2 : ∀ j, b' j * TensorProductAlgebra.idem Q _ t = b' j := fun j => by
        rw [← hE]; erw [Finset.mul_sum]
        simp only [← mul_assoc, hba, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        exact (hab j).2.2.2
      have hF1 : ∀ l, TensorProductAlgebra.idem Q _ g * c l = c l := fun l => by
        rw [← hEg]; erw [Finset.sum_mul]
        simp only [mul_assoc, hcca, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact (hcc l).2.2.1
      have hF2 : ∀ l, c' l * TensorProductAlgebra.idem Q _ g = c' l := fun l => by
        rw [← hEg]; erw [Finset.mul_sum]
        simp only [← mul_assoc, hcca, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
        exact (hcc l).2.2.2
      have he0 : bE ∈ unitDeg C Q w lam 0 := by
        have := TensorProductAlgebra.mul_mem_grading Q ![lam, dualWeight C w lam] C.pairing
          (fun i => (C.d i : ℤ)) (hab j0).2.1 (hab j0).1
        rwa [hbj, neg_add_cancel] at this
      have hx0 : x ∈ unitDeg C Q w lam 0 := by
        have := TensorProductAlgebra.mul_mem_grading Q ![lam, dualWeight C w lam] C.pairing
          (fun i => (C.d i : ℤ)) (hcc l0).2.1 (hcc l0).1
        rwa [hcl, neg_add_cancel] at this
      set σ : ℤ := (dividedShift C (boxList C w lam) : ℤ)
      set τ : ℤ := (dividedShift C b : ℤ)
      -- lower bounds for the degrees on either side
      have hright : ∀ m, ∀ y ∈ unitDeg C Q w lam m, m < (C.d i : ℤ) - σ + τ → bE * y * x = 0 :=
        fun m y hy hm => by
          have hz : bE * y * x ∈ unitDeg C Q w lam (0 + m + 0) :=
            TensorProductAlgebra.mul_mem_grading Q _ _ _
              (TensorProductAlgebra.mul_mem_grading Q _ _ _ he0 hy) hx0
          have hh : a j0 * (bE * y * x) * c' lt ∈
              hom C Q ![lam, dualWeight C w lam] t g (δ j0 + (0 + m + 0) + -ε lt) :=
            ⟨by
              calc _ = (TensorProductAlgebra.idem Q _ t * a j0) * (bE * y * x) *
                    (c' lt * TensorProductAlgebra.idem Q _ g) := by simp only [mul_assoc]
                _ = _ := by rw [hE1, hF2],
              TensorProductAlgebra.mul_mem_grading Q _ _ _
                (TensorProductAlgebra.mul_mem_grading Q _ _ _ (hab j0).1 hz) (hcc lt).2.1⟩
          have h0'' := eq_zero_of_finrank_hom_eq_zero C Q
            (glow _ (by rw [hj0, hlt]; omega)) hh
          calc bE * y * x = (b' j0 * a j0) * (bE * y * x) * (c' lt * c lt) := by
                rw [hbj, hcl, ← mul_assoc, ← mul_assoc, hidem, mul_assoc (bE * y) x x, hxx]
            _ = b' j0 * (a j0 * (bE * y * x) * c' lt) * c lt := by simp only [mul_assoc]
            _ = 0 := by rw [h0'', mul_zero, zero_mul]
      have hleft : ∀ m, ∀ y ∈ unitDeg C Q w lam m, m < (C.d i : ℤ) + σ - τ → x * y * bE = 0 :=
        fun m y hy hm => by
          have hz : x * y * bE ∈ unitDeg C Q w lam (0 + m + 0) :=
            TensorProductAlgebra.mul_mem_grading Q _ _ _
              (TensorProductAlgebra.mul_mem_grading Q _ _ _ hx0 hy) he0
          have hh : TensorProductAlgebra.flip Q _ (c l0 * (x * y * bE) * b' jt) ∈
              hom C Q ![lam, dualWeight C w lam] t g (ε l0 + (0 + m + 0) + -δ jt) := by
            refine ⟨?_, TensorProductAlgebra.flip_mem_grading Q _ _ _
              (fun i j => by simp only [CartanDatum.pairing, C.symm i j])
              (TensorProductAlgebra.mul_mem_grading Q _ _ _
                (TensorProductAlgebra.mul_mem_grading Q _ _ _ (hcc l0).1 hz) (hab jt).2.1)⟩
            rw [← TensorProductAlgebra.flip_idem Q _ t, ← TensorProductAlgebra.flip_idem Q _ g,
              ← TensorProductAlgebra.flip_mul, ← TensorProductAlgebra.flip_mul]
            congr 1
            calc _ = (TensorProductAlgebra.idem Q _ g * c l0) * (x * y * bE) *
                  (b' jt * TensorProductAlgebra.idem Q _ t) := by simp only [mul_assoc]
              _ = _ := by rw [hF1, hE2]
          have h0'' := eq_zero_of_finrank_hom_eq_zero C Q
            (glow _ (by rw [hl0, hjt]; omega)) hh
          have h3 := congrArg (TensorProductAlgebra.flip Q _) h0''
          rw [TensorProductAlgebra.flip_flip, map_zero] at h3
          calc x * y * bE = (c' l0 * c l0) * (x * y * bE) * (b' jt * a jt) := by
                rw [hbj, hcl, ← mul_assoc, ← mul_assoc, hxx, mul_assoc (x * y) bE bE, hidem]
            _ = c' l0 * (c l0 * (x * y * bE) * b' jt) * a jt := by simp only [mul_assoc]
            _ = 0 := by rw [h3, mul_zero, zero_mul]
      -- the products vanish
      have hprod : ∀ m m', ∀ y ∈ unitDeg C Q w lam m, ∀ z ∈ unitDeg C Q w lam m',
          bE * y * x * (x * z * bE) = 0 := fun m m' y hy z hz => by
        by_cases h : m < (C.d i : ℤ) - σ + τ
        · rw [hright m y hy h, zero_mul]
        by_cases h' : m' < (C.d i : ℤ) + σ - τ
        · rw [hleft m' z hz h', mul_zero]
        have hd := C.d_pos i
        refine hne (0 + m + 0 + (0 + m' + 0)) (by omega) _
          (TensorProductAlgebra.mul_mem_grading Q _ _ _
            (TensorProductAlgebra.mul_mem_grading Q _ _ _
              (TensorProductAlgebra.mul_mem_grading Q _ _ _ he0 hy) hx0)
            (TensorProductAlgebra.mul_mem_grading Q _ _ _
              (TensorProductAlgebra.mul_mem_grading Q _ _ _ hx0 hz) he0)) ?_
        calc _ = bE * bE * y * x * (x * z * (bE * bE)) := by simp only [bE, mul_assoc]
          _ = _ := by rw [hidem]
      have hall : ∀ y z, bE * y * x * (x * z * bE) = 0 := fun y z =>
        eq_zero_of_forall_mem_grading C Q w lam
          ((AddMonoidHom.mulRight (x * z * bE)).comp
            ((AddMonoidHom.mulRight x).comp (AddMonoidHom.mulLeft bE)))
          (fun m y hy => eq_zero_of_forall_mem_grading C Q w lam
            ((AddMonoidHom.mulLeft (bE * y * x)).comp
              ((AddMonoidHom.mulRight bE).comp (AddMonoidHom.mulLeft x)))
            (fun m' z hz => hprod m m' y hy z hz) z) y
      intro p q
      rw [← hEg]
      erw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      calc bE * p * (c l * c' l) * q * bE
          = bE * p * ((c l * x) * (x * c' l)) * q * bE := by rw [(hcc l).2.2.1, (hcc l).2.2.2]
        _ = bE * (p * c l) * x * (x * (c' l * q) * bE) := by simp only [mul_assoc]
        _ = 0 := hall _ _
    -- `e(s)` lies in the ideal of `e(g)`
    have hgvec : monomialVector C lam Lg ∈
        Submodule.span (RatFunc ℚ) {opE C lam i (extremalVector C lam w.reverse)} :=
      monomialVector_mem_span_opE C lam hC hw (hcont Lg i g gl)
    obtain ⟨rg, hrg⟩ := Submodule.mem_span_singleton.1 hgvec
    obtain ⟨rs, hrs⟩ := Submodule.mem_span_singleton.1 hspan
    have hrg0 : rg ≠ 0 := fun h => gne (by rw [← hrg, h, zero_smul])
    have hprop : Carrier.standardVector C ![lam, dualWeight C w lam] s =
        (rs * rg⁻¹) • Carrier.standardVector C ![lam, dualWeight C w lam] g := by
      have e : monomialVector C lam L = (rs * rg⁻¹) • monomialVector C lam Lg := by
        rw [← hrs, ← hrg, smul_smul, mul_assoc, inv_mul_cancel₀ hrg0, mul_one]
      have e' : monomialVector C (![lam, dualWeight C w lam] 0) L =
          (rs * rg⁻¹) • monomialVector C (![lam, dualWeight C w lam] 0) Lg := e
      rw [hvs, e', map_smul, map_smul]
      exact congrArg _ gvec.symm
    have hmem := idem_mem_span_of_standardVector_eq_smul C Q g s hg0 hprop
    let J : TwoSidedIdeal (Block C Q w lam (dualWeight C w lam)) :=
      TwoSidedIdeal.mk' {z | ∀ p q, bE * p * z * q * bE = 0}
        (fun p q => by simp) (fun hy hz p q => by simp [mul_add, add_mul, hy p q, hz p q])
        (fun hy p q => by simp [mul_neg, neg_mul, hy p q])
        (fun {u z} hz p q => by simpa [mul_assoc] using hz (p * u) q)
        (fun {z u} hz p q => by simpa [mul_assoc] using hz p (u * q))
    have hJ : TwoSidedIdeal.span {TensorProductAlgebra.idem Q ![lam, dualWeight C w lam] g} ≤ J :=
      TwoSidedIdeal.span_le.2 fun z hz => by
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 hgen
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 (hJ hmem) p q

end FloerLinks.Webster
