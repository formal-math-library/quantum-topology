/-
Series in power sums with integral coordinates in products of Schur functions.
-/
import Canon.Lemmas.LMOV.Expansion
import Canon.Lemmas.QuiverSeries.LogDeriv
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm

/-!
# Series with integral Schur coordinates

For a subring `O` of `ℚ(a, q)` the series in the power sums of several families of variables
whose coordinates in the products of Schur functions lie in `O` form a ring, closed under the
substitution in series with coefficients in `O`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Finset MvPolynomial Homfly SymmetricFunction

namespace LMOV.Assembly

variable {k : ℕ}

/-- The integral symmetric functions of the family `i` with power sums read at multiples of
`d`. -/
def familyHom (d : ℕ) (i : Fin k) : MvPolynomial ℕ ℤ →+* MvPolynomial (Fin k × ℕ) AQField :=
  (specializePowerSum fun j => X (i, d * j - 1)).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom ℚ))

/-- The change of coefficients of a Schur function. -/
theorem map_schur_intCast (μ : YoungDiagram) :
    MvPolynomial.map (Int.castRingHom ℚ) (schur ℤ μ) = schur ℚ μ := by
  rw [schur, schur, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext1 i j
  simp only [Matrix.map_apply, Matrix.of_apply, complete]
  split_ifs <;> simp

/-- A product of Schur functions through the integral ones. -/
theorem schurProduct_eq_prod_familyHom (d : ℕ) (A : Fin k → YoungDiagram) :
    schurProduct d A = ∏ i, familyHom d i (schur ℤ (A i)) :=
  prod_congr rfl fun i _ => by rw [familyHom, RingHom.comp_apply, map_schur_intCast]; rfl

variable (O : Subring AQField)

/-- The polynomials in the power sums generated over `O` by the products of Schur functions. -/
def schurPolys : Subring (MvPolynomial (Fin k × ℕ) AQField) :=
  Subring.closure (C '' (O : Set AQField) ∪ Set.range fun A => schurProduct 1 A)

/-- The combinations of products of Schur functions with coefficients in `O`. -/
def schurSpan : AddSubgroup (MvPolynomial (Fin k × ℕ) AQField) :=
  AddSubgroup.closure {p | ∃ c ∈ O, ∃ A, p = C c * schurProduct 1 A}

/-- The Schur function of the empty diagram is one. -/
theorem schurProduct_bot (d : ℕ) : schurProduct d (fun _ : Fin k => (⊥ : YoungDiagram)) = 1 := by
  refine prod_eq_one fun i _ => ?_
  rw [schur, Matrix.det_eq_one_of_card_eq_zero, map_one]
  rw [Fintype.card_fin]
  by_contra hne
  exact YoungDiagram.notMem_bot _
    (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))

/-- A product of two products of Schur functions is an integral combination of such products. -/
theorem schurProduct_mul_mem (A B : Fin k → YoungDiagram) {c : AQField} (hc : c ∈ O) :
    C c * (schurProduct 1 A * schurProduct 1 B) ∈ schurSpan O := by
  classical
  have hexp : ∀ i, schur ℤ (A i) * schur ℤ (B i) =
      ∑ ν ∈ ((schurBasis ℤ).repr (schur ℤ (A i) * schur ℤ (B i))).support,
        ((schurBasis ℤ).repr (schur ℤ (A i) * schur ℤ (B i)) ν) • schur ℤ ν := fun i => by
    conv_lhs => rw [← (schurBasis ℤ).linearCombination_repr (schur ℤ (A i) * schur ℤ (B i))]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp
  rw [schurProduct_eq_prod_familyHom, schurProduct_eq_prod_familyHom, ← prod_mul_distrib,
    prod_congr rfl fun i _ => by rw [← map_mul, hexp i, map_sum], prod_univ_sum, mul_sum]
  refine sum_mem fun t _ => AddSubgroup.subset_closure ?_
  refine ⟨c * ∏ i, ((((schurBasis ℤ).repr (schur ℤ (A i) * schur ℤ (B i))) (t i) : ℤ) : AQField),
    mul_mem hc (prod_mem fun i _ => intCast_mem O _), t, ?_⟩
  rw [schurProduct_eq_prod_familyHom, map_mul, map_prod, mul_assoc, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by rw [map_intCast, map_zsmul, zsmul_eq_mul]

/-- The combinations are closed under multiplication. -/
theorem mul_mem_schurSpan {x y : MvPolynomial (Fin k × ℕ) AQField} (hx : x ∈ schurSpan O)
    (hy : y ∈ schurSpan O) : x * y ∈ schurSpan O := by
  induction hy using AddSubgroup.closure_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | neg y _ hy => convert neg_mem hy using 1; ring
  | mem y hy =>
    obtain ⟨c, hc, A, rfl⟩ := hy
    induction hx using AddSubgroup.closure_induction with
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | neg x _ hx => convert neg_mem hx using 1; ring
    | mem x hx =>
      obtain ⟨e, he, B, rfl⟩ := hx
      rw [mul_mul_mul_comm, ← map_mul]
      exact schurProduct_mul_mem O B A (mul_mem he hc)

/-- The generated ring consists of combinations of products of Schur functions. -/
theorem mem_schurSpan_of_mem_schurPolys {p : MvPolynomial (Fin k × ℕ) AQField}
    (hp : p ∈ schurPolys O) : p ∈ schurSpan O := by
  induction hp using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨A, rfl⟩
    · exact AddSubgroup.subset_closure ⟨c, hc, fun _ => ⊥, by rw [schurProduct_bot, mul_one]⟩
    · exact AddSubgroup.subset_closure ⟨1, one_mem O, A, by rw [map_one, one_mul]⟩
  | zero => exact zero_mem _
  | one =>
    exact AddSubgroup.subset_closure
      ⟨1, one_mem O, fun _ => ⊥, by rw [schurProduct_bot, map_one, mul_one]⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
  | mul x y _ _ hx hy => exact mul_mem_schurSpan O hx hy

/-- The coordinate of a series in a product of Schur functions. -/
def schurCoord (G : MvPowerSeries (Fin k × ℕ) AQField) (A : Fin k → YoungDiagram) : AQField :=
  ∑ n ∈ monomialsOfSize (fun i => (A i).card),
    algebraMap ℚ AQField (tupleExpansion n A) * MvPowerSeries.coeff n G

/-- The coordinates of a product of Schur functions. -/
theorem schurCoord_schurProduct (A B : Fin k → YoungDiagram) [Decidable (A = B)] :
    schurCoord (schurProduct 1 B : MvPowerSeries (Fin k × ℕ) AQField) A =
      if A = B then 1 else 0 := by
  classical
  simp only [schurCoord, MvPolynomial.coeff_coe, coeff_schurProduct_one, ← map_mul]
  rw [← map_sum]
  by_cases h : ∀ i, (A i).card = (B i).card
  · rw [funext h, sum_congr rfl fun n _ => mul_comm (tupleExpansion n A) (tupleCoeff B n),
      sum_schurCoeff_mul_expansion]
    by_cases hAB : A = B
    · simp [hAB]
    · simp [hAB, Ne.symm hAB]
  · rw [if_neg fun e => h fun i => by rw [e], sum_eq_zero fun n hn => ?_, map_zero]
    refine mul_eq_zero_of_right _ (by_contra fun hne => h fun i => ?_)
    have h1 := eq_mul_card_of_coeff_schurProduct_ne_zero one_pos (A := B) (n := n)
      (by rwa [coeff_schurProduct_one, map_ne_zero]) i
    rw [congrFun (mem_monomialsOfSize.1 hn) i, one_mul] at h1
    exact h1

/-- The coordinates of a polynomial of `schurPolys`. -/
theorem schurCoord_mem_of_mem_schurPolys {p : MvPolynomial (Fin k × ℕ) AQField}
    (hp : p ∈ schurPolys O) (A : Fin k → YoungDiagram) :
    schurCoord (p : MvPowerSeries (Fin k × ℕ) AQField) A ∈ O := by
  classical
  have h' := mem_schurSpan_of_mem_schurPolys O hp
  clear hp
  induction h' using AddSubgroup.closure_induction with
  | zero => simp [schurCoord]
  | add x y _ _ hx hy =>
    simpa [schurCoord, MvPolynomial.coeff_coe, mul_add, sum_add_distrib] using add_mem hx hy
  | neg x _ hx =>
    simpa [schurCoord, MvPolynomial.coeff_coe, sum_neg_distrib] using neg_mem hx
  | mem x hx =>
    obtain ⟨c, hc, B, rfl⟩ := hx
    have h : schurCoord ((C c * schurProduct 1 B :) : MvPowerSeries (Fin k × ℕ) AQField) A =
        c * schurCoord (schurProduct 1 B : MvPowerSeries (Fin k × ℕ) AQField) A := by
      simp only [schurCoord, MvPolynomial.coeff_coe, coeff_C_mul, mul_sum]
      exact sum_congr rfl fun n _ => by ring
    rw [h, schurCoord_schurProduct]
    split_ifs
    · rwa [mul_one]
    · rw [mul_zero]; exact zero_mem O

/-- The degrees in the families add. -/
theorem familyDegree_add (a b : Fin k × ℕ →₀ ℕ) :
    familyDegree (a + b) = familyDegree a + familyDegree b := by
  funext i
  rw [Pi.add_apply, familyDegree, familyDegree, familyDegree, ← map_add]
  congr 1
  ext m
  simp [Finsupp.curry_apply]

/-- The part of a series of given degrees in the families. -/
def component (G : MvPowerSeries (Fin k × ℕ) AQField) (N : Fin k → ℕ) :
    MvPolynomial (Fin k × ℕ) AQField :=
  ∑ A ∈ tuplesOfSize N, C (schurCoord G A) * schurProduct 1 A

/-- The coefficients of a component. -/
theorem coeff_component (G : MvPowerSeries (Fin k × ℕ) AQField) (N : Fin k → ℕ)
    (m : Fin k × ℕ →₀ ℕ) :
    (component G N).coeff m = if familyDegree m = N then MvPowerSeries.coeff m G else 0 := by
  classical
  rw [component, coeff_sum]
  split_ifs with h
  · have e : ∀ A ∈ tuplesOfSize N, (C (schurCoord G A) * schurProduct 1 A).coeff m =
        ∑ n ∈ monomialsOfSize N, MvPowerSeries.coeff n G *
          algebraMap ℚ AQField (tupleExpansion n A * tupleCoeff A m) := fun A hA => by
      rw [coeff_C_mul, coeff_schurProduct_one, schurCoord, funext (mem_tuplesOfSize.1 hA), sum_mul]
      exact sum_congr rfl fun n _ => by rw [map_mul]; ring
    rw [sum_congr rfl e, sum_comm, sum_eq_single m]
    · rw [← mul_sum, ← map_sum, ← h, sum_expansion_mul_schurCoeff, if_pos rfl, map_one, mul_one]
    · intro n hn hne
      rw [← mul_sum, ← map_sum, ← mem_monomialsOfSize.1 hn, sum_expansion_mul_schurCoeff,
        if_neg hne, map_zero, mul_zero]
    · exact fun hm => absurd (mem_monomialsOfSize.2 h) hm
  · refine sum_eq_zero fun A hA => ?_
    rw [coeff_C_mul]
    refine mul_eq_zero_of_right _ (by_contra fun hne => h (funext fun i => ?_))
    rw [eq_mul_card_of_coeff_schurProduct_ne_zero one_pos hne i, one_mul,
      mem_tuplesOfSize.1 hA i]

/-- The part of a series of degrees at most given ones. -/
def truncation (G : MvPowerSeries (Fin k × ℕ) AQField) (N : Fin k → ℕ) :
    MvPolynomial (Fin k × ℕ) AQField :=
  ∑ M ∈ Fintype.piFinset fun i => range (N i + 1), component G M

/-- The coefficients of a truncation. -/
theorem coeff_truncation (G : MvPowerSeries (Fin k × ℕ) AQField) {N : Fin k → ℕ}
    {m : Fin k × ℕ →₀ ℕ} (hm : ∀ i, familyDegree m i ≤ N i) :
    (truncation G N).coeff m = MvPowerSeries.coeff m G := by
  classical
  rw [truncation, coeff_sum, sum_congr rfl fun M _ => coeff_component G M m, sum_ite_eq, if_pos]
  exact Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le (hm i))

/-- The series whose coordinates lie in `O`. -/
def integralSeries : Subring (MvPowerSeries (Fin k × ℕ) AQField) where
  carrier := {G | ∀ A, schurCoord G A ∈ O}
  zero_mem' A := by simp [schurCoord]
  one_mem' A := by
    rw [← MvPolynomial.coe_one]
    exact schurCoord_mem_of_mem_schurPolys O (one_mem _) A
  add_mem' {G G'} hG hG' A := by
    simpa [schurCoord, mul_add, sum_add_distrib] using add_mem (hG A) (hG' A)
  neg_mem' {G} hG A := by
    simpa [schurCoord, sum_neg_distrib] using neg_mem (hG A)
  mul_mem' {G G'} hG hG' A := by
    classical
    have htr : ∀ (H : MvPowerSeries (Fin k × ℕ) AQField), (∀ B, schurCoord H B ∈ O) →
        truncation H (fun i => (A i).card) ∈ schurPolys O := fun H hH =>
      sum_mem fun M _ => sum_mem fun B _ => mul_mem
        (Subring.subset_closure (Or.inl ⟨_, hH B, rfl⟩))
        (Subring.subset_closure (Or.inr ⟨B, rfl⟩))
    have h := schurCoord_mem_of_mem_schurPolys O (mul_mem (htr G hG) (htr G' hG')) A
    convert h using 1
    refine sum_congr rfl fun n hn => ?_
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    have hle : ∀ i, familyDegree x.1 i ≤ (A i).card ∧ familyDegree x.2 i ≤ (A i).card := fun i => by
      have e := congrFun (mem_monomialsOfSize.1 hn) i
      rw [← (HasAntidiagonal.mem_antidiagonal.1 hx), familyDegree_add, Pi.add_apply] at e
      omega
    rw [coeff_truncation G fun i => (hle i).1, coeff_truncation G' fun i => (hle i).2]

/-- The polynomials of `schurPolys` are integral. -/
theorem coe_mem_integralSeries {p : MvPolynomial (Fin k × ℕ) AQField} (hp : p ∈ schurPolys O) :
    (p : MvPowerSeries (Fin k × ℕ) AQField) ∈ integralSeries O :=
  schurCoord_mem_of_mem_schurPolys O hp

/-- Constants in `O` are integral. -/
theorem C_mem_integralSeries {c : AQField} (hc : c ∈ O) :
    MvPowerSeries.C c ∈ integralSeries (k := k) O := by
  rw [← MvPolynomial.coe_C]
  exact coe_mem_integralSeries O (Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))

/-- The degree of a monomial is at most the sum of its degrees in the families. -/
theorem degree_le_sum_familyDegree (n : Fin k × ℕ →₀ ℕ) :
    n.degree ≤ ∑ i, familyDegree n i := by
  classical
  induction n using Finsupp.induction with
  | zero => simp
  | single_add p e n _ _ ih =>
    rw [map_add, familyDegree_add]
    simp only [Pi.add_apply, sum_add_distrib]
    refine add_le_add ?_ ih
    rw [Finsupp.degree_single, sum_eq_single p.1]
    · rw [familyDegree, ← Prod.mk.eta (p := p), Finsupp.curry_single]
      simpa [Finsupp.weight_apply, Finsupp.sum_single_index, partWeight] using
        Nat.le_mul_of_pos_right e p.2.succ_pos
    · intro j _ hj
      rw [familyDegree, ← Prod.mk.eta (p := p), Finsupp.curry_single]
      simp [hj]
    · simp

/-- Substitution in a series with coefficients in `O` keeps integrality. -/
theorem subst_mem_integralSeries {f : PowerSeries AQField}
    (hf : ∀ d, PowerSeries.coeff d f ∈ O) {Y : MvPowerSeries (Fin k × ℕ) AQField}
    (hY : Y ∈ integralSeries O) (hY0 : MvPowerSeries.constantCoeff Y = 0) :
    f.subst Y ∈ integralSeries O := by
  classical
  intro A
  have h : (∑ d ∈ range (∑ i, (A i).card + 1), MvPowerSeries.C (PowerSeries.coeff d f) * Y ^ d :
      MvPowerSeries (Fin k × ℕ) AQField) ∈ integralSeries O :=
    sum_mem fun d _ => mul_mem (C_mem_integralSeries O (hf d)) (pow_mem hY d)
  convert h A using 1
  refine sum_congr rfl fun n hn => ?_
  congr 1
  rw [map_sum, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hY0),
    finsum_eq_sum_of_support_subset _ (s := range (∑ i, (A i).card + 1))]
  · exact sum_congr rfl fun d _ => by rw [MvPowerSeries.coeff_C_mul, smul_eq_mul]
  · intro d hd
    contrapose! hd
    simp only [coe_range, Set.mem_Iio, not_lt] at hd
    have hdeg := degree_le_sum_familyDegree n
    rw [mem_monomialsOfSize.1 hn] at hdeg
    simp only at hdeg
    simp [QuiverSeries.pow_mem_tail hY0 d n (by omega)]

end LMOV.Assembly
