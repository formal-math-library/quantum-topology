import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Mixed normal forms

Let `C` be some of the directions of a frame and `z_i`, `i ∈ C`, functions killed by the
derivations of the other directions. Writing the derivatives along `C` to the left of the
coefficients and the others to the right identifies the operators with polynomials so that right
multiplication by `z_i` and by the other derivatives are multiplication by constants and by
variables. Hence these right multiplications form a regular family, in any order, as soon as the
`z_i` are regular modulo each other.

## Main results

* `Semipurity.mixedForm_bijective`: the normal form.
* `Semipurity.mem_iSup_range_mixedMul`: the left ideal of some of the mixed family.
* `Semipurity.mem_of_mixedMul_mem`: regularity in any order.
-/

universe u

open MvPolynomial

noncomputable section

namespace Semipurity

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  (C : Finset (Fin n)) (z : Fin n → R)

/-- The operator with the derivatives along `C` to the left of the coefficients and the others to
the right. -/
def mixedForm : MvPolynomial (Fin n) R →+ D :=
  (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
    ((AddMonoidHom.mulRight (Φ.opMonomial (α.filter (· ∉ C)))).comp
      (AddMonoidHom.mulLeft (Φ.opMonomial (α.filter (· ∈ C))))).comp Φ.coeff.toAddMonoidHom).comp
    (MvPolynomial.basisMonomials (Fin n) R).repr.toLinearMap.toAddMonoidHom

@[simp]
theorem mixedForm_monomial (α : Fin n →₀ ℕ) (r : R) :
    mixedForm Φ C (monomial α r) =
      Φ.opMonomial (α.filter (· ∈ C)) * Φ.coeff r * Φ.opMonomial (α.filter (· ∉ C)) := by
  have h : (MvPolynomial.basisMonomials (Fin n) R).repr (monomial α r) = Finsupp.single α r := by
    rw [show monomial α r = r • MvPolynomial.basisMonomials (Fin n) R α by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one], map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp [mixedForm, h]

/-- The mixed normal form is bijective. -/
theorem mixedForm_bijective : Function.Bijective (mixedForm Φ C) :=
  Φ.bijective_of_sub_nf_mem _ fun d _ hs =>
    DifferentialFrame.polyLT_induction
      (P := fun s => mixedForm Φ C s - Φ.nf s ∈ Φ.orderLT d)
      (by simp) (fun p q hp hq => by simpa [add_sub_add_comm] using add_mem hp hq)
      (fun α r hα => by
        obtain ⟨β, γ, hβγ, hα'⟩ : ∃ β γ, β = α.filter (· ∈ C) ∧ γ = α.filter (· ∉ C) :=
          ⟨_, _, rfl, rfl⟩
        have hsum : β + γ = α := by rw [hβγ, hα', Finsupp.filter_add_filter_not]
        rw [mixedForm_monomial, Φ.nf_monomial, ← hβγ, ← hα', ← hsum, Φ.opMonomial_add,
          ← mul_assoc, ← sub_mul]
        rw [← hsum, map_add] at hα
        by_cases hβ : β = 0
        · simp [hβ, Φ.opMonomial_zero]
        obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
          (fun h => hβ ((Finsupp.degree_eq_zero_iff β).1 h))
        have hmem : Φ.opMonomial β ∈ Φ.orderLT (b + 1 + 1) := by
          rw [← one_mul (Φ.opMonomial β), ← map_one Φ.coeff, ← Φ.nf_monomial]
          exact Φ.nf_mem_orderLT (DifferentialFrame.monomial_mem_polyLT 1 (by omega))
        exact Φ.orderLT_mono (by omega)
          (Φ.mul_opMonomial_mem (Φ.commutator_coeff_mem hmem r) γ)) hs

/-- The mixed normal form as an additive equivalence. -/
def mixedEquiv : MvPolynomial (Fin n) R ≃+ D :=
  AddEquiv.ofBijective _ (mixedForm_bijective Φ C)

/-- The operator of a direction in the mixed family. -/
def mixedOp (i : Fin n) : D :=
  if i ∈ C then Φ.coeff (z i) else Φ.op i

/-- The polynomial of a direction in the mixed family. -/
def mixedPoly (i : Fin n) : MvPolynomial (Fin n) R :=
  if i ∈ C then MvPolynomial.C (z i) else X i

variable {C z} (hz : ∀ i ∈ C, ∀ l ∉ C, Φ.der l (z i) = 0)

include hz in
/-- A coordinate along `C` commutes with monomials in the other derivatives. -/
theorem coeff_mul_opMonomial_comm {i : Fin n} (hi : i ∈ C) {γ : Fin n →₀ ℕ}
    (hγ : ∀ l ∈ C, γ l = 0) :
    Φ.coeff (z i) * Φ.opMonomial γ = Φ.opMonomial γ * Φ.coeff (z i) := by
  induction γ using Finsupp.induction with
  | zero => simp [Φ.opMonomial_zero]
  | single_add l e γ hl he ih =>
    have hlC : l ∉ C := fun h => by
      have := hγ l h
      simp [Finsupp.notMem_support_iff.1 hl] at this
      exact he this
    have hγ' : ∀ m ∈ C, γ m = 0 := fun m hm => by
      have := hγ m hm
      rw [Finsupp.add_apply] at this
      omega
    have h1 : Commute (Φ.coeff (z i)) (Φ.op l) := by
      have := Φ.op_coeff l (z i)
      rw [hz i hi l hlC, map_zero, add_zero] at this
      exact this.symm
    have h2 : Φ.opMonomial (Finsupp.single l e) = Φ.op l ^ e := by
      clear he hγ
      induction e with
      | zero => simp [Φ.opMonomial_zero]
      | succ e ihe => rw [Finsupp.single_add, Φ.opMonomial_add, ihe, Φ.opMonomial_single, pow_succ]
    rw [Φ.opMonomial_add, h2, ← mul_assoc, (h1.pow_right e).eq, mul_assoc, ih hγ', mul_assoc]

include hz in
/-- Right multiplication by the mixed family is multiplication of normal forms. -/
theorem mixedForm_mul_poly (s : MvPolynomial (Fin n) R) (i : Fin n) :
    mixedForm Φ C (s * mixedPoly C z i) = mixedForm Φ C s * mixedOp Φ C z i := by
  classical
  induction s using MvPolynomial.induction_on' with
  | monomial α r =>
    by_cases hi : i ∈ C
    · rw [mixedPoly, mixedOp, if_pos hi, if_pos hi, mul_comm, C_mul_monomial, mixedForm_monomial,
        mixedForm_monomial, mul_comm (z i) r, map_mul, mul_assoc, mul_assoc,
        coeff_mul_opMonomial_comm Φ hz hi (fun l hl => by simp [hl]), ← mul_assoc, ← mul_assoc]
    · rw [mixedPoly, mixedOp, if_neg hi, if_neg hi, X, monomial_mul, mul_one, mixedForm_monomial,
        mixedForm_monomial, Finsupp.filter_add, Finsupp.filter_add,
        Finsupp.filter_single_of_neg (p := (· ∈ C)) hi,
        Finsupp.filter_single_of_pos (p := (· ∉ C)) hi, add_zero, Φ.opMonomial_add,
        Φ.opMonomial_single, ← mul_assoc]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

omit Φ in
/-- A polynomial lies in the ideal of some of the mixed family exactly when its coefficients
free of their variables lie in the ideal of their coordinates. -/
theorem mem_span_mixedPoly (S : Set (Fin n)) (s : MvPolynomial (Fin n) R) :
    s ∈ Ideal.span (mixedPoly C z '' S) ↔
      ∀ α, (∀ l ∈ S, l ∉ C → α l = 0) →
        coeff α s ∈ Ideal.span (z '' {i ∈ S | i ∈ C}) := by
  classical
  constructor
  · intro hs α hα
    induction hs using Submodule.span_induction generalizing α with
    | mem p hp =>
      obtain ⟨i, hi, rfl⟩ := hp
      by_cases hiC : i ∈ C
      · rw [mixedPoly, if_pos hiC, coeff_C]
        split_ifs
        · exact Ideal.subset_span ⟨i, ⟨hi, hiC⟩, rfl⟩
        · exact zero_mem _
      · rw [mixedPoly, if_neg hiC, coeff_X, if_neg fun h => by
          have := hα i hi hiC
          simp [← h] at this]
        exact zero_mem _
    | zero => simp
    | add p q _ _ hp hq => rw [coeff_add]; exact add_mem (hp α hα) (hq α hα)
    | smul a p _ hp =>
      rw [smul_eq_mul, coeff_mul]
      refine Submodule.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ (hp _ fun l hl hlC => ?_)
      have := congrArg (fun f : Fin n →₀ ℕ => f l) (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)
      simp only [Finsupp.add_apply, hα l hl hlC] at this
      omega
  · intro h
    rw [s.as_sum]
    refine Submodule.sum_mem _ fun α _ => ?_
    by_cases hα : ∀ l ∈ S, l ∉ C → α l = 0
    · have hc := h α hα
      have hle : (Ideal.span (z '' {i ∈ S | i ∈ C})).map (MvPolynomial.C : R →+* _) ≤
          Ideal.span (mixedPoly C z '' S) := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, ⟨hi, hiC⟩, rfl⟩, rfl⟩
        exact Ideal.subset_span ⟨i, hi, if_pos hiC⟩
      rw [show monomial α (coeff α s) = MvPolynomial.C (coeff α s) * monomial α 1 by
        rw [C_mul_monomial, mul_one]]
      exact Ideal.mul_mem_right _ _ (hle (Ideal.mem_map_of_mem _ hc))
    · push Not at hα
      obtain ⟨l, hl, hlC, hne⟩ := hα
      rw [show monomial α (coeff α s) = monomial (α - Finsupp.single l 1) (coeff α s) * X l by
        rw [X, monomial_mul, mul_one,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne))]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, hl, if_neg hlC⟩)

/-- Right multiplication by a member of the mixed family. -/
def mixedMul (i : Fin n) : D →ₗ[D] D :=
  LinearMap.toSpanSingleton D D (mixedOp Φ C z i)

include hz in
/-- The left ideal of some of the mixed family. -/
theorem mem_iSup_range_mixedMul {ι : Type*} (σ : ι → Fin n) {s : MvPolynomial (Fin n) R} :
    mixedForm Φ C s ∈ (⨆ i, LinearMap.range (mixedMul Φ (C := C) (z := z) (σ i))) ↔
      s ∈ Ideal.span (mixedPoly C z '' Set.range σ) := by
  constructor
  · intro h
    suffices ∀ P ∈ (⨆ i, LinearMap.range (mixedMul Φ (C := C) (z := z) (σ i))),
        (mixedEquiv Φ C).symm P ∈ Ideal.span (mixedPoly C z '' Set.range σ) by
      have := this _ h
      rwa [show (mixedEquiv Φ C).symm (mixedForm Φ C s) = s from
        (mixedEquiv Φ C).symm_apply_apply s] at this
    intro P hP
    induction hP using Submodule.iSup_induction' with
    | mem i P hP =>
      obtain ⟨Q, rfl⟩ := hP
      obtain ⟨t, rfl⟩ := (mixedEquiv Φ C).surjective Q
      rw [mixedMul, LinearMap.toSpanSingleton_apply, smul_eq_mul,
        show mixedEquiv Φ C t = mixedForm Φ C t from rfl, ← mixedForm_mul_poly Φ hz,
        show (mixedEquiv Φ C).symm (mixedForm Φ C (t * mixedPoly C z (σ i))) = t * mixedPoly C z (σ i)
          from (mixedEquiv Φ C).symm_apply_apply _]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ i, ⟨i, rfl⟩, rfl⟩)
    | zero => simp
    | add P Q _ _ hP hQ => simpa using add_mem hP hQ
  · intro h
    suffices ∀ t, mixedForm Φ C (t * s) ∈
        (⨆ i, LinearMap.range (mixedMul Φ (C := C) (z := z) (σ i))) by simpa using this 1
    induction h using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hp
      exact fun t => Submodule.mem_iSup_of_mem i
        ⟨mixedForm Φ C t, (mixedForm_mul_poly Φ hz t (σ i)).symm⟩
    | zero => simp
    | add p q _ _ hp hq => exact fun t => by rw [mul_add, map_add]; exact add_mem (hp t) (hq t)
    | smul a p _ hp => exact fun t => by rw [smul_eq_mul, ← mul_assoc]; exact hp _

include hz in
/-- The mixed family is regular in any order when the coordinates are regular modulo each
other. -/
theorem mem_of_mixedMul_mem
    (hreg : ∀ (T : Set (Fin n)) (j : Fin n), (∀ i ∈ T, i ∈ C) → j ∈ C → j ∉ T →
      IsSMulRegular (R ⧸ Ideal.span (z '' T)) (z j))
    {ι : Type*} (σ : ι → Fin n) {j : Fin n} (hj : j ∉ Set.range σ) {P : D}
    (hP : mixedMul Φ (C := C) (z := z) j P ∈
      ⨆ i, LinearMap.range (mixedMul Φ (C := C) (z := z) (σ i))) :
    P ∈ ⨆ i, LinearMap.range (mixedMul Φ (C := C) (z := z) (σ i)) := by
  classical
  obtain ⟨s, rfl⟩ := (mixedForm_bijective Φ C).2 P
  rw [mixedMul, LinearMap.toSpanSingleton_apply, smul_eq_mul, ← mixedForm_mul_poly Φ hz,
    mem_iSup_range_mixedMul Φ hz, mem_span_mixedPoly] at hP
  rw [mem_iSup_range_mixedMul Φ hz, mem_span_mixedPoly]
  intro α hα
  by_cases hjC : j ∈ C
  · have h := hP α hα
    rw [mixedPoly, if_pos hjC, mul_comm, coeff_C_mul, ← Ideal.Quotient.eq_zero_iff_mem] at h
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (hreg {i ∈ Set.range σ | i ∈ C} j (fun i hi => hi.2) hjC fun h => hj h.1
      ).right_eq_zero_of_smul h
  · have h := hP (α + Finsupp.single j 1) fun l hl hlC => by
      rw [Finsupp.add_apply, hα l hl hlC, Finsupp.single_eq_of_ne (fun h => hj (by rwa [h] at hl)), add_zero]
    rwa [mixedPoly, if_neg hjC, coeff_mul_X] at h

end Semipurity
