/-
The weights of the quotient of an alphabet by the derivatives of a power sum.
-/
import Canon.Lemmas.FurtherTheory.ColouredUnknot.Circle
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Dimensions of the quotient of an alphabet by the derivatives

For `a < N + 1` the derivatives have no constant term, so the weight `0` of the quotient is a
line and there are no negative weights.  For two variables `e₁`, `e₂` and `N = 4` the quotient
has the basis `1, e₁, e₁², e₂, e₁ e₂, e₂²` of the cohomology of the Grassmannian of planes in
four-space.

* `FurtherTheory.ColouredUnknot.finrank_criticalPiece_zero`: the lowest weight.
* `FurtherTheory.ColouredUnknot.finrank_criticalPiece_two_four`: **the six classes for `a = 2`,
  `N = 4`**.
-/

noncomputable section

open MvPolynomial FoamCat

namespace FurtherTheory.ColouredUnknot

variable {k : Type} [Field k]

/-- A piece of the quotient has the dimension of a family of its elements that has dual forms
killing the ideal and spans the piece modulo the ideal. -/
theorem finrank_criticalPiece_of_dual {a N : ℕ} {w : ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → MvPolynomial (Alphabet a) k)
    (hm : ∀ i, IsWeightedHomogeneous MarkedWeb.varDegree (m i) w)
    (lam : ι → MvPolynomial (Alphabet a) k →ₗ[k] k)
    (hJ : ∀ i, ∀ p ∈ criticalIdeal k a N, lam i p = 0)
    (hdual : ∀ i j, lam i (m j) = if i = j then 1 else 0)
    (hspan : ∀ u, Finsupp.weight MarkedWeb.varDegree u = w →
      monomial u (1 : k) - ∑ i, lam i (monomial u 1) • m i ∈ criticalIdeal k a N) :
    Module.finrank k ↥(criticalPiece k a N w) = Fintype.card ι := by
  classical
  let q := (Ideal.Quotient.mkₐ k (criticalIdeal k a N)).toLinearMap
  let Φ : MvPolynomial (Alphabet a) k →ₗ[k] MvPolynomial (Alphabet a) k :=
    ∑ i, (lam i).smulRight (m i)
  have hΦ : ∀ p, Φ p = ∑ i, lam i p • m i := fun p => by simp [Φ]
  have hev : ∀ p, IsWeightedHomogeneous MarkedWeb.varDegree p w →
      q p = ∑ i, lam i p • q (m i) := fun p hp => by
    have hsub : p - Φ p ∈ criticalIdeal k a N := by
      rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib]
      refine sum_mem fun u hu => ?_
      rw [show monomial u (coeff u p) = coeff u p • monomial u (1 : k) by
        simp [smul_monomial], map_smul, ← smul_sub, hΦ]
      exact Submodule.smul_of_tower_mem _ _ (hspan u (hp (mem_support_iff.1 hu)))
    have : q p = q (Φ p) := sub_eq_zero.1 (by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hsub)
    rw [this, hΦ, map_sum]
    simp only [map_smul]
  have hli : LinearIndependent k (q ∘ m) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have hsum : q (∑ j, c j • m j) = 0 := by
      rw [map_sum]
      simpa using hc
    have h0 := hJ i _ (Ideal.Quotient.eq_zero_iff_mem.1 hsum)
    simpa [hdual] using h0
  have hspanEq : criticalPiece k a N w = Submodule.span k (Set.range (q ∘ m)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨p, hp, rfl⟩
      change q p ∈ _
      rw [hev p hp]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨m i, hm i, rfl⟩
  rw [hspanEq]
  exact finrank_span_eq_card hli

/-- The derivatives have no constant term as long as `a ≤ N`. -/
theorem constantCoeff_derivativeEntry {a N : ℕ} (ha : a ≤ N) (j : Fin a) :
    constantCoeff (derivativeEntry k a N j) = 0 := by
  classical
  have h1 : ∀ q : MvPolynomial (Fin a) k,
      constantCoeff (aeval (alphabetVar k a) q) = constantCoeff q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [alphabetVar]
  have h2 : ∀ q : MvPolynomial (Fin a) k,
      constantCoeff (pderiv j q) = coeff (Finsupp.single j 1) q := fun q => by
    induction q using MvPolynomial.induction_on' with
    | monomial u c =>
      rw [pderiv_monomial, constantCoeff_eq, coeff_monomial, coeff_monomial]
      by_cases hu : u = Finsupp.single j 1
      · subst hu
        simp
      · rw [if_neg hu]
        split_ifs with h
        · have hle : ∀ i, u i ≤ (Finsupp.single j 1 : Fin a →₀ ℕ) i := fun i => by
            have := DFunLike.congr_fun h i
            simp at this ⊢
            omega
          have hj : u j = 0 := by
            by_contra hj
            refine hu (Finsupp.ext fun i => le_antisymm (hle i) ?_)
            rcases eq_or_ne i j with rfl | hi
            · simp; omega
            · simp [Finsupp.single_eq_of_ne hi]
          simp [hj]
        · rfl
    | add p q hp hq => simp [hp, hq]
  rw [derivativeEntry, h1, h2]
  refine (isWeightedHomogeneous_powerSumInElementary k a N).coeff_eq_zero _ ?_
  simp [Finsupp.weight_apply]
  have := j.isLt
  omega

/-- **The weight `0` of the quotient is a line.** -/
theorem finrank_criticalPiece_zero {a N : ℕ} (ha : a ≤ N) :
    Module.finrank k ↥(criticalPiece k a N 0) = 1 := by
  refine (finrank_criticalPiece_of_dual (ι := Unit) (fun _ => 1)
    (fun _ => isWeightedHomogeneous_one k _) (fun _ => lcoeff k 0) (fun _ p hp => ?_)
    (fun _ _ => by simp) fun u hu => ?_).trans rfl
  · show constantCoeff p = 0
    refine (show criticalIdeal k a N ≤ RingHom.ker constantCoeff from ?_) hp
    exact Ideal.span_le.2 (Set.range_subset_iff.2 fun j => constantCoeff_derivativeEntry ha j)
  · have hu0 : u = 0 := by
      refine Finsupp.ext fun v => ?_
      by_contra hv
      have hd : ∀ x : Alphabet a, 0 < MarkedWeb.varDegree x := fun x => by
        rw [MarkedWeb.varDegree]
        omega
      rw [Finsupp.weight_apply, Finsupp.sum] at hu
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => nsmul_nonneg (hd x).le (u x)).1 hu v
        (Finsupp.mem_support_iff.2 hv)
      rcases smul_eq_zero.1 h0 with h | h
      · exact hv (by simpa using h)
      · exact (hd v).ne' h
    subst hu0
    simp

/-- **There are no negative weights.** -/
theorem criticalPiece_eq_bot_of_neg {a N : ℕ} {w : ℤ} (hw : w < 0) :
    criticalPiece k a N w = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  suffices p = 0 by simp [this]
  ext u
  rw [coeff_zero]
  refine (hp : IsWeightedHomogeneous _ _ _).coeff_eq_zero _ fun e => ?_
  have : 0 ≤ Finsupp.weight MarkedWeb.varDegree u := by
    rw [Finsupp.weight_apply]
    exact Finset.sum_nonneg fun x _ => nsmul_nonneg (by rw [MarkedWeb.varDegree]; omega) _
  omega

section TwoFour

variable (k)

/-- The exponent of `e₁ˢ e₂ᵗ`. -/
def twoExponent (s t : ℕ) : Alphabet 2 →₀ ℕ :=
  Finsupp.single ⟨(), 0⟩ s + Finsupp.single ⟨(), 1⟩ t

/-- The monomial `e₁ˢ e₂ᵗ`. -/
def twoMonomial (s t : ℕ) : MvPolynomial (Alphabet 2) k :=
  monomial (twoExponent s t) 1

variable {k}

/-- Every exponent of two variables is one of them. -/
theorem exists_twoExponent (u : Alphabet 2 →₀ ℕ) : ∃ s t, u = twoExponent s t :=
  ⟨u ⟨(), 0⟩, u ⟨(), 1⟩, Finsupp.ext fun ⟨⟨⟩, i⟩ => by fin_cases i <;> simp [twoExponent]⟩

/-- The weight of `e₁ˢ e₂ᵗ` is `2 s + 4 t`. -/
theorem weight_twoExponent (s t : ℕ) :
    Finsupp.weight MarkedWeb.varDegree (twoExponent s t) = 2 * (s : ℤ) + 4 * t := by
  simp [twoExponent, MarkedWeb.varDegree, Finsupp.weight_apply, Finsupp.sum_add_index',
    Finsupp.sum_single_index, add_mul]
  ring

/-- The product of two monomials. -/
theorem twoMonomial_mul (s t s' t' : ℕ) :
    twoMonomial k s t * twoMonomial k s' t' = twoMonomial k (s + s') (t + t') := by
  rw [twoMonomial, twoMonomial, monomial_mul, one_mul, twoMonomial]
  congr 2
  simp only [twoExponent, Finsupp.single_add]
  exact add_add_add_comm _ _ _ _

/-- The coefficients of a monomial. -/
theorem coeff_twoMonomial (s t a b : ℕ) :
    coeff (twoExponent a b) (twoMonomial k s t) = if s = a ∧ t = b then 1 else 0 := by
  classical
  rw [twoMonomial, coeff_monomial]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩ rfl rfl
  exact ⟨by simpa [twoExponent] using DFunLike.congr_fun h ⟨(), 0⟩,
    by simpa [twoExponent] using DFunLike.congr_fun h ⟨(), 1⟩⟩

/-- A monomial as a product of powers of the two variables. -/
theorem twoMonomial_eq (s t : ℕ) :
    twoMonomial k s t = alphabetVar k 2 0 ^ s * alphabetVar k 2 1 ^ t := by
  simp [twoMonomial, twoExponent, alphabetVar, X_pow_eq_monomial, monomial_mul]

variable (k) in
/-- The polynomial `h₃ = e₁³ - 2 e₁ e₂`. -/
def homogThree : MvPolynomial (Alphabet 2) k :=
  twoMonomial k 3 0 - (2 : k) • twoMonomial k 1 1

variable (k) in
/-- The polynomial `h₄ = e₁⁴ - 3 e₁² e₂ + e₂²`. -/
def homogFour : MvPolynomial (Alphabet 2) k :=
  twoMonomial k 4 0 - (3 : k) • twoMonomial k 2 1 + twoMonomial k 0 2

variable (k) in
/-- The derivatives of `p₅` are `5 h₄` and `-5 h₃`. -/
theorem derivativeEntry_two_four :
    derivativeEntry k 2 4 0 = (5 : k) • homogFour k ∧
      derivativeEntry k 2 4 1 = (-5 : k) • homogThree k := by
  have hp : powerSumInElementary k 2 4 =
      X 0 ^ 5 - 5 * X 0 ^ 3 * X 1 + 5 * X 0 * X 1 ^ 2 := by
    have h0 : powerSumInElementary k 2 0 = X 0 := by
      rw [powerSumInElementary_newton]; simp
    have h1 : powerSumInElementary k 2 1 = X 0 ^ 2 - 2 * X 1 := by
      rw [powerSumInElementary_newton]; simp [h0]; ring
    have h2 : powerSumInElementary k 2 2 = X 0 ^ 3 - 3 * X 0 * X 1 := by
      rw [powerSumInElementary_newton]; simp [Fin.sum_univ_two, h0, h1]; ring
    have h3 : powerSumInElementary k 2 3 = X 0 ^ 4 - 4 * X 0 ^ 2 * X 1 + 2 * X 1 ^ 2 := by
      rw [powerSumInElementary_newton]; simp [Fin.sum_univ_two, h1, h2]; ring
    rw [powerSumInElementary_newton]; simp [Fin.sum_univ_two, h2, h3]; ring
  have h5 : ∀ i : Fin 2, pderiv i (5 : MvPolynomial (Fin 2) k) = 0 := fun i => by
    rw [← map_ofNat (C : k →+* MvPolynomial (Fin 2) k) 5, pderiv_C]
  constructor <;>
    (rw [derivativeEntry, hp]
     simp [h5, homogFour, homogThree, twoMonomial_eq, smul_eq_C_mul, map_ofNat]
     ring)

/-- A form that kills the multiples of `h₃` and `h₄` by monomials kills the ideal. -/
theorem apply_criticalIdeal_eq_zero (lam : MvPolynomial (Alphabet 2) k →ₗ[k] k)
    (h : ∀ s t, lam (twoMonomial k s t * homogThree k) = 0 ∧
      lam (twoMonomial k s t * homogFour k) = 0)
    {p : MvPolynomial (Alphabet 2) k} (hp : p ∈ criticalIdeal k 2 4) : lam p = 0 := by
  have hgen : ∀ r : MvPolynomial (Alphabet 2) k,
      lam (r * homogThree k) = 0 ∧ lam (r * homogFour k) = 0 := by
    intro r
    induction r using MvPolynomial.induction_on' with
    | monomial u c =>
      obtain ⟨s, t, rfl⟩ := exists_twoExponent u
      rw [show monomial (twoExponent s t) c = c • twoMonomial k s t by
        simp [twoMonomial, smul_monomial], smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
        (h s t).1, (h s t).2]
      simp
    | add p q hp hq => simp [add_mul, hp, hq]
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hp
  simp [Fin.sum_univ_two, (derivativeEntry_two_four k).1, (derivativeEntry_two_four k).2,
    hgen]

variable [CharZero k]

/-- `h₃` and `h₄` lie in the ideal. -/
theorem homog_mem_criticalIdeal :
    homogThree k ∈ criticalIdeal k 2 4 ∧ homogFour k ∈ criticalIdeal k 2 4 := by
  have h5 : (5 : k) ≠ 0 := by norm_num
  constructor
  · rw [show homogThree k = (-5 : k)⁻¹ • derivativeEntry k 2 4 1 by
      rw [(derivativeEntry_two_four k).2, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 h5), one_smul]]
    exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨1, rfl⟩)
  · rw [show homogFour k = (5 : k)⁻¹ • derivativeEntry k 2 4 0 by
      rw [(derivativeEntry_two_four k).1, smul_smul, inv_mul_cancel₀ h5, one_smul]]
    exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨0, rfl⟩)

/-- The reductions of the monomials of weight `6` and `8` and the vanishing above. -/
theorem twoMonomial_reductions :
    twoMonomial k 3 0 - (2 : k) • twoMonomial k 1 1 ∈ criticalIdeal k 2 4 ∧
      twoMonomial k 4 0 - (2 : k) • twoMonomial k 0 2 ∈ criticalIdeal k 2 4 ∧
      twoMonomial k 2 1 - twoMonomial k 0 2 ∈ criticalIdeal k 2 4 ∧
      ∀ s t, 5 ≤ s + 2 * t → twoMonomial k s t ∈ criticalIdeal k 2 4 := by
  obtain ⟨h3, h4⟩ := homog_mem_criticalIdeal (k := k)
  set J := criticalIdeal k 2 4
  have e21 : twoMonomial k 2 1 - twoMonomial k 0 2 =
      twoMonomial k 1 0 * homogThree k - homogFour k := by
    simp only [homogThree, homogFour, twoMonomial_eq, smul_eq_C_mul, map_ofNat]
    ring
  have h21 : twoMonomial k 2 1 - twoMonomial k 0 2 ∈ J :=
    e21 ▸ sub_mem (J.mul_mem_left _ h3) h4
  have h40 : twoMonomial k 4 0 - (2 : k) • twoMonomial k 0 2 ∈ J := by
    rw [show twoMonomial k 4 0 - (2 : k) • twoMonomial k 0 2 =
      twoMonomial k 1 0 * homogThree k + (2 : k) • (twoMonomial k 2 1 - twoMonomial k 0 2) by
      simp only [homogThree, twoMonomial_eq, smul_eq_C_mul, map_ofNat]
      ring]
    exact add_mem (J.mul_mem_left _ h3) (Submodule.smul_of_tower_mem _ _ h21)
  have h12 : twoMonomial k 1 2 ∈ J := by
    rw [show twoMonomial k 1 2 = twoMonomial k 1 0 * (twoMonomial k 2 1 - twoMonomial k 0 2) -
        twoMonomial k 0 1 * homogThree k by
      simp only [homogThree, twoMonomial_eq, smul_eq_C_mul, map_ofNat]
      ring]
    exact sub_mem (J.mul_mem_left _ h21) (J.mul_mem_left _ h3)
  have h31 : twoMonomial k 3 1 ∈ J := by
    rw [show twoMonomial k 3 1 =
      twoMonomial k 1 0 * (twoMonomial k 2 1 - twoMonomial k 0 2) + twoMonomial k 1 2 by
      simp [mul_sub, twoMonomial_mul]]
    exact add_mem (J.mul_mem_left _ h21) h12
  have h50 : twoMonomial k 5 0 ∈ J := by
    rw [show twoMonomial k 5 0 =
      twoMonomial k 1 0 * (twoMonomial k 4 0 - (2 : k) • twoMonomial k 0 2) +
        (2 : k) • twoMonomial k 1 2 by
      simp [mul_sub, twoMonomial_mul]]
    exact add_mem (J.mul_mem_left _ h40) (Submodule.smul_of_tower_mem _ _ h12)
  have h03 : twoMonomial k 0 3 ∈ J := by
    rw [show twoMonomial k 0 3 = twoMonomial k 0 1 * homogFour k - twoMonomial k 1 0 * twoMonomial k 3 1 +
        (3 : k) • (twoMonomial k 1 0 * twoMonomial k 1 2) by
      simp only [homogFour, twoMonomial_eq, smul_eq_C_mul, map_ofNat]
      ring]
    exact add_mem (sub_mem (J.mul_mem_left _ h4) (J.mul_mem_left _ h31))
      (Submodule.smul_of_tower_mem _ _ (J.mul_mem_left _ h12))
  refine ⟨h3, h40, h21, fun s t hst => ?_⟩
  have key : ∀ a b, twoMonomial k a b ∈ J → a ≤ s → b ≤ t → twoMonomial k s t ∈ J :=
    fun a b h ha hb => by
      have := J.mul_mem_left (twoMonomial k (s - a) (t - b)) h
      rwa [twoMonomial_mul, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at this
  rcases (show t = 0 ∧ 5 ≤ s ∨ 1 ≤ t ∧ 3 ≤ s ∨ 2 ≤ t ∧ 1 ≤ s ∨ 3 ≤ t by omega) with
    ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact key 5 0 h50 h' (by omega)
  · exact key 3 1 h31 h' h
  · exact key 1 2 h12 h' h
  · exact key 0 3 h03 (by omega) h

omit [CharZero k] in
/-- The dimension of a weight from a family of monomials and forms on exponents. -/
theorem finrank_two_four_of {d : ℕ} {w : ℤ} (b : Fin d → ℕ × ℕ)
    (hb : ∀ i, 2 * ((b i).1 : ℤ) + 4 * (b i).2 = w)
    (lam : Fin d → MvPolynomial (Alphabet 2) k →ₗ[k] k)
    (h : ∀ i s t, lam i (twoMonomial k s t * homogThree k) = 0 ∧
      lam i (twoMonomial k s t * homogFour k) = 0)
    (hdual : ∀ i j, lam i (twoMonomial k (b j).1 (b j).2) = if i = j then 1 else 0)
    (hspan : ∀ s t : ℕ, 2 * (s : ℤ) + 4 * t = w →
      twoMonomial k s t - ∑ i, lam i (twoMonomial k s t) • twoMonomial k (b i).1 (b i).2 ∈
        criticalIdeal k 2 4) :
    Module.finrank k ↥(criticalPiece k 2 4 w) = d := by
  refine (finrank_criticalPiece_of_dual (fun i => twoMonomial k (b i).1 (b i).2)
    (fun i => isWeightedHomogeneous_monomial _ _ _ ((weight_twoExponent _ _).trans (hb i))) lam
    (fun i _ => apply_criticalIdeal_eq_zero (lam i) (h i)) hdual fun u hu => ?_).trans
    (Fintype.card_fin d)
  obtain ⟨s, t, rfl⟩ := exists_twoExponent u
  exact hspan s t ((weight_twoExponent s t).symm.trans hu)

/-- **The six classes for `a = 2` and `N = 4`**: one in each of the weights `0, 2, 6, 8`, two in
the weight `4`, none in the others. -/
theorem finrank_criticalPiece_two_four :
    Module.finrank k ↥(criticalPiece k 2 4 0) = 1 ∧
      Module.finrank k ↥(criticalPiece k 2 4 2) = 1 ∧
      Module.finrank k ↥(criticalPiece k 2 4 4) = 2 ∧
      Module.finrank k ↥(criticalPiece k 2 4 6) = 1 ∧
      Module.finrank k ↥(criticalPiece k 2 4 8) = 1 ∧
      ∀ w, w ∉ ({0, 2, 4, 6, 8} : Finset ℤ) → criticalPiece k 2 4 w = ⊥ := by
  obtain ⟨r30, r40, r21, rbig⟩ := twoMonomial_reductions (k := k)
  refine ⟨finrank_criticalPiece_zero (by decide), ?_, ?_, ?_, ?_, fun w hw => ?_⟩
  · refine finrank_two_four_of (fun _ : Fin 1 => (1, 0)) (fun _ => rfl)
      (fun _ => lcoeff k (twoExponent 1 0)) (fun i s t => ?_) (fun i j => ?_) fun s t hst => ?_
    · simp [homogThree, homogFour, mul_sub, mul_add, twoMonomial_mul, coeff_twoMonomial]
    · simp [coeff_twoMonomial, Subsingleton.elim i j]
    · obtain ⟨rfl, rfl⟩ : s = 1 ∧ t = 0 := by omega
      simp [coeff_twoMonomial]
  · refine finrank_two_four_of ![(2, 0), (0, 1)] (fun i => by fin_cases i <;> rfl)
      ![lcoeff k (twoExponent 2 0), lcoeff k (twoExponent 0 1)] (fun i s t => ?_)
      (fun i j => ?_) fun s t hst => ?_
    · fin_cases i <;>
        simp [homogThree, homogFour, mul_sub, mul_add, twoMonomial_mul, coeff_twoMonomial]
    · fin_cases i <;> fin_cases j <;> simp [coeff_twoMonomial]
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : s = 2 ∧ t = 0 ∨ s = 0 ∧ t = 1 := by omega
      all_goals simp [Fin.sum_univ_two, coeff_twoMonomial]
  · refine finrank_two_four_of (fun _ : Fin 1 => (1, 1)) (fun _ => rfl)
      (fun _ => (2 : k) • lcoeff k (twoExponent 3 0) + lcoeff k (twoExponent 1 1))
      (fun i s t => ?_) (fun i j => ?_) fun s t hst => ?_
    · simp [homogThree, homogFour, mul_sub, mul_add, twoMonomial_mul, coeff_twoMonomial]
    · simp [coeff_twoMonomial, Subsingleton.elim i j]
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : s = 3 ∧ t = 0 ∨ s = 1 ∧ t = 1 := by omega
      · simpa [coeff_twoMonomial] using r30
      · simp [coeff_twoMonomial]
  · refine finrank_two_four_of (fun _ : Fin 1 => (0, 2)) (fun _ => rfl)
      (fun _ => (2 : k) • lcoeff k (twoExponent 4 0) + lcoeff k (twoExponent 2 1) +
        lcoeff k (twoExponent 0 2)) (fun i s t => ?_) (fun i j => ?_) fun s t hst => ?_
    · simp [homogThree, homogFour, mul_sub, mul_add, twoMonomial_mul, coeff_twoMonomial]
      split_ifs <;> first | omega | norm_num
    · simp [coeff_twoMonomial, Subsingleton.elim i j]
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          s = 4 ∧ t = 0 ∨ s = 2 ∧ t = 1 ∨ s = 0 ∧ t = 2 := by omega
      · simpa [coeff_twoMonomial] using r40
      · simpa [coeff_twoMonomial] using r21
      · simp [coeff_twoMonomial]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    refine eq_bot_iff.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    refine (Submodule.mem_bot k).2 (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    rw [p.as_sum]
    refine sum_mem fun u hu => ?_
    have hwt := (hp : IsWeightedHomogeneous _ _ _) (mem_support_iff.1 hu)
    obtain ⟨s, t, rfl⟩ := exists_twoExponent u
    rw [weight_twoExponent] at hwt
    rw [show monomial (twoExponent s t) (coeff (twoExponent s t) p) =
      coeff (twoExponent s t) p • twoMonomial k s t by simp [twoMonomial, smul_monomial]]
    exact Submodule.smul_of_tower_mem _ _ (rbig s t (by omega))

end TwoFour

end FurtherTheory.ColouredUnknot

end
