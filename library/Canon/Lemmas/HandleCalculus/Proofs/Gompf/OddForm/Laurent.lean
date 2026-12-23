import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination

/-!
# Laurent polynomials in two variables

The automorphisms of `ℤ[T;T⁻¹][T;T⁻¹]` that invert both variables, or change the sign of the inner
one, and the constant term modulo two.

## Main definitions

* `HandleCalculus.Gompf.constantTerm`: the constant term.
* `HandleCalculus.Gompf.invertBoth`: the automorphism that inverts both variables.
* `HandleCalculus.Gompf.negInner`: the automorphism that changes the sign of the inner variable.
* `HandleCalculus.Gompf.squareInner`: the homomorphism that squares the inner variable.
-/

open LaurentPolynomial
open scoped Polynomial

namespace LaurentPolynomial

variable {k : Type*} [CommRing k]

/-- Two homomorphisms of Laurent polynomials are equal if they agree on the coefficients and on the
variable. -/
theorem ringHom_ext {S : Type*} [CommRing S] {f g : k[T;T⁻¹] →+* S} (hC : ∀ a, f (C a) = g (C a))
    (hT : f (T 1) = g (T 1)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : k[X]))
    (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
  · simpa [algebraMap_eq_toLaurent] using hC a
  · simpa [algebraMap_eq_toLaurent] using hT

/-- The variable of Laurent polynomials can change its sign. -/
theorem exists_ringEquiv_neg (k : Type*) [CommRing k] :
    ∃ e : k[T;T⁻¹] ≃+* k[T;T⁻¹], (∀ a, e (C a) = C a) ∧ e (T 1) = -T 1 := by
  let u : k[T;T⁻¹]ˣ := -((isUnit_T 1).unit : k[T;T⁻¹]ˣ)
  have hu : eval₂ C u (T 1) = -T 1 := by simp [u]
  have h : (eval₂ C u).comp (eval₂ C u) = RingHom.id k[T;T⁻¹] :=
    ringHom_ext (fun a ↦ by simp) (by rw [RingHom.comp_apply, hu, map_neg, hu, neg_neg]; rfl)
  exact ⟨RingEquiv.ofRingHom (eval₂ C u) (eval₂ C u) h h, eval₂_C C u, hu⟩

/-- The units of the Laurent polynomials over a domain are monomials. -/
theorem exists_eq_C_mul_T_of_isUnit [IsDomain k] {f : k[T;T⁻¹]} (hf : IsUnit f) :
    ∃ a n, IsUnit a ∧ f = C a * T n := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  obtain ⟨m, f', hf'⟩ := exists_T_pow f
  obtain ⟨n, g', hg'⟩ := exists_T_pow g
  have h1 : f' * g' = Polynomial.X ^ (m + n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf', hg', Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    linear_combination T m * T n * hg
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X _).1 ⟨g', h1.symm⟩
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.1 u⁻¹.isUnit
  refine ⟨a, i - m, ha, ?_⟩
  have h2 : f' = Polynomial.C a * Polynomial.X ^ i := by
    rw [hau, ← hu, mul_comm f', Units.inv_mul_cancel_left]
  rw [h2, Polynomial.toLaurent_C_mul_X_pow] at hf'
  rw [T_sub, ← mul_assoc, hf', mul_T_assoc, add_neg_cancel, T_zero, mul_one]

/-- A Laurent polynomial that is fixed by an additive map which reverses the order of its terms is
the sum of its upper half and the image of the upper half. -/
theorem exists_eq_add_of_coeff {F : k[T;T⁻¹] → k[T;T⁻¹]} {e : k → k} (he : e 0 = 0) (m : ℤ)
    (hF : ∀ a q, (F a).coeff q = e (a.coeff (m - q))) {a : k[T;T⁻¹]} (ha : F a = a)
    (h0 : ∀ q, m - q = q → a.coeff q = 0) : ∃ w, a = w + F w := by
  refine ⟨.ofCoeff (a.coeff.filter fun q ↦ m - q < q), ?_⟩
  ext q
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.filter_apply, Finsupp.filter_apply, sub_sub_cancel]
  obtain h | h | h := lt_trichotomy (m - q) q
  · rw [if_pos h, if_neg h.not_gt, he, add_zero]
  · rw [if_neg h.not_lt, if_neg h.not_gt, he, add_zero, h0 q h]
  · rw [if_neg h.not_gt, if_pos h, zero_add, ← hF, ha]

end LaurentPolynomial

namespace HandleCalculus.Gompf

/-- The Laurent polynomials in two variables. -/
abbrev BiLaurent : Type := ℤ[T;T⁻¹][T;T⁻¹]

/-- Two homomorphisms of Laurent polynomials in two variables are equal if they agree on the
variables. -/
theorem ringHom_ext_int {B : Type*} [CommRing B] {f g : BiLaurent →+* B}
    (h1 : f (C (T 1)) = g (C (T 1))) (h2 : f (T 1) = g (T 1)) : f = g :=
  ringHom_ext (fun a ↦ DFunLike.congr_fun (f := f.comp C) (g := g.comp C)
    (ringHom_ext (fun n ↦ DFunLike.congr_fun (RingHom.ext_int ((f.comp C).comp C)
      ((g.comp C).comp C)) n) h1) a) h2

/-- Laurent polynomials in two variables are sums of monomials. -/
theorem induction_on_monomial {P : BiLaurent → Prop} (f : BiLaurent)
    (hadd : ∀ f g, P f → P g → P (f + g)) (h : ∀ (n p q : ℤ), P (C (C n * T p) * T q)) : P f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => exact hadd f g hf hg
  | C_mul_T q a =>
    induction a using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, add_mul]
      exact hadd _ _ ha hb
    | C_mul_T p n => exact h n p q

/-- The coefficients of a monomial. -/
theorem coeff_monomial (n p q p' q' : ℤ) :
    ((C (C n * T p) * T q : BiLaurent).coeff q').coeff p' = if p = p' ∧ q = q' then n else 0 := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rw [h2.1, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' fun h ↦ h2 ⟨h, h1⟩]
  · exact absurd h2.2 h1
  · rfl

/-- The constant term of a Laurent polynomial in two variables. -/
noncomputable def constantTerm : BiLaurent →+ ℤ where
  toFun f := (f.coeff 0).coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The constant term of a monomial. -/
theorem constantTerm_monomial (n p q : ℤ) :
    constantTerm (C (C n * T p) * T q) = if p = 0 ∧ q = 0 then n else 0 :=
  coeff_monomial n p q 0 0

theorem constantTerm_one : constantTerm 1 = 1 := by
  have h := constantTerm_monomial 1 0 0
  rwa [map_one, one_mul, T_zero, map_one, one_mul, T_zero, if_pos ⟨rfl, rfl⟩] at h

theorem constantTerm_intCast_mul (n : ℤ) (a : BiLaurent) :
    constantTerm (n * a) = n * constantTerm a := by
  rw [← zsmul_eq_mul, map_zsmul, smul_eq_mul]

theorem constantTerm_intCast (n : ℤ) : constantTerm n = n := by
  rw [← mul_one (n : BiLaurent), constantTerm_intCast_mul, constantTerm_one, mul_one]

instance : CharZero BiLaurent :=
  ⟨fun m n h ↦ by
    have h1 := congrArg constantTerm h
    rw [← Int.cast_natCast m, ← Int.cast_natCast n, constantTerm_intCast,
      constantTerm_intCast] at h1
    exact_mod_cast h1⟩

/-- Squaring does not change the constant term modulo two. -/
theorem two_dvd_constantTerm_sq_sub (a : BiLaurent) :
    2 ∣ constantTerm (a ^ 2) - constantTerm a := by
  induction a using induction_on_monomial with
  | hadd a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n + constantTerm (a * b), ?_⟩
    have h : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (2 : ℤ) * (a * b) := by
      push_cast
      ring
    rw [h, map_add, map_add, map_add, constantTerm_intCast_mul]
    linear_combination hm + hn
  | h n p q =>
    have h : (C (C n * T p) * T q) ^ 2 = (C (C (n ^ 2) * T (2 * p)) * T (2 * q) : BiLaurent) := by
      rw [mul_pow, ← map_pow, mul_pow, ← map_pow, T_pow, T_pow]
      rfl
    rw [h, constantTerm_monomial, constantTerm_monomial]
    split_ifs with h1 h2 h2
    · rw [← even_iff_two_dvd]
      obtain hn | hn := Int.even_or_odd n <;> simp [hn, parity_simps]
    · omega
    · omega
    · simp

/-- The product of a square with a monomial that is no square has an even constant term. -/
theorem two_dvd_constantTerm_mul_sq {p q : ℤ} (h : ¬ (2 ∣ p ∧ 2 ∣ q)) (a : BiLaurent) :
    2 ∣ constantTerm (C (T p) * T q * a ^ 2) := by
  induction a using induction_on_monomial with
  | hadd a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n + constantTerm (C (T p) * T q * (a * b)), ?_⟩
    have h1 : C (T p) * T q * (a + b) ^ 2 = C (T p) * T q * a ^ 2 + C (T p) * T q * b ^ 2 +
        ((2 : ℤ) : BiLaurent) * (C (T p) * T q * (a * b)) := by
      push_cast
      ring
    rw [h1, map_add, map_add, constantTerm_intCast_mul]
    linear_combination hm + hn
  | h n p' q' =>
    have h1 : C (T p) * T q * (C (C n * T p') * T q') ^ 2 =
        (C (C (n ^ 2) * T (p + 2 * p')) * T (q + 2 * q') : BiLaurent) := by
      rw [mul_pow, ← map_pow, mul_pow, ← map_pow, T_pow, T_pow, T_add, T_add]
      simp only [map_mul]
      push_cast
      ring
    rw [h1, constantTerm_monomial, if_neg]
    · exact dvd_zero 2
    · omega

/-- The automorphism that inverts both variables. -/
noncomputable def invertBoth : BiLaurent ≃+* BiLaurent :=
  (AddMonoidAlgebra.mapRingEquiv ℤ (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv).trans
    (invert : BiLaurent ≃ₐ[ℤ[T;T⁻¹]] BiLaurent).toRingEquiv

theorem invertBoth_monomial (n p q : ℤ) :
    invertBoth (C (C n * T p) * T q) = C (C n * T (-p)) * T (-q) := by
  change invert (AddMonoidAlgebra.mapRingEquiv ℤ _ (C (C n * T p) * T q)) = _
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingEquiv_single, single_eq_C_mul_T, map_mul,
    invert_C, invert_T]
  simp

/-- The inversion maps a monomial to its inverse. -/
theorem monomial_mul_invertBoth (p q : ℤ) :
    C (T p) * T q * invertBoth (C (T p) * T q) = (1 : BiLaurent) := by
  have h := invertBoth_monomial 1 p q
  rw [map_one, one_mul, one_mul] at h
  calc _ = C (T p * T (-p)) * (T q * T (-q)) := by
        rw [h, map_mul]
        ring
    _ = 1 := by
      rw [← T_add, ← T_add, add_neg_cancel, add_neg_cancel]
      simp

/-- The automorphism that changes the sign of the inner variable. -/
noncomputable def negInner : BiLaurent ≃+* BiLaurent :=
  AddMonoidAlgebra.mapRingEquiv ℤ (exists_ringEquiv_neg ℤ).choose

theorem negInner_C_T : negInner (C (T 1)) = -(C (T 1) : BiLaurent) := by
  refine (AddMonoidAlgebra.mapRingEquiv_single _ _ _).trans ?_
  rw [(exists_ringEquiv_neg ℤ).choose_spec.2, single_eq_C, map_neg]

theorem negInner_T (q : ℤ) : negInner (T q) = T q := by
  refine (AddMonoidAlgebra.mapRingEquiv_single _ _ _).trans ?_
  rw [map_one]
  rfl

/-- The homomorphism that squares the inner variable. -/
noncomputable def squareInner : BiLaurent →+* BiLaurent :=
  AddMonoidAlgebra.mapRingHom ℤ (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)))

theorem squareInner_monomial (n p q : ℤ) :
    squareInner (C (C n * T p) * T q) = C (C n * T (2 * p)) * T q := by
  have h : AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)) (C n * T p) =
      C n * T (2 * p) := by
    rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
    exact AddMonoidAlgebra.mapDomain_single
  rw [← single_eq_C_mul_T, squareInner, AddMonoidAlgebra.mapRingHom_single, h, single_eq_C_mul_T]

theorem squareInner_C_T : squareInner (C (T 1)) = C (T 1) ^ 2 := by
  have h := squareInner_monomial 1 1 0
  rwa [map_one, one_mul, one_mul, T_zero, mul_one, mul_one, two_mul, T_add, ← sq, map_pow] at h

theorem squareInner_T (q : ℤ) : squareInner (T q) = T q := by
  have h := squareInner_monomial 1 0 q
  rwa [map_one, one_mul, one_mul, mul_zero, T_zero, map_one, one_mul] at h

/-- The Laurent polynomials are a quadratic extension of those in the square of the inner
variable. -/
theorem exists_eq_squareInner_add (a : BiLaurent) :
    ∃ b d, a = squareInner b + C (T 1) * squareInner d := by
  induction a using induction_on_monomial with
  | hadd a a' h h' =>
    obtain ⟨b, d, rfl⟩ := h
    obtain ⟨b', d', rfl⟩ := h'
    exact ⟨b + b', d + d', by simp only [map_add]; ring⟩
  | h n p q =>
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' p
    · exact ⟨C (C n * T m) * T q, 0, by rw [squareInner_monomial, map_zero, mul_zero, add_zero]⟩
    · refine ⟨0, C (C n * T m) * T q, ?_⟩
      rw [squareInner_monomial, map_zero, zero_add, T_add, ← mul_assoc, ← mul_assoc, ← map_mul]
      congr 2
      ring

/-- The automorphism fixes the polynomials in the square of the inner variable. -/
theorem negInner_squareInner (a : BiLaurent) : negInner (squareInner a) = squareInner a := by
  refine DFunLike.congr_fun (f := (negInner : BiLaurent →+* BiLaurent).comp squareInner)
    (ringHom_ext_int ?_ ?_) a
  · rw [RingHom.comp_apply, squareInner_C_T, map_pow, RingEquiv.coe_toRingHom, negInner_C_T]
    ring
  · rw [RingHom.comp_apply, squareInner_T]
    exact negInner_T 1

/-- The automorphism as conjugation of the quadratic extension. -/
theorem negInner_add (b d : BiLaurent) :
    negInner (squareInner b + C (T 1) * squareInner d) =
      squareInner b - C (T 1) * squareInner d := by
  rw [map_add, map_mul, negInner_squareInner, negInner_squareInner, negInner_C_T]
  ring

theorem negInner_negInner (a : BiLaurent) : negInner (negInner a) = a := by
  obtain ⟨b, d, rfl⟩ := exists_eq_squareInner_add a
  rw [negInner_add, map_sub, map_mul, negInner_squareInner, negInner_squareInner, negInner_C_T]
  ring

/-- The inversion commutes with squaring the inner variable. -/
theorem invertBoth_squareInner (a : BiLaurent) :
    invertBoth (squareInner a) = squareInner (invertBoth a) := by
  induction a using induction_on_monomial with
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | h n p q =>
    rw [squareInner_monomial, invertBoth_monomial, invertBoth_monomial, squareInner_monomial,
      mul_neg]

/-- Squaring the inner variable does not change the constant term. -/
theorem constantTerm_squareInner (a : BiLaurent) :
    constantTerm (squareInner a) = constantTerm a := by
  induction a using induction_on_monomial with
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | h n p q =>
    rw [squareInner_monomial, constantTerm_monomial, constantTerm_monomial]
    simp

/-- Odd powers of the inner variable do not contribute to the constant term. -/
theorem constantTerm_C_T_mul_squareInner (a : BiLaurent) :
    constantTerm (C (T 1) * squareInner a) = 0 := by
  induction a using induction_on_monomial with
  | hadd a b ha hb => rw [map_add, mul_add, map_add, ha, hb, add_zero]
  | h n p q =>
    have h : C (T 1) * (C (C n * T (2 * p)) * T q) =
        (C (C n * T (2 * p + 1)) * T q : BiLaurent) := by
      rw [T_add]
      simp only [map_mul]
      ring
    rw [squareInner_monomial, h, constantTerm_monomial, if_neg]
    omega

theorem constantTerm_negInner (a : BiLaurent) : constantTerm (negInner a) = constantTerm a := by
  obtain ⟨b, d, rfl⟩ := exists_eq_squareInner_add a
  rw [negInner_add, map_sub, map_add, constantTerm_C_T_mul_squareInner, sub_zero, add_zero]

theorem constantTerm_invertBoth (a : BiLaurent) : constantTerm (invertBoth a) = constantTerm a := by
  induction a using induction_on_monomial with
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | h n p q =>
    rw [invertBoth_monomial, constantTerm_monomial, constantTerm_monomial]
    simp

theorem squareInner_injective : Function.Injective squareInner :=
  AddMonoidAlgebra.map_injective _
    (AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ two_ne_zero))

/-- The components in the quadratic extension are unique. -/
theorem eq_zero_of_squareInner_add {b d : BiLaurent}
    (h : squareInner b + C (T 1) * squareInner d = 0) : b = 0 ∧ d = 0 := by
  have h1 := congrArg negInner h
  rw [negInner_add, map_zero] at h1
  have h2 : (2 : BiLaurent) ≠ 0 := two_ne_zero
  constructor
  · refine squareInner_injective (mul_left_cancel₀ h2 ?_)
    rw [map_zero]
    linear_combination h + h1
  · refine squareInner_injective (mul_left_cancel₀ (mul_ne_zero h2 ((isUnit_T 1).map C).ne_zero) ?_)
    rw [map_zero]
    linear_combination h - h1

/-- The coefficients of the inversion. -/
theorem coeff_invertBoth (a : BiLaurent) (q : ℤ) :
    (invertBoth a).coeff q = invert (a.coeff (-q)) := by
  change (invert (AddMonoidAlgebra.mapRingEquiv ℤ _ a)).coeff q = _
  rw [invert_apply, AddMonoidAlgebra.coeff_mapRingEquiv]
  rfl

/-- An element fixed by the inversion is its constant term, up to a sum `w + invertBoth w`. -/
theorem exists_eq_constantTerm_add {a : BiLaurent} (ha : invertBoth a = a) :
    ∃ w, a = constantTerm a + w + invertBoth w := by
  have h0 : ∀ b, invertBoth (C b) = C (invert b) := fun b ↦ by
    ext q : 1
    simp only [coeff_invertBoth, C_apply, neg_eq_zero]
    split_ifs
    exacts [rfl, map_zero _]
  have h1 : invert (a.coeff 0) = a.coeff 0 := by
    conv_rhs => rw [← ha, coeff_invertBoth, neg_zero]
  obtain ⟨v, hv⟩ := exists_eq_add_of_coeff (F := invert) (e := id) rfl 0 (fun b q ↦ by simp)
    (a := a.coeff 0 - C (constantTerm a)) (by rw [map_sub, h1, invert_C]) (fun q hq ↦ by
      obtain rfl : q = 0 := by omega
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, C_apply, if_pos rfl]
      exact sub_self _)
  obtain ⟨w, hw⟩ := exists_eq_add_of_coeff (F := invertBoth) (e := invert) (map_zero _) 0
    (fun b q ↦ by rw [coeff_invertBoth, zero_sub]) (a := a - C (a.coeff 0))
    (by rw [map_sub, h0, h1, ha]) (fun q hq ↦ by
      obtain rfl : q = 0 := by omega
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, C_apply, if_pos rfl, sub_self])
  refine ⟨w + C v, ?_⟩
  rw [map_add, h0]
  have h2 : C (a.coeff 0 - C (constantTerm a)) = (C v + C (invert v) : BiLaurent) := by
    rw [← map_add, ← hv]
  have h3 : ∀ n : ℤ, C (C n) = (n : BiLaurent) := map_intCast (C.comp C : ℤ →+* BiLaurent)
  rw [map_sub, h3] at h2
  linear_combination hw + h2

theorem invertBoth_invertBoth (a : BiLaurent) : invertBoth (invertBoth a) = a := by
  ext q : 1
  rw [coeff_invertBoth, coeff_invertBoth, neg_neg]
  exact involutive_invert _

/-- On elements fixed by the inversion the constant term is multiplicative modulo two. -/
theorem two_dvd_constantTerm_mul_sub {a b : BiLaurent} (ha : invertBoth a = a)
    (hb : invertBoth b = b) : 2 ∣ constantTerm (a * b) - constantTerm a * constantTerm b := by
  obtain ⟨w, hw⟩ := exists_eq_constantTerm_add ha
  have h : a * b = constantTerm a * b + w * b + invertBoth (w * b) := by
    rw [map_mul, hb]
    linear_combination b * hw
  refine ⟨constantTerm (w * b), ?_⟩
  rw [h, map_add, map_add, constantTerm_intCast_mul, constantTerm_invertBoth]
  ring

/-- The norm of an element over the fixed ring, times the outer variable, has an even constant
term. -/
theorem two_dvd_constantTerm_mul_negInner (a : BiLaurent) :
    2 ∣ constantTerm (T 1 * (a * negInner a)) := by
  obtain ⟨b, d, rfl⟩ := exists_eq_squareInner_add a
  have h : T 1 * ((squareInner b + C (T 1) * squareInner d) * negInner
      (squareInner b + C (T 1) * squareInner d)) =
        squareInner (C (T 0) * T 1 * b ^ 2 - C (T 1) * T 1 * d ^ 2) := by
    rw [negInner_add, map_sub, map_mul, map_mul, map_mul, map_mul, T_zero, map_one, map_one,
      squareInner_T, squareInner_C_T, map_pow, map_pow]
    ring
  rw [h, constantTerm_squareInner, map_sub]
  exact dvd_sub (two_dvd_constantTerm_mul_sq (by omega) b)
    (two_dvd_constantTerm_mul_sq (by omega) d)

theorem invertBoth_C_T : invertBoth (C (T 1)) = C (T (-1)) := by
  have h := invertBoth_monomial 1 1 0
  rwa [map_one, one_mul, one_mul, neg_zero, T_zero, mul_one, mul_one] at h

theorem invertBoth_T (q : ℤ) : invertBoth (T q) = T (-q) := by
  have h := invertBoth_monomial 1 0 q
  rwa [map_one, one_mul, one_mul, neg_zero, T_zero, map_one, one_mul, one_mul] at h

/-- The two automorphisms commute. -/
theorem negInner_invertBoth (a : BiLaurent) :
    negInner (invertBoth a) = invertBoth (negInner a) := by
  refine DFunLike.congr_fun (f := (invertBoth.trans negInner).toRingHom)
    (g := (negInner.trans invertBoth).toRingHom) (ringHom_ext_int ?_ ?_) a
  · change negInner (invertBoth (C (T 1))) = invertBoth (negInner (C (T 1)))
    rw [negInner_C_T, map_neg, invertBoth_C_T]
    have h : C (T (-1)) * C (T 1) = (1 : BiLaurent) := by rw [← map_mul, ← T_add]; rfl
    have h1 := congrArg negInner h
    rw [map_mul, negInner_C_T, map_one] at h1
    linear_combination -C (T (-1)) * h1 - negInner (C (T (-1))) * h
  · change negInner (invertBoth (T 1)) = invertBoth (negInner (T 1))
    rw [negInner_T, invertBoth_T, negInner_T]

/-- On the elements that the inversion maps to their conjugate, times the outer variable, the
constant term of the hermitian product is even. -/
theorem two_dvd_constantTerm_mul_invertBoth {a b : BiLaurent} (ha : invertBoth a = T 1 * negInner a)
    (hb : invertBoth b = T 1 * negInner b) : 2 ∣ constantTerm (a * invertBoth b) := by
  obtain ⟨w, hw⟩ := exists_eq_add_of_coeff (F := fun a : BiLaurent ↦ invertBoth (T 1 * negInner a))
    (e := fun a ↦ invert ((exists_ringEquiv_neg ℤ).choose a)) (by rw [map_zero, map_zero]) (-1)
    (fun b q ↦ by
      rw [coeff_invertBoth, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, negInner,
        AddMonoidAlgebra.coeff_mapRingEquiv, sub_eq_add_neg])
    (a := a) (by rw [← ha, invertBoth_invertBoth]) (fun q hq ↦ by omega)
  have h : a * invertBoth b = w * invertBoth b + invertBoth (negInner (w * invertBoth b)) := by
    have h1 : negInner (invertBoth b) = T 1 * b := by
      rw [hb, map_mul, negInner_T, negInner_negInner]
    have h2 : negInner w * (T 1 * b) = T 1 * negInner w * b := by ring
    rw [map_mul negInner, h1, h2, map_mul _ _ b]
    linear_combination invertBoth b * hw
  refine ⟨constantTerm (w * invertBoth b), ?_⟩
  rw [h, map_add, constantTerm_invertBoth, constantTerm_negInner, two_mul]

end HandleCalculus.Gompf
