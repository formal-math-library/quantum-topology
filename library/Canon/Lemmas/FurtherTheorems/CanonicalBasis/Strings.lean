import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Characterisation
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Realisation

/-!
# Recognising the canonical basis by its strings

For a Cartan datum that is not symmetric, Lusztig's ring of classes of perverse sheaves with an
automorphism has a basis up to signs only, and products with divided powers need not be positive.
He fixes the signs by the strings: for an element `p` of the basis that is no sum of products
`D (i, m) x` with `m > 0`, and `n ≥ 0`, the basis contains an element that differs from `D (i, n) p`
by a sum of products `D (i, m) x` with `m > n`. A ring with these properties is the integral form of
`f`, and its basis the canonical basis, for every Cartan datum.

## Main results

* `FurtherTheorems.CanonicalBasis.mem_signedBasis_iff`: the signed basis.
* `FurtherTheorems.CanonicalBasis.exists_ringEquiv_canonicalBasis_of_strings`: the canonical basis.
-/

open scoped LaurentPolynomial RatFunc

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB KLRAlgebra LaurentPolynomial

variable {I : Type*} {C : CartanDatum I}

/-- The signed basis consists of the elements of any canonical basis up to signs and their
opposites. -/
theorem mem_signedBasis_iff {S : Set (LusztigAlgebraB C)} (hS : IsCanonicalBasisUpToSign C S)
    {x : LusztigAlgebraB C} : x ∈ signedBasis C ↔ x ∈ S ∨ -x ∈ S := by
  have hneg : ∀ {y : LusztigAlgebraB C}, -y ∈ signedBasis C → y ∈ signedBasis C := by
    rintro y ⟨⟨ν, hν⟩, hA, hbar, hform⟩
    refine ⟨⟨ν, (Submodule.neg_mem_iff _).1 hν⟩, neg_mem_iff.1 hA, by simpa using hbar, ?_⟩
    rintro _ rfl _ rfl
    simpa using hform _ rfl _ rfl
  have hmem : ∀ {y}, y ∈ S → y ∈ signedBasis C := by
    intro y hy
    obtain ⟨e, he⟩ := hS.exists_equiv_eq_or_eq_neg (isCanonicalBasisUpToSign_canonicalBasis C)
    have h := canonicalBasis_subset_signedBasis C (e ⟨y, hy⟩).2
    rcases he ⟨y, hy⟩ with h' | h' <;> rw [h'] at h
    exacts [h, hneg h]
  refine ⟨fun hx => ?_, fun h => h.elim hmem fun h => hneg (hmem h)⟩
  obtain ⟨b, hb, rfl | rfl⟩ := hS.exists_eq_or_eq_neg hx.2.1 hx.2.2.1 hx.2.2.2
  exacts [Or.inl hb, Or.inr ((neg_neg b).symm ▸ hb)]

variable {K : Type*} [Ring K]

/-- Under an isomorphism of the integral form onto a ring, a sum of products of the images of the
`θ_i^(m)`, `m > n`, with elements of the ring is the image of a multiple `θ_i^(n+1) y`. -/
theorem exists_symm_apply_eq_theta_pow_mul {γ : integralForm C ≃+* K} (i : I) (n : ℕ) {u : K}
    (hu : u ∈ AddSubgroup.closure {v | ∃ m > n, ∃ x, v = γ (dividedPower C (i, m)) * x}) :
    ∃ y, (γ.symm u : LusztigAlgebraB C) = theta C i ^ (n + 1) * y := by
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨m, hm, x, rfl⟩ := hu
    have h := qFactorial_smul_dividedPower _ (theta C i)
      (qFactorial_X_pow_ne_zero (C.d_pos i) m)
    refine ⟨(qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) m)⁻¹ •
      (theta C i ^ (m - (n + 1)) * γ.symm x), ?_⟩
    rw [map_mul, γ.symm_apply_apply, mul_smul_comm, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (show n + 1 ≤ m from hm), ← h, smul_mul_assoc,
      inv_smul_smul₀ (qFactorial_X_pow_ne_zero (C.d_pos i) m)]
    rfl
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨y + z, by rw [map_add, Subalgebra.coe_add, hy, hz, mul_add]⟩
  | neg a _ ha =>
    obtain ⟨y, hy⟩ := ha
    exact ⟨-y, by rw [map_neg, Subalgebra.coe_neg, hy, mul_neg]⟩

variable [Algebra ℤ[T;T⁻¹] K]

open Classical in
/-- **A ring with a basis like Lusztig's has the canonical basis**, for every Cartan datum and a
ring `K` with the data of `exists_ringEquiv_isCanonicalBasisUpToSign`. Let `P` contain `1`, and for
each `p` in `P` that is no sum of products `D (i, m) x` with `m > 0`, and `n ≥ 0`, an element that
differs from `D (i, n) p` by a sum of products `D (i, m) x` with `m > n`. Then `K` is the integral
form of `f` and `P` its canonical basis. -/
theorem exists_ringEquiv_canonicalBasis_of_strings {b : K →+* K} {B : K →+ K →+ LaurentSeries ℤ}
    {D : I × ℕ → K} {P : Set K}
    (hl : ∀ (n : ℤ) (x y : K), B ((T n : ℤ[T;T⁻¹]) • x) y = HahnSeries.single n 1 * B x y)
    (hr : ∀ (n : ℤ) (x y : K), B x ((T n : ℤ[T;T⁻¹]) • y) = HahnSeries.single n 1 * B x y)
    (hb : ∀ (f : ℤ[T;T⁻¹]) (x : K), b (f • x) = invert f • b x)
    (hfac : ∀ i n, (qFactorial ((isUnit_T 1).unit ^ C.d i) n : ℤ[T;T⁻¹]) • D (i, n) = D (i, 1) ^ n)
    (hgen : Algebra.adjoin ℤ[T;T⁻¹] (Set.range D) = ⊤)
    (hform : ∀ u v : List I, HahnSeries.mapRingHom (Int.castRingHom ℚ)
        (B (u.map fun i => D (i, 1)).prod (v.map fun i => D (i, 1)).prod) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v)))
    (hD : ∀ p, b (D p) = D p) (hfix : ∀ p ∈ P, b p = p) (hspan : Submodule.span ℤ[T;T⁻¹] P = ⊤)
    (horth : ∀ p ∈ P, ∀ p' ∈ P, (∀ N < 0, (B p p').coeff N = 0) ∧
      (B p p').coeff 0 = if p = p' then 1 else 0)
    (hone : 1 ∈ P)
    (hstring : ∀ i n, ∀ p ∈ P, p ∉ AddSubgroup.closure {v | ∃ m > 0, ∃ x, v = D (i, m) * x} →
      ∃ p' ∈ P, p' - D (i, n) * p ∈ AddSubgroup.closure {v | ∃ m > n, ∃ x, v = D (i, m) * x}) :
    ∃ γ : integralForm C ≃+* K,
      (∀ (s : laurentSubalgebra ℤ ℚ) (x), γ (s • x) = laurentEquiv.symm s • γ x) ∧
      (∀ p, γ (dividedPower C p) = D p) ∧
      ∀ x : integralForm C, (x : LusztigAlgebraB C) ∈ canonicalBasis C ↔ γ x ∈ P := by
  obtain ⟨γ, hγ, h1, hS⟩ :=
    exists_ringEquiv_isCanonicalBasisUpToSign hl hr hb hfac hgen hform hD hfix hspan horth
  simp only [← h1] at hstring
  have h := eq_canonicalBasis_iff.2 ⟨hS, ⟨1, hone, by simp⟩, ?_⟩
  · refine ⟨γ, hγ, h1, fun x => ?_⟩
    rw [← h]
    exact ⟨fun ⟨p, hp, h⟩ => (γ.symm_apply_eq.1 (Subtype.ext h)) ▸ hp,
      fun h => ⟨γ x, h, by simp⟩⟩
  · rintro i n _ ⟨p, hp, rfl⟩ hi
    obtain ⟨p', hp', h'⟩ := hstring i n p hp fun h0 => hi (by
      simpa using exists_symm_apply_eq_theta_pow_mul i 0 h0)
    obtain ⟨y, hy⟩ := exists_symm_apply_eq_theta_pow_mul i n h'
    refine ⟨_, ⟨p', hp', rfl⟩, y, hy ▸ ?_⟩
    rw [map_sub, map_mul, γ.symm_apply_apply]
    rfl

end FurtherTheorems.CanonicalBasis
