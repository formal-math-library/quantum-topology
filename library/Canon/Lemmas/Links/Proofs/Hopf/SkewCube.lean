/-
Truncated skew polynomials, in coordinates and as a quotient of the ring of skew polynomials.
-/
import Canon.Lemmas.Hopf.Taft
import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Truncated skew polynomials

Let `σ` be an endomorphism of a commutative ring `A`. The ring `Hopf.SkewCube σ` consists of triples
of coefficients, multiplied like the expressions `a + b X + c X²` with `X a = σ(a) X` and `X³ = 0`.
Mathlib's ring `SkewPolynomial A` of skew polynomials reads `σ` from an action of `Multiplicative ℕ`
on `A`. The first ring is the quotient of the second by the two-sided ideal of `X³`.

## Main results

* `Published.Links.SkewCube.exists_ringEquiv`: the isomorphism.
* `Published.Links.SkewCube.exists_action`: every endomorphism comes from an action, so the
  isomorphism exists for every `Hopf.SkewCube σ`.
-/

open SkewPolynomial

namespace Published.Links.SkewCube

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Every endomorphism `σ` comes from an action of `Multiplicative ℕ`. -/
theorem exists_action (σ : A →ₐ[R] A) :
    ∃ _ : MulSemiringAction (Multiplicative ℕ) A, ∀ a : A, φ a = σ a :=
  ⟨.compHom A (powersHom (A →+* A) σ), DFunLike.congr_fun (pow_one (σ : A →+* A))⟩

variable {σ : A →ₐ[R] A}

/-- The power of the variable passes a coefficient through the iterated endomorphism. -/
theorem coeffHom_iterate_mul_X_pow (n : ℕ) (a : A) :
    Hopf.SkewCube.coeffHom σ (σ^[n] a) * Hopf.SkewCube.X σ ^ n =
      Hopf.SkewCube.X σ ^ n * Hopf.SkewCube.coeffHom σ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc,
      Hopf.SkewCube.X_mul_coeffHom]

variable [MulSemiringAction (Multiplicative ℕ) A]

/-- Every skew polynomial is of the form `a + b X + c X²` up to the two-sided ideal of `X³`. -/
theorem exists_sub_mem (p : SkewPolynomial A) : ∃ a b c : A,
    p - (C a + C b * X + C c * X ^ 2) ∈ TwoSidedIdeal.span {(X : SkewPolynomial A) ^ 3} := by
  induction p using SkewMonoidAlgebra.induction_on' with
  | single n a =>
    change ∃ b c d : A, monomial n.toAdd a - (C b + C c * X + C d * X ^ 2) ∈ _
    obtain _ | _ | _ | n := n.toAdd
    · exact ⟨a, 0, 0, by simp [zero_mem]⟩
    · exact ⟨0, a, 0, by rw [C_mul_X_eq_monomial]; simp [zero_mem]⟩
    · exact ⟨0, 0, a, by rw [C_mul_X_pow_eq_monomial]; simp [zero_mem]⟩
    · refine ⟨0, 0, 0, ?_⟩
      rw [← monomial_mul_X_pow n a 3]
      simp only [map_zero, zero_mul, add_zero, sub_zero]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)
  | add p q hp hq =>
    obtain ⟨a, b, c, hp⟩ := hp
    obtain ⟨a', b', c', hq⟩ := hq
    refine ⟨a + a', b + b', c + c', ?_⟩
    convert! add_mem hp hq using 1
    simp only [map_add, add_mul]
    abel

/-- The truncation of a skew polynomial, as a ring map. -/
noncomputable def truncate (h : ∀ a : A, φ a = σ a) : SkewPolynomial A →+* Hopf.SkewCube σ :=
  SkewMonoidAlgebra.liftNCRingHom (Hopf.SkewCube.coeffHom σ : A →+* Hopf.SkewCube σ)
    (powersHom _ (Hopf.SkewCube.X σ)) fun {x y} => by
      have e : y • x = σ^[y.toAdd] x := by
        rw [← funext h, φ_iterate_apply]; rfl
      simpa [e] using coeffHom_iterate_mul_X_pow y.toAdd x

/-- The truncation of a monomial. -/
theorem truncate_monomial (h : ∀ a : A, φ a = σ a) (n : ℕ) (a : A) :
    truncate h (monomial n a) = Hopf.SkewCube.coeffHom σ a * Hopf.SkewCube.X σ ^ n :=
  SkewMonoidAlgebra.liftNC_single ..

/-- The truncation of `a + b X + c X²` has the coordinates `a`, `b` and `c`. -/
theorem truncate_sum (h : ∀ a : A, φ a = σ a) (a b c : A) :
    truncate h (C a + C b * X + C c * X ^ 2) = ⟨a, b, c⟩ := by
  rw [C_mul_X_eq_monomial, C_mul_X_pow_eq_monomial, ← monomial_zero_left]
  simp only [map_add, truncate_monomial]
  ext <;> simp [pow_two]

/-- The ring `Hopf.SkewCube σ` of truncated skew polynomials is the quotient of the ring
`SkewPolynomial A` of skew polynomials by the two-sided ideal of `X³`: the class of `a + b X + c X²`
has the coordinates `a`, `b` and `c`. -/
theorem exists_ringEquiv (h : ∀ a : A, φ a = σ a) :
    ∃ e : (SkewPolynomial A ⧸ (TwoSidedIdeal.span {(X : SkewPolynomial A) ^ 3}).asIdeal) ≃+*
        Hopf.SkewCube σ,
      ∀ a b c : A, e (Ideal.Quotient.mk _ (C a + C b * X + C c * X ^ 2)) = ⟨a, b, c⟩ := by
  have hs : Function.Surjective (truncate h) := fun p => ⟨_, truncate_sum h p.c0 p.c1 p.c2⟩
  have hX : TwoSidedIdeal.span {(X : SkewPolynomial A) ^ 3} ≤ TwoSidedIdeal.ker (truncate h) := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker,
      ← monomial_one_right_eq_X_pow, truncate_monomial, Hopf.SkewCube.X_pow_three, mul_zero]
  have hk : (TwoSidedIdeal.span {(X : SkewPolynomial A) ^ 3}).asIdeal =
      RingHom.ker (truncate h) := by
    refine le_antisymm (fun p hp => (TwoSidedIdeal.mem_ker _).1 (hX hp)) fun p hp => ?_
    obtain ⟨a, b, c, hq⟩ := exists_sub_mem p
    have := (TwoSidedIdeal.mem_ker ..).1 (hX hq)
    rw [map_sub, truncate_sum, (RingHom.mem_ker ..).1 hp, zero_sub, neg_eq_zero] at this
    obtain ⟨rfl, rfl, rfl⟩ := Hopf.SkewCube.ext_iff.1 this
    simpa only [Hopf.SkewCube.zero_c0, Hopf.SkewCube.zero_c1, Hopf.SkewCube.zero_c2, map_zero,
      zero_mul, add_zero, sub_zero, TwoSidedIdeal.mem_asIdeal] using hq
  exact ⟨(Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hs), truncate_sum h⟩

end Published.Links.SkewCube
