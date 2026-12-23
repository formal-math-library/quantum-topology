import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OddForm.DiagonalValue
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.MonoidLocalization.Divisibility
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# Prime norms of quaternions over Laurent polynomials

The descent of `isDiagonalValue_of_dvd` for the norm form
`a ^ 2 - x * b ^ 2 - y * c ^ 2 + x * y * d ^ 2` over the Laurent polynomials in `x` and `y`.
-/

open LaurentPolynomial
open scoped Polynomial

namespace HandleCalculus.Gompf

variable {ι A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
  [IsDomain B] [Algebra A B] [Fintype ι]

omit [UniqueFactorizationMonoid A] in
/-- A domain is contained in its localisations that are domains. -/
theorem algebraMap_injective_of_isLocalization (M : Submonoid A) [IsLocalization M B] :
    Function.Injective (algebraMap A B) := by
  refine IsLocalization.injective (M := M) B (le_nonZeroDivisors_of_noZeroDivisors fun h0 ↦ ?_)
  have h := IsLocalization.map_units B (⟨0, h0⟩ : M)
  simp at h

/-- If the prime divisors of a diagonal form are values up to units and squares, then the same holds
over every localisation. -/
theorem isDiagonalValue_of_isLocalization (M : Submonoid A) [IsLocalization M B] {α : ι → A}
    (h : ∀ (q : A) (w : ι → A), Prime q → q ∣ ∑ i, α i * w i ^ 2 → (¬ ∀ i, q ∣ w i) →
      IsDiagonalValue α q) {β : ι → B} (hβ : ∀ i, algebraMap A B (α i) = β i) (q : B) (w : ι → B)
    (hq : Prime q) (hw : q ∣ ∑ i, β i * w i ^ 2) (hqw : ¬ ∀ i, q ∣ w i) :
    IsDiagonalValue β q := by
  let f := IsLocalization.toLocalizationMap M B
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj M q
  have h1 : Associated (f a) q := by
    rw [IsLocalization.toLocalizationMap_apply, ← has]
    exact associated_mul_unit_left q _ (IsLocalization.map_units B s)
  obtain ⟨u, p, hu, hp, rfl⟩ :=
    f.eq_isUnit_map_mul_irreducible_of_irreducible_map (h1.symm.irreducible hq.irreducible)
  have h2 : Associated (algebraMap A B p) q := by
    rw [map_mul] at h1
    exact (associated_unit_mul_right _ _ hu).trans h1
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M w
  choose v hv using hb
  have hb := IsLocalization.map_units B b
  simp only [Algebra.smul_def] at hv
  obtain ⟨r, g, z, hg, hz⟩ : IsDiagonalValue α p := by
    refine h p v hp.prime ?_ fun hpv ↦ hqw fun i ↦ ?_
    · have h3 : f p ∣ f (∑ i, α i * v i ^ 2) := by
        refine (h2.dvd.trans (hw.mul_left (algebraMap A B b ^ 2))).trans (dvd_of_eq ?_)
        rw [IsLocalization.toLocalizationMap_apply, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, hv, hβ]
        ring
      obtain ⟨m, hm, hpm⟩ := f.map_dvd_map.1 h3
      refine (hp.prime.dvd_or_dvd hpm).resolve_left fun h ↦ hq.not_isUnit ?_
      exact h2.isUnit (isUnit_of_dvd_unit (map_dvd (algebraMap A B) h)
        (IsLocalization.map_units B ⟨m, hm⟩))
    · exact h2.symm.dvd.trans (hb.dvd_mul_left.1 (hv i ▸ map_dvd (algebraMap A B) (hpv i)))
  obtain ⟨e, he⟩ := h2
  refine ⟨Units.map (algebraMap A B).toMonoidHom r * e⁻¹, algebraMap A B g,
    fun i ↦ algebraMap A B (z i),
    (map_ne_zero_iff _ (algebraMap_injective_of_isLocalization M)).2 hg, ?_⟩
  have h3 := congrArg (algebraMap A B) hz
  simp only [map_mul, map_pow, map_sum, hβ] at h3
  rw [← h3, ← he, Units.val_mul]
  change algebraMap A B r * (e⁻¹ : Bˣ) * (algebraMap A B p * e) * _ = _
  linear_combination algebraMap A B r * algebraMap A B p * algebraMap A B g ^ 2 * e.inv_mul

/-- The Laurent polynomials over a factorial domain are factorial. -/
instance (k : Type*) [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k] :
    UniqueFactorizationMonoid k[T;T⁻¹] :=
  .of_isLocalization (Submonoid.powers (Polynomial.X : k[X])) _

omit [UniqueFactorizationMonoid A] in
/-- If a diagonal form has no zeros, then it has none over a localisation. -/
theorem eq_zero_of_isLocalization (M : Submonoid A) [IsLocalization M B] {α : ι → A}
    (h : ∀ w : ι → A, ∑ i, α i * w i ^ 2 = 0 → w = 0) {β : ι → B}
    (hβ : ∀ i, algebraMap A B (α i) = β i) (w : ι → B) (hw : ∑ i, β i * w i ^ 2 = 0) : w = 0 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M w
  choose v hv using hb
  simp only [Algebra.smul_def] at hv
  have h1 : v = 0 := by
    refine h v (algebraMap_injective_of_isLocalization (B := B) M ?_)
    rw [map_zero, ← mul_zero (algebraMap A B b ^ 2), ← hw, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, hv, hβ]
    ring
  funext i
  rw [Pi.zero_apply, ← (IsLocalization.map_units B b).mul_right_eq_zero, ← hv, h1, Pi.zero_apply,
    map_zero]

omit [UniqueFactorizationMonoid A] in
/-- If a diagonal form over a domain has no zeros, then neither has the form `q v - T * q w` over
the Laurent polynomials. -/
theorem eq_zero_of_sum_eq_T_mul_sum {α : ι → A} (hα : ∀ w : ι → A, ∑ i, α i * w i ^ 2 = 0 → w = 0)
    {v w : ι → A[T;T⁻¹]} (h : ∑ i, C (α i) * v i ^ 2 = T 1 * ∑ i, C (α i) * w i ^ 2) :
    v = 0 ∧ w = 0 := by
  have h1 := eq_zero_of_isLocalization (B := A[T;T⁻¹]) (Submonoid.powers Polynomial.X)
    (α := Sum.elim (fun i ↦ Polynomial.C (α i)) fun i ↦ -(Polynomial.X * Polynomial.C (α i)))
    (fun w hw ↦ by
      obtain ⟨h3, h4⟩ := eq_zero_of_sum_eq_X_mul_sum hα (v := fun i ↦ w (.inl i))
        (w := fun i ↦ w (.inr i)) (by
          rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hw, Fintype.sum_sum_type,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Sum.elim_inl, Sum.elim_inr]
          ring)
      funext i
      obtain i | i := i
      exacts [congrFun h3 i, congrFun h4 i])
    (β := Sum.elim (fun i ↦ C (α i)) fun i ↦ -(T 1 * C (α i)))
    (by rintro (i | i) <;> simp [algebraMap_eq_toLaurent]) (Sum.elim v w) (by
      rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
      rw [← h, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring)
  exact ⟨funext fun i ↦ congrFun h1 (.inl i), funext fun i ↦ congrFun h1 (.inr i)⟩

/-- The form `a ^ 2 - T * b ^ 2` over the Laurent polynomials has no zeros. -/
theorem eq_zero_of_sum_elim_eq_zero {k : Type*} [CommRing k] [IsDomain k]
    (w : Unit ⊕ Unit → k[T;T⁻¹])
    (hw : ∑ i, (Sum.elim 1 fun _ ↦ -T 1 : Unit ⊕ Unit → k[T;T⁻¹]) i * w i ^ 2 = 0) : w = 0 := by
  obtain ⟨h2, h3⟩ := eq_zero_of_sum_eq_T_mul_sum (A := k) (α := fun _ : Unit ↦ 1) (fun w hw ↦
    funext fun i ↦ by simpa using hw) (v := fun i ↦ w (.inl i)) (w := fun i ↦ w (.inr i))
      (by simpa [add_neg_eq_zero] using hw)
  funext i
  obtain i | i := i
  exacts [congrFun h2 i, congrFun h3 i]

/-- The norm of quaternions over the Laurent polynomials has no zeros. -/
theorem eq_zero_of_norm_eq_zero {k : Type*} [CommRing k] [IsDomain k] {a b c d : k[T;T⁻¹][T;T⁻¹]}
    (h : a ^ 2 - C (T 1) * b ^ 2 - T 1 * c ^ 2 + C (T 1) * T 1 * d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨h2, h3⟩ := eq_zero_of_sum_eq_T_mul_sum eq_zero_of_sum_elim_eq_zero
    (v := Sum.elim (fun _ ↦ a) fun _ ↦ b) (w := Sum.elim (fun _ ↦ c) fun _ ↦ d) (by
      simp
      linear_combination h)
  exact ⟨congrFun h2 (.inl ()), congrFun h2 (.inr ()), congrFun h3 (.inl ()), congrFun h3 (.inr ())⟩

/-- The norm of quaternions is multiplicative. -/
theorem exists_norm_mul {B : Type*} [CommRing B] (x y a b c d a' b' c' d' : B) :
    ∃ a₁ b₁ c₁ d₁, a₁ ^ 2 - x * b₁ ^ 2 - y * c₁ ^ 2 + x * y * d₁ ^ 2 =
      (a ^ 2 - x * b ^ 2 - y * c ^ 2 + x * y * d ^ 2) *
        (a' ^ 2 - x * b' ^ 2 - y * c' ^ 2 + x * y * d' ^ 2) :=
  ⟨a * a' + x * b * b' + y * c * c' - x * y * d * d', a * b' + b * a' - y * c * d' + y * d * c',
    a * c' + c * a' + x * b * d' - x * d * b', a * d' + d * a' + b * c' - c * b', by ring⟩

/-- `IsQuaternionNorm f` means that `f` is, up to a square, the norm of a quaternion over the
Laurent polynomials in two variables. -/
def IsQuaternionNorm (f : ℤ[T;T⁻¹][T;T⁻¹]) : Prop :=
  ∃ g a b c d, g ≠ 0 ∧
    f * g ^ 2 = a ^ 2 - C (T 1) * b ^ 2 - T 1 * c ^ 2 + C (T 1) * T 1 * d ^ 2

/-- Norms of quaternions up to squares are closed under products. -/
theorem IsQuaternionNorm.mul {f f' : ℤ[T;T⁻¹][T;T⁻¹]} (hf : IsQuaternionNorm f)
    (hf' : IsQuaternionNorm f') : IsQuaternionNorm (f * f') := by
  obtain ⟨g, a, b, c, d, hg, h⟩ := hf
  obtain ⟨g', a', b', c', d', hg', h'⟩ := hf'
  obtain ⟨a₁, b₁, c₁, d₁, h₁⟩ := exists_norm_mul (C (T 1)) (T 1) a b c d a' b' c' d'
  exact ⟨g * g', a₁, b₁, c₁, d₁, mul_ne_zero hg hg', by rw [h₁, ← h, ← h']; ring⟩

/-- **Theorem.** A prime Laurent polynomial that divides a norm of quaternions, but not the
quaternion, is a norm up to a unit and a square. -/
theorem exists_isQuaternionNorm_of_dvd {q a b c d : ℤ[T;T⁻¹][T;T⁻¹]} (hq : Prime q)
    (h : q ∣ a ^ 2 - C (T 1) * b ^ 2 - T 1 * c ^ 2 + C (T 1) * T 1 * d ^ 2)
    (hn : ¬ (q ∣ a ∧ q ∣ b ∧ q ∣ c ∧ q ∣ d)) : ∃ u, IsUnit u ∧ IsQuaternionNorm (u * q) := by
  let x : ℤ[T;T⁻¹][X] := Polynomial.C (T 1)
  have h1 := isDiagonalValue_of_isLocalization (B := ℤ[T;T⁻¹]) (Submonoid.powers Polynomial.X)
    (isDiagonalValue_of_dvd (A := ℤ) (ι := Unit) (α := 1) (fun w hw ↦ funext fun i ↦ by
      simpa using hw) ⟨1, by simp⟩ (fun q w hq hw hqw ↦
        absurd (fun i ↦ hq.dvd_of_dvd_pow (by simpa using hw)) hqw) rfl fun v w ↦
          ⟨Sum.elim (fun _ ↦ v (.inl ()) * w (.inl ()) + Polynomial.X * (v (.inr ()) * w (.inr ())))
            fun _ ↦ v (.inl ()) * w (.inr ()) + v (.inr ()) * w (.inl ()), by simp; ring⟩)
    (β := Sum.elim 1 fun _ ↦ -T 1) (by rintro (i | i) <;> simp [algebraMap_eq_toLaurent])
  have h2 := isDiagonalValue_of_isLocalization (B := ℤ[T;T⁻¹][T;T⁻¹])
    (Submonoid.powers Polynomial.X) (isDiagonalValue_of_dvd eq_zero_of_sum_elim_eq_zero
      ⟨Sum.elim 1 0, by simp⟩ h1 rfl fun v w ↦ by
        obtain ⟨a, b, c, d, h⟩ := exists_norm_mul x Polynomial.X (v (.inl (.inl ())))
          (v (.inl (.inr ()))) (v (.inr (.inl ()))) (v (.inr (.inr ()))) (w (.inl (.inl ())))
          (w (.inl (.inr ()))) (w (.inr (.inl ()))) (w (.inr (.inr ())))
        refine ⟨Sum.elim (Sum.elim (fun _ ↦ a) fun _ ↦ b) (Sum.elim (fun _ ↦ c) fun _ ↦ d), ?_⟩
        simp
        linear_combination h)
    (β := Sum.elim (Sum.elim 1 fun _ ↦ -(C (T 1) : ℤ[T;T⁻¹][T;T⁻¹]))
      (Sum.elim (fun _ ↦ -T 1) fun _ ↦ C (T 1) * T 1))
    (by rintro ((i | i) | (i | i)) <;> simp [algebraMap_eq_toLaurent]) q
    (Sum.elim (Sum.elim (fun _ ↦ a) fun _ ↦ b) (Sum.elim (fun _ ↦ c) fun _ ↦ d)) hq
  obtain ⟨u, g, z, hg, hz⟩ := h2 (by convert h using 1; simp; ring) fun h ↦
      hn ⟨h (.inl (.inl ())), h (.inl (.inr ())), h (.inr (.inl ())), h (.inr (.inr ()))⟩
  refine ⟨u, u.isUnit, g, z (.inl (.inl ())), z (.inl (.inr ())), z (.inr (.inl ())),
    z (.inr (.inr ())), hg, hz.trans ?_⟩
  simp
  ring

end HandleCalculus.Gompf
