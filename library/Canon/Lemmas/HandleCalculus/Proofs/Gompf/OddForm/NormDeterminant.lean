import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OddForm.ConstantTerm
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OddForm.PrimeSupport
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OddForm.StableSpan

/-!
# Determinants that are norms of quaternions

The square of the inner variable `t`, and the outer variable `c`, generate the Laurent polynomials
fixed by the automorphism `σ` that changes the sign of `t`. A semilinear map of square `c` makes a
module over the Laurent polynomials a module over quaternions, with `t` as another generator. So the
determinant of a stable family is a product of norms of quaternions.
-/

open LaurentPolynomial Module
open scoped Polynomial

namespace HandleCalculus.Gompf

/-- Divisibility can be tested after squaring the inner variable. -/
theorem squareInner_dvd_iff {a b : BiLaurent} : squareInner a ∣ squareInner b ↔ a ∣ b := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, map_dvd squareInner⟩
  obtain ⟨d, e, rfl⟩ := exists_eq_squareInner_add c
  refine ⟨d, sub_eq_zero.1 (eq_zero_of_squareInner_add (d := -(a * e)) ?_).1⟩
  rw [map_sub, map_neg, map_mul, map_mul, hc]
  ring

/-- A Laurent polynomial is prime if it is so after squaring the inner variable. -/
theorem prime_of_prime_squareInner {q : BiLaurent} (hq : Prime (squareInner q)) : Prime q := by
  refine ⟨fun h ↦ hq.ne_zero (by rw [h, map_zero]), fun h ↦ hq.not_isUnit (h.map squareInner),
    fun a b h ↦ ?_⟩
  rw [← squareInner_dvd_iff, map_mul] at h
  exact (hq.dvd_or_dvd h).imp squareInner_dvd_iff.1 squareInner_dvd_iff.1

/-- A unit is, up to the inner variable, a polynomial in its square. -/
theorem exists_eq_squareInner_of_isUnit {u : BiLaurent} (hu : IsUnit u) :
    ∃ v, u = squareInner v ∨ u = C (T 1) * squareInner v := by
  obtain ⟨a, q, ha, rfl⟩ := exists_eq_C_mul_T_of_isUnit hu
  obtain ⟨n, p, -, rfl⟩ := exists_eq_C_mul_T_of_isUnit ha
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' p
  · exact ⟨_, .inl (squareInner_monomial n m q).symm⟩
  · refine ⟨C (C n * T m) * T q, .inr ?_⟩
    rw [squareInner_monomial, T_add]
    simp only [map_mul]
    ring

/-- An element that `negInner` preserves up to a unit is a polynomial in the square of the inner
variable, up to a unit. -/
theorem exists_associated_squareInner {a : BiLaurent} (ha : Associated a (negInner a)) :
    ∃ q, Associated a (squareInner q) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨b, d, rfl⟩ := exists_eq_squareInner_add a
  rw [negInner_add] at hu
  obtain ⟨v, hv | hv⟩ := exists_eq_squareInner_of_isUnit u.isUnit
  all_goals rw [hv] at hu
  · obtain ⟨h1, h2⟩ := eq_zero_of_squareInner_add (b := b * (v - 1)) (d := d * (v + 1)) (by
      simp only [map_add, map_sub, map_mul, map_one]
      linear_combination hu)
    obtain rfl | hb := eq_or_ne b 0
    · refine ⟨d, ?_⟩
      rw [map_zero, zero_add]
      exact associated_unit_mul_left _ _ ((isUnit_T 1).map C)
    · refine ⟨b, ?_⟩
      rw [sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hb), one_add_one_eq_two] at h2
      rw [(mul_eq_zero.1 h2).resolve_right two_ne_zero, map_zero, mul_zero, add_zero]
  · obtain ⟨h1, h2⟩ := eq_zero_of_squareInner_add (b := C (T 1) * (d * v) - b) (d := b * v + d) (by
      simp only [map_add, map_sub, map_mul, squareInner_C_T]
      linear_combination hu)
    have h3 : b * (1 + C (T 1) * v ^ 2) = 0 := by
      linear_combination C (T 1) * v * h2 - h1
    obtain rfl | hb := eq_or_ne b 0
    · refine ⟨0, ?_⟩
      rw [zero_mul, zero_add] at h2
      rw [h2, map_zero, mul_zero, add_zero]
    · have h4 := (mul_eq_zero.1 h3).resolve_left hb
      refine absurd (two_dvd_of_two_dvd_norm (a := 1) (b := v) (c := 0) (d := 0) ⟨1, ?_⟩).1
        fun h ↦ prime_two.not_isUnit (isUnit_of_dvd_one h)
      linear_combination -h4

variable {a : BiLaurent} {R : Type*} [CommRing R] [IsDomain R] [Algebra BiLaurent R]
  [IsLocalization (coprimeSubmonoid a) R]

variable (a R) in
/-- The elements that are, up to a unit, norms of quaternions in the square of the inner variable,
with prime divisors among those of `a`. -/
def normSubmonoid : Submonoid R where
  carrier := {r | ∃ N : BiLaurent, IsQuaternionNorm N ∧ (∀ p, Prime p → p ∣ squareInner N → p ∣ a) ∧
    Associated r (algebraMap BiLaurent R (squareInner N))}
  one_mem' := ⟨1, ⟨1, 1, 0, 0, 0, one_ne_zero, by ring⟩, fun p hp h ↦
    (hp.not_isUnit (isUnit_of_dvd_one (by rwa [map_one] at h))).elim, by rw [map_one, map_one]⟩
  mul_mem' := by
    rintro r r' ⟨N, hN, hNa, hr⟩ ⟨N', hN', hNa', hr'⟩
    refine ⟨N * N', hN.mul hN', fun p hp h ↦ ?_, by rw [map_mul, map_mul]; exact hr.mul_mul hr'⟩
    rw [map_mul] at h
    exact (hp.dvd_or_dvd h).elim (hNa p hp) (hNa' p hp)

/-- The norm of a prime element over the fixed ring is a norm of quaternions. -/
theorem mul_mem_normSubmonoid (ha : negInner a = a) {σ : R ≃+* R}
    (hσ : ∀ b, σ (algebraMap BiLaurent R b) = algebraMap BiLaurent R (negInner b)) {p : R}
    (hp : Prime p) :
    p * σ p ∈ normSubmonoid a R := by
  obtain ⟨q, hq, hqa, hqp⟩ := exists_prime_algebraMap_dvd (a := a) hp.not_isUnit hp.ne_zero
  have h1 := (prime_algebraMap hq hqa).associated_of_dvd hp hqp
  obtain ⟨b, d, hbd⟩ := exists_eq_squareInner_add q
  have h2 : squareInner (b ^ 2 - C (T 1) * d ^ 2) = q * negInner q := by
    rw [hbd, negInner_add, map_sub, map_mul, map_pow, map_pow, squareInner_C_T]
    ring
  refine ⟨b ^ 2 - C (T 1) * d ^ 2, ⟨1, b, d, 0, 0, one_ne_zero, by ring⟩, fun p' hp' h ↦ ?_, ?_⟩
  · rw [h2] at h
    exact (hp'.dvd_or_dvd h).elim (fun h ↦ h.trans hqa) fun h ↦ h.trans (ha ▸ map_dvd negInner hqa)
  · rw [h2, map_mul, ← hσ]
    exact (h1.mul_mul (h1.map σ)).symm

/-- A prime element `p` that the automorphism preserves is a norm of quaternions up to a unit if the
outer variable is a norm modulo `p`. -/
theorem mem_normSubmonoid (ha : negInner a = a) {σ : R ≃+* R}
    (hσ : ∀ b, σ (algebraMap BiLaurent R b) = algebraMap BiLaurent R (negInner b)) {p r : R}
    (hp : Prime p) (hpσ : Associated (σ p) p) (hpr : p ∣ algebraMap BiLaurent R (T 1) - σ r * r) :
    p ∈ normSubmonoid a R := by
  obtain ⟨q, hq, hqa, hqp⟩ := exists_prime_algebraMap_dvd (a := a) hp.not_isUnit hp.ne_zero
  have h1 := (prime_algebraMap hq hqa).associated_of_dvd hp hqp
  have h2 : Associated (algebraMap BiLaurent R q) (algebraMap BiLaurent R (negInner q)) := by
    rw [← hσ]
    exact h1.trans (hpσ.symm.trans (h1.map σ).symm)
  obtain ⟨q', hq'⟩ := exists_associated_squareInner (associated_of_dvd_dvd
    (dvd_of_algebraMap_dvd (a := a) hq.ne_zero (fun _ _ h ↦ h.trans hqa) h2.dvd)
    (dvd_of_algebraMap_dvd (a := a) ((map_ne_zero_iff _ negInner.injective).2 hq.ne_zero)
      (fun _ _ h ↦ h.trans (ha ▸ map_dvd negInner hqa)) h2.symm.dvd))
  obtain ⟨⟨b, s, hs⟩, h⟩ := IsLocalization.surj (coprimeSubmonoid a) r
  obtain ⟨b₀, b₁, rfl⟩ := exists_eq_squareInner_add b
  obtain ⟨s₀, s₁, hs₀⟩ := exists_eq_squareInner_add s
  have h3 : q ∣ squareInner (T 1 * (s₀ ^ 2 - C (T 1) * s₁ ^ 2) - (b₀ ^ 2 - C (T 1) * b₁ ^ 2)) := by
    refine dvd_of_algebraMap_dvd (a := a) (R := R) hq.ne_zero (fun _ _ h ↦ h.trans hqa)
      ((h1.dvd.trans hpr).trans ⟨algebraMap BiLaurent R s * σ (algebraMap BiLaurent R s), ?_⟩)
    replace h : r * algebraMap BiLaurent R s =
      algebraMap BiLaurent R (squareInner b₀ + C (T 1) * squareInner b₁) := h
    have h4 := congrArg σ h
    rw [map_mul, hσ, hσ, negInner_add] at h4
    have h5 : squareInner (T 1 * (s₀ ^ 2 - C (T 1) * s₁ ^ 2) - (b₀ ^ 2 - C (T 1) * b₁ ^ 2)) =
        T 1 * (s * negInner s) - (squareInner b₀ + C (T 1) * squareInner b₁) *
          (squareInner b₀ - C (T 1) * squareInner b₁) := by
      rw [hs₀, negInner_add]
      simp only [map_sub, map_mul, map_pow, squareInner_C_T, squareInner_T]
      ring
    rw [h5, map_sub, map_mul, map_mul, map_mul _ (_ + _), ← h4, ← h, hσ]
    ring
  obtain ⟨u, hu, hN⟩ := exists_isQuaternionNorm_of_dvd (q := q') (a := b₀) (b := b₁) (c := s₀)
    (d := s₁) (prime_of_prime_squareInner (hq'.prime hq)) (by
      rw [← squareInner_dvd_iff, ← dvd_neg, ← map_neg]
      refine hq'.symm.dvd.trans (h3.trans (dvd_of_eq (congrArg squareInner ?_)))
      ring) fun ⟨_, _, h₀, h₁⟩ ↦ hs.2 q hq hqa (by
        rw [hs₀]
        exact dvd_add (hq'.dvd.trans (map_dvd squareInner h₀))
          (.mul_left (hq'.dvd.trans (map_dvd squareInner h₁)) _))
  have h4 : Associated q (squareInner (u * q')) := by
    rw [map_mul]
    exact hq'.trans (associated_unit_mul_left _ _ (hu.map squareInner)).symm
  exact ⟨u * q', hN, fun p' _ h ↦ h.trans (h4.symm.dvd.trans hqa), h1.symm.trans (h4.map _)⟩

/-- **Theorem.** Let `y` be a semilinear map of a free module whose square is multiplication by the
outer variable, and let `x i` be elements, as many as the rank, whose span is stable under `y`.
Their determinant is a norm of quaternions up to a unit. -/
theorem det_mem_normSubmonoid [IsPrincipalIdealRing R] (ha : negInner a = a) {σ : R ≃+* R}
    (hσ : ∀ b, σ (algebraMap BiLaurent R b) = algebraMap BiLaurent R (negInner b)) {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup K] [Module R K] (b : Basis ι R K)
    (y : K →ₛₗ[(σ : R →+* R)] K) (hy : ∀ v, y (y v) = algebraMap BiLaurent R (T 1) • v)
    (x : ι → K) (hx : b.det x ≠ 0)
    (hyx : ∀ i, y (x i) ∈ Submodule.span R (Set.range x)) : b.det x ∈ normSubmonoid a R := by
  refine b.det_mem_of_semilinear ((isUnit_T 1).map _) y hy _ (fun u hu ↦ ?_)
    (fun _ ↦ mul_mem_normSubmonoid ha hσ) (fun _ _ ↦ mem_normSubmonoid ha hσ) x hx hyx
  obtain ⟨N, hN, hNa, h⟩ := (normSubmonoid a R).one_mem
  exact ⟨N, hN, hNa, (associated_one_iff_isUnit.2 hu).trans h⟩

end HandleCalculus.Gompf
