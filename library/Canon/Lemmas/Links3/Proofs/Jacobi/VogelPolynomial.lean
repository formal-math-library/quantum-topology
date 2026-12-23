import Canon.Lemmas.Jacobi.VogelPolynomial
import Canon.Lemmas.Links3.Proofs.Jacobi.DetectedElement
import Canon.Published3.Jacobi.VogelOmega
import Canon.Published3.Jacobi.VogelPolynomial

/-!
# Vogel's polynomial

The proofs write Vogel's element `ω` and his polynomial in `t`, `x₃`, `x₅`.  The first is three
times the official element `ω` of the algebra `Λ`.  The official polynomial is written in the three
parameters `a`, `b`, `c` of a Lie superalgebra; there the polynomial of the proofs is a multiple of
it, with more zeros.  At the elements `t`, `x₃`, `x₅` of `Λ` the polynomial of the proofs gives an
element that only the Lie superalgebras `D(2,1;α)` detect.

## Main results

* `Published3.Links.VogelPolynomial.vogelW_eq`
* `Published3.Links.VogelPolynomial.vogelPoly_eq_mul_vogelPolynomial`
* `Published3.Links.VogelPolynomial.exists_vogelPoly_eq_zero`
* `Published3.Links.VogelPolynomial.isDetectedOnlyByDTwoOne_vogelPoly`
-/

namespace Published3.Links.VogelPolynomial

open _root_.Jacobi MvPolynomial

/-- **Vogel's element `ω`.**  The polynomial of the proofs at the elements `t` and `x₃` of Vogel's
algebra `Λ` is three times the official element `ω`. -/
theorem vogelW_eq : vogelW (⟨vogelT, Diagram.triangle_cls_mem_lambda⟩ : Lambda)
    ⟨vogelX 3, vogelX_mem_lambda 3⟩ = 3 * Published3.Jacobi.vogelOmega := by
  have h (y : Lambda) : 2 * y = 3 * ((2 / 3 : ℚ) • y) := by
    rw [← map_ofNat (algebraMap ℚ Lambda) 2, ← map_ofNat (algebraMap ℚ Lambda) 3,
      ← Algebra.smul_def, ← Algebra.smul_def, smul_smul]
    norm_num
  rw [vogelW, Published3.Jacobi.vogelOmega, h, nsmul_eq_mul, Nat.cast_ofNat]

variable {K : Type*} [Field K]

/-- The value of the official polynomial. -/
theorem aeval_vogelPolynomial (a b c : K) {t : K} (ht : t = a + b + c) :
    aeval ![a, b, c] (Published3.Jacobi.vogelPolynomial K) =
      (t + a) * (t + b) * (t + c) * ((a + b) * (b + c) * (c + a)) *
        ((a + 2 * b) * (a + 2 * c) * (b + 2 * a) * (b + 2 * c) * (c + 2 * a) * (c + 2 * b)) *
        ((3 * a - 2 * t) * (3 * b - 2 * t) * (3 * c - 2 * t)) := by
  have h (f : Fin 3 × Fin 3 → K) : ∏ p ∈ Finset.univ.offDiag, f p =
      f (0, 1) * f (0, 2) * f (1, 0) * f (1, 2) * f (2, 0) * f (2, 1) := by
    rw [show (Finset.univ : Finset (Fin 3)).offDiag =
      {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)} by decide]
    simp [mul_assoc]
  have h1 : t - a = b + c := by rw [ht]; ring
  have h2 : t - b = c + a := by rw [ht]; ring
  have h3 : t - c = a + b := by rw [ht]; ring
  simp only [Published3.Jacobi.vogelPolynomial, map_mul, map_prod, map_add, map_sub, aeval_X,
    map_ofNat, h, Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← ht, h1, h2, h3]
  rw [mul_rotate (a + b)]

/-- **Vogel's polynomial.**  At the characters of `t`, `x₃`, `x₅` for a Lie superalgebra with the
parameters `a`, `b`, `c` the polynomial of the proofs is the official one times
`3 ^ 11 ω ^ 5 (10 t ^ 3 - 9 ω)`. -/
theorem vogelPoly_eq_mul_vogelPolynomial (h2 : (2 : K) ≠ 0) (a b c : K) {t ω σ : K}
    (ht : t = a + b + c) (hω : ω = (t + a) * (t + b) * (t + c))
    (hσ : σ = a * b + b * c + c * a + 2 * t ^ 2) :
    vogelPoly t (4 * t ^ 3 - 3 / 2 * ω) (12 * t ^ 5 - 17 / 2 * t ^ 2 * ω + 3 / 2 * σ * ω) =
      3 ^ 11 * ω ^ 5 * (10 * t ^ 3 - 9 * ω) *
        aeval ![a, b, c] (Published3.Jacobi.vogelPolynomial K) := by
  have h3 : 2 * t * σ - 2 * t ^ 3 - ω = (a + b) * (b + c) * (c + a) := by
    subst hσ hω ht
    exact vogelPoly_slFactor_eq a b c
  have h4 := vogelPoly_ospFactor_eq a b c
  have h5 := vogelPoly_exceptionalFactor_eq a b c
  rw [← ht, ← hω, ← hσ] at h4 h5
  rw [vogelPoly_eq _ _ _ h2, aeval_vogelPolynomial a b c ht, ← hω, h3, h4, h5]
  generalize (a + b) * (b + c) * (c + a) = s₁
  generalize (a + 2 * b) * (a + 2 * c) * (b + 2 * a) * (b + 2 * c) * (c + 2 * a) * (c + 2 * b) = s₂
  generalize (3 * a - 2 * t) * (3 * b - 2 * t) * (3 * c - 2 * t) = s₃
  ring

/-- The polynomial of the proofs has more zeros than the official one: it vanishes for the
parameters `-10`, `1`, `3`, where `10 t ^ 3 = 9 ω`. -/
theorem exists_vogelPoly_eq_zero : ∃ a b c t ω σ : ℚ, t = a + b + c ∧
    ω = (t + a) * (t + b) * (t + c) ∧ σ = a * b + b * c + c * a + 2 * t ^ 2 ∧
    vogelPoly t (4 * t ^ 3 - 3 / 2 * ω) (12 * t ^ 5 - 17 / 2 * t ^ 2 * ω + 3 / 2 * σ * ω) = 0 ∧
    aeval ![a, b, c] (Published3.Jacobi.vogelPolynomial ℚ) ≠ 0 := by
  refine ⟨-10, 1, 3, _, _, _, rfl, rfl, rfl, ?_, ?_⟩
  · rw [vogelPoly_eq_mul_vogelPolynomial two_ne_zero (-10) 1 3 rfl rfl rfl]
    norm_num
  · rw [aeval_vogelPolynomial _ _ _ rfl]
    norm_num

open LieSuperalgebraB in
/-- For a basic simple metrized Lie superalgebra, the character of the polynomial of the proofs at
the elements `t`, `x₃`, `x₅` of `Λ` is `3 ^ 11` times that of the element `vogelU`. -/
theorem vogelCharacter_vogelPoly_eq_mul [IsAlgClosed K] [CharZero K] [Algebra ℚ K] {L : Type*}
    [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
    (hg : g.IsBasicSimple) (hB : g.IsMetrized B) :
    g.vogelCharacter B (vogelPoly Lambda.T (Lambda.X 3) (Lambda.X 5)) =
      3 ^ 11 * g.vogelCharacter B Lambda.vogelU :=
  have := hg.1
  (vogelCharacter_vogelPoly hB hg.2.1 _ _ _).trans
    (three_pow_mul_vogelCharacter_vogelU hB hg.2.1).symm

universe u

/-- Among the basic simple Lie superalgebras only those of the family `D(2,1;α)` detect the value
of the polynomial of the proofs at the elements `t`, `x₃`, `x₅` of Vogel's algebra `Λ`. -/
theorem isDetectedOnlyByDTwoOne_vogelPoly (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra ℚ K] :
    LieSuper.IsDetectedOnlyByDTwoOne K (vogelPoly Lambda.T (Lambda.X 3) (Lambda.X 5)) := by
  obtain ⟨h, L, _, _, g, B, α, hg, hB, hD, hne⟩ :=
    DetectedElement.isDetectedOnlyByDTwoOne_vogelU K
  refine ⟨fun L _ _ g B hg hB hD => ?_, L, _, _, g, B, α, hg, hB, hD, ?_⟩
  · rw [vogelCharacter_vogelPoly_eq_mul hg hB, h L g B hg hB hD, mul_zero]
  · rw [vogelCharacter_vogelPoly_eq_mul hg hB]
    exact mul_ne_zero (pow_ne_zero _ three_ne_zero) hne

end Published3.Links.VogelPolynomial
