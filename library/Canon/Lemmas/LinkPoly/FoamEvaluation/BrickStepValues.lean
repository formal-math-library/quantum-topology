/-
The weights of coloured steps with two pigments at given variables.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovieWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepRing

/-!
# The values of the weights of steps with two pigments

With two pigments the weight of a step is a sign times a power of the difference of the two
variables, and both exponents can be read off the heights round the brick.

* `GlFoam.specialValue_stepWeight`: the value of the weight of a step.
-/

namespace GlFoam

open MvPolynomial (X)

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}

/-- The difference of the two variables has a value other than zero. -/
theorem isSpecialUnit_X_sub_X (hφ : φ (X 0) ≠ φ (X 1)) :
    IsSpecialUnit φ (algebraMap (MvPolynomial (Fin 2) ℤ) (RatFunInt 2) (X 0 - X 1)) :=
  IsSpecialUnit.of_polynomial (by rwa [map_sub, sub_ne_zero])

/-- The value of an inverse. -/
theorem IsSpecialUnit.specialValue_inv {N : ℕ} {g : MvPolynomial (Fin N) ℤ →+* K} {x : RatFunInt N}
    (hx : IsSpecialUnit g x) : specialValue g x⁻¹ = (specialValue g x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h0 : x ≠ 0 := by
    rintro rfl
    exact hx.2 (by simpa using specialValue_algebraMap g 0)
  rw [← specialValue_mul hx.inv.1 hx.1, inv_mul_cancel₀ h0]
  simpa using specialValue_algebraMap g 1

/-- The value of an integral power. -/
theorem IsSpecialUnit.specialValue_zpow {N : ℕ} {g : MvPolynomial (Fin N) ℤ →+* K} {x : RatFunInt N}
    (hx : IsSpecialUnit g x) (n : ℤ) : specialValue g (x ^ n) = specialValue g x ^ n := by
  cases n with
  | ofNat n => simpa using specialValue_pow hx.1 n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, (hx.pow _).specialValue_inv, specialValue_pow hx.1]

namespace Brick

/-- The value of a signed power of the difference of two variables. -/
theorem specialValue_signedPower (hφ : φ (X 0) ≠ φ (X 1)) (s : ℤ) (q : Fin 2 → Fin 2 → ℤ) :
    specialValue φ (signedPower s q) = (-1) ^ s * (φ (X 0) - φ (X 1)) ^ (-q 0 1) := by
  have hpairs : pigmentPairs 2 = {(0, 1)} := by decide
  have h := isSpecialUnit_X_sub_X hφ
  rw [signedPower, hpairs, Finset.prod_singleton, specialValue_mul
    (IsSpecialUnit.neg_one.zpow s).1 (h.zpow _).1, IsSpecialUnit.neg_one.specialValue_zpow,
    h.specialValue_zpow, specialValue_algebraMap, map_sub]
  congr 2
  simpa using specialValue_algebraMap φ (-1)

/-- The part of a step in the exponents from the ring of heights. -/
theorem stepTurn_eq_ringTurn {p : ℤ × ℤ} {g g' : ℤ × ℤ →₀ ℤ} {G : Fin 6 → ℤ} {x x' c : ℤ}
    (hG : ∀ k, g (hexNeighbour p k) = G k + c) (h : g p = x + c) (h' : g' p = x' + c) :
    stepTurn p g g' = ringTurn G x x' := by
  rw [← ringTurn_add G x x' c, stepTurn, ringTurn, legCount_eq, Finset.card_filter, h, h']
  simp only [hG]

/-- **The value of the weight of a step** with two pigments, from the heights round the brick up to
a constant for the first pigment and an even one for the second. -/
theorem specialValue_stepWeight (hφ : φ (X 0) ≠ φ (X 1)) {p : ℤ × ℤ} {b a : Fin 2 → ℤ × ℤ →₀ ℤ}
    {G F : Fin 6 → ℤ} {g f g' f' c d : ℤ}
    (ha : ∀ q k, a q (hexNeighbour p k) = b q (hexNeighbour p k))
    (hG : ∀ k, b 0 (hexNeighbour p k) = G k + c) (hF : ∀ k, b 1 (hexNeighbour p k) = F k + 2 * d)
    (hg : b 0 p = g + c) (hf : b 1 p = f + 2 * d) (hg' : a 0 p = g' + c)
    (hf' : a 1 p = f' + 2 * d) :
    specialValue φ (stepWeight p b a) = (-1) ^ (ringTurn G g g' + ringEuler G F g f g' f') *
      (φ (X 0) - φ (X 1)) ^ (-ringTurn (fun k => G k - F k) (g - f) (g' - f')) := by
  have hpairs : pigmentPairs 2 = {(0, 1)} := by decide
  have h₁ : stepTurn p (b 0 - b 1) (a 0 - a 1) =
      ringTurn (fun k => G k - F k) (g - f) (g' - f') :=
    stepTurn_eq_ringTurn (c := c - 2 * d) (fun k => by rw [Finsupp.sub_apply, hG, hF]; ring)
      (by rw [Finsupp.sub_apply, hg, hf]; ring) (by rw [Finsupp.sub_apply, hg', hf']; ring)
  have h₂ : oddStepEuler p (b 0) (b 1) (a 0) (a 1) = ringEuler G F g f g' f' := by
    simp only [oddStepEuler_eq_ringEuler (ha 0) (ha 1), hG, hF, hg, hf, hg', hf', ringEuler_add]
  have h₃ : stepSign p b a = ringTurn G g g' + ringEuler G F g f g' f' +
      2 * stepTurn p (b 1) (a 1) := by
    rw [stepSign, hpairs, Finset.sum_singleton, Fin.sum_univ_two, h₂,
      stepTurn_eq_ringTurn hG hg hg']
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    ring
  rw [stepWeight, specialValue_signedPower hφ, h₁, h₃, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
    zpow_mul]
  norm_num

end Brick

end GlFoam
