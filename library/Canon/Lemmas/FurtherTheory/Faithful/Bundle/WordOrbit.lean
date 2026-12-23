/-
The two-form of a word along the orbits of the conjugations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.WordForm

/-!
# The two-form of a word along a conjugation

The two-form of the relator of a surface group on a family of homomorphisms to a Banach algebra,
along a vector that comes from a conjugation, is the pairing of the conjugating element with the
logarithmic derivatives of the value at the relator.

## Main definitions and results

* `FurtherTheory.Faithful.logPair`: the pairing.
* `FurtherTheory.Faithful.wordForm_surfaceWord_of_coboundary`: the two-form of the relator.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {𝔸 P S : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
  {ρ : P → FreeGroup S →* 𝔸} {p v : P} {T : 𝔸}
  (hρ : ∀ x, DifferentiableAt ℝ (fun q => ρ q x) p)
  (hv : ∀ x, variation ρ p v x = T - ρ p x * T * ρ p x⁻¹)

/-- The pairing of an element of an algebra with the two logarithmic derivatives of the value at an
element of the group. -/
def logPair (τ : 𝔸 →L[ℝ] ℝ) (ρ : P → FreeGroup S →* 𝔸) (T : 𝔸) (p w : P) (x : FreeGroup S) : ℝ :=
  τ (T * variation ρ p w x) + τ (T * (ρ p x⁻¹ * variation ρ p w x * ρ p x))

include hρ in
/-- The pairing at the inverse of an element. -/
theorem logPair_inv (w : P) (x : FreeGroup S) :
    logPair τ ρ T p w x⁻¹ = -logPair τ ρ T p w x := by
  have h : ρ p x * (ρ p x⁻¹ * variation ρ p w x * ρ p x) * ρ p x⁻¹ = variation ρ p w x := by
    rw [← mul_assoc, ← mul_assoc, map_mul_map_inv, one_mul, mul_assoc, map_mul_map_inv, mul_one]
  rw [logPair, logPair, variation_inv w (hρ x) (hρ x⁻¹), inv_inv]
  simp only [mul_neg, neg_mul, map_neg, h]
  ring

include hτ in
/-- The two-form of a pair of elements along a conjugation. -/
theorem trace_conj_pair {X X' Y Y' : 𝔸} (hX : X' * X = 1) (a b : 𝔸) :
    τ ((T - X * T * X') * (a + X * b * X')) - τ (a * (T - X * Y * T * (Y' * X'))) =
      τ (T * (a + X * b * X')) + τ (T * (Y' * X' * (a + X * b * X') * (X * Y))) -
        (τ (T * a) + τ (T * (X' * a * X))) - (τ (T * b) + τ (T * (Y' * b * Y))) := by
  have e1 : τ (X * T * X' * a) = τ (T * (X' * a * X)) := by
    rw [mul_assoc, mul_assoc, hτ]
    simp only [mul_assoc]
  have e2 : X * T * X' * (X * b * X') = X * (T * b * X') := by
    simp only [mul_assoc, ← mul_assoc X' X, hX, one_mul]
  have e3 : τ (X * (T * b * X')) = τ (T * b) := by rw [hτ, mul_assoc, hX, mul_one]
  have e4 : τ (a * (X * Y * T * (Y' * X'))) = τ (T * (Y' * X' * a * (X * Y))) := by
    have h : X * Y * T * (Y' * X') * a = X * Y * (T * (Y' * X') * a) := by simp only [mul_assoc]
    rw [hτ, h, hτ]
    simp only [mul_assoc]
  have e5 : Y' * X' * (X * b * X') * (X * Y) = Y' * b * Y := by
    simp only [mul_assoc, ← mul_assoc X' X, hX, one_mul]
  simp only [sub_mul, mul_sub, mul_add, add_mul, map_sub, map_add, e1, e2, e3, e4, e5]
  linarith [hτ a T]

include hτ hρ hv in
/-- The two-form of a word along a vector that comes from a conjugation. -/
theorem wordForm_of_coboundary (L : List (S × Bool)) (w : P) :
    wordForm τ ρ L p v w = logPair τ ρ T p w (FreeGroup.mk L) -
      (L.map fun y => logPair τ ρ T p w (FreeGroup.mk [y])).sum := by
  induction L using List.reverseRecOn with
  | nil =>
    have h : variation ρ p w 1 = 0 := by simp [variation]
    simp [wordForm, logPair, ← FreeGroup.one_eq_mk, h]
  | append_singleton L y ih =>
    rw [wordForm_concat, ih, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← FreeGroup.mul_mk]
    generalize FreeGroup.mk L = x, FreeGroup.mk [y] = y
    have h := trace_conj_pair (T := T) hτ (map_inv_mul_map (ρ p) x) (Y := ρ p y) (Y' := ρ p y⁻¹)
      (variation ρ p w x) (variation ρ p w y)
    rw [hv, hv, logPair, logPair, logPair, variation_mul w (hρ x) (hρ y), mul_inv_rev,
      map_mul (ρ p), map_mul (ρ p)]
    linarith

/-- The two-form of the relator of a surface group along a vector that comes from a conjugation. -/
theorem wordForm_surfaceWord_of_coboundary {g : ℕ} {ρ : P → FreeGroup (Fin g × Fin 2) →* 𝔸}
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hρ : ∀ x, DifferentiableAt ℝ (fun q => ρ q x) p)
    (hv : ∀ x, variation ρ p v x = T - ρ p x * T * ρ p x⁻¹) (w : P) :
    wordForm τ ρ (FlatConnection.surfaceWord g) p v w =
      logPair τ ρ T p w (FreeGroup.mk (FlatConnection.surfaceWord g)) := by
  have hi : ∀ x : Fin g × Fin 2, logPair τ ρ T p w (FreeGroup.mk [(x, false)]) =
      -logPair τ ρ T p w (FreeGroup.mk [(x, true)]) := fun x => logPair_inv hρ w (FreeGroup.of x)
  have h : ∀ L : List (Fin g), ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map fun y =>
        logPair τ ρ T p w (FreeGroup.mk [y])).sum = 0 := fun L => by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp [hi]
  rw [wordForm_of_coboundary hτ hρ hv, FlatConnection.surfaceWord, h, sub_zero]

end FurtherTheory.Faithful
