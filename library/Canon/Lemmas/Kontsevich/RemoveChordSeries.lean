import Canon.Lemmas.Jacobi.RemoveChordWords
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.StringLinkTerms

/-!
# Removing a chord from the series of the Kontsevich integral

The removal of a chord from the series `exp (w Θ / 2)` multiplies the preceding term by `w / 2`,
and it kills every power of the inverse of the integral of the hump. So framing a strand adds
`w / 2` to the scalar by which the removal of a chord on this strand acts, and normalising a
strand changes nothing.

## Main results

* `Kontsevich.stringLinkIntegral.removeChord_frame`, `removeChord_normalize`: the two rules.
-/

noncomputable section

open Jacobi ChordDiagram

namespace Jacobi

variable {k : Type*} [CommRing k] [Invertible (2 : k)]

/-- All terms of the series are killed by the removal of a chord. -/
def IsRemovalKilled (x : Space.Completed k 1) : Prop :=
  ∀ d, TangleSpace.removeChord circle_ne_circledAsterisk () ()
    (ofChordSpace k (x d : ChordDiagram.Space k 1)) = 0

/-- The removal of a chord kills the unit. -/
theorem removeChord_closed_one :
    TangleSpace.removeChord circle_ne_circledAsterisk () () (1 : ClosedSpace k) = 0 :=
  TangleSpace.removeChord_of_empty circle_ne_circledAsterisk () ()

/-- A product of series killed by the removal is killed by it. -/
theorem IsRemovalKilled.mul {x y : Space.Completed k 1} (hx : IsRemovalKilled x)
    (hy : IsRemovalKilled y) : IsRemovalKilled (x * y) := fun d => by
  rw [Space.Completed.mul_apply, map_sum, map_sum]
  exact Finset.sum_eq_zero fun p _ => by
    rw [ofChordSpace_mul, removeChord_closed_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- The unit series is killed by the removal. -/
theorem isRemovalKilled_one : IsRemovalKilled (1 : Space.Completed k 1) := fun d => by
  rw [Space.Completed.one_apply]
  split_ifs
  · rw [ofChordSpace_one, removeChord_closed_one]
  · rw [map_zero, map_zero]

/-- Powers of a series killed by the removal are killed by it. -/
theorem IsRemovalKilled.pow {x : Space.Completed k 1} (hx : IsRemovalKilled x) (n : ℕ) :
    IsRemovalKilled (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isRemovalKilled_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- The inverse of a series with unit leading term killed by the removal is killed by it. -/
theorem IsRemovalKilled.ringInverse {x : Space.Completed k 1}
    (h0 : (x 0 : ChordDiagram.Space k 1) = 1) (hx : IsRemovalKilled x) :
    IsRemovalKilled (Ring.inverse x) := fun d => by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hu : IsUnit x := Space.Completed.isUnit_of_apply_zero x h0
    have h1 : ((Ring.inverse x * x) d : ChordDiagram.Space k 1) =
        ((1 : Space.Completed k 1) d : ChordDiagram.Space k 1) := by
      rw [Ring.inverse_mul_cancel x hu]
    rw [Space.Completed.mul_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (add_zero d) :
        (d, 0) ∈ Finset.antidiagonal d), h0, mul_one] at h1
    rw [eq_sub_of_add_eq h1, map_sub, map_sub, isRemovalKilled_one, zero_sub, map_sum, map_sum,
      Finset.sum_eq_zero, neg_zero]
    intro p hp
    have hp2 : p.2 ≠ 0 := by
      intro h
      apply (Finset.mem_erase.mp hp).1
      have := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      ext <;> simp_all
    have hp1 : p.1 < d := by
      have := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      omega
    rw [ofChordSpace_mul, removeChord_closed_mul, hx, ih p.1 hp1, zero_mul, mul_zero, add_zero]

end Jacobi

namespace Kontsevich

namespace stringLinkIntegral

open TangleSpace

variable {m : ℕ}

/-- The removal of a chord kills every power of the inverse of the integral of the hump. -/
theorem removeChord_humpPower (n e : ℕ) :
    removeChord circle_ne_circledAsterisk () () (humpPower n e) = 0 := by
  unfold humpPower
  rw [← framedIntegral_knot_zero]
  refine IsRemovalKilled.pow (IsRemovalKilled.ringInverse (framedIntegral_apply_zero hump 0)
    fun d => ?_) n e
  rw [framedIntegral_knot_zero]
  exact removeChord_ofChordSpace_unframedSection _

/-- The removal of a chord lowers the degree of `exp (w Θ / 2)` and multiplies by `w / 2`. -/
theorem removeChord_framingFactor_succ (w : ℤ) (e : ℕ) :
    removeChord circle_ne_circledAsterisk () () (framingFactor w (e + 1)) =
      ((w : ℂ) / 2) • framingFactor w e := by
  have hcode : IsCode (![[0, 0]] : Fin 1 → List ℕ) := by decide
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ofChordSpace ℂ (Space.of ℂ (OnCircles.mk ![[0, 0]] hcode)) := ⟨_, rfl⟩
  have h1 : removeChord circle_ne_circledAsterisk () () θ = 1 := by
    rw [hθ, ofChordSpace_of_mk, removeChord_of_chordTangle]
    have ht : ((![[0, 0]] : Fin 1 → List ℕ) 0).toFinset = {0} := rfl
    rw [ht, Finset.sum_singleton]
    exact (congrArg _ (chordTangle_eq_of_eq (rfl : _ = ([] : List ℕ)) _
      (fun a ha => absurd ha List.not_mem_nil))).trans
        (Jacobi.of_chordTangle_nil (k := ℂ) fun a ha => absurd ha List.not_mem_nil)
  have hpow : ∀ n, ofChordSpace ℂ (Space.of ℂ (OnCircles.mk ![[0, 0]] hcode) ^ n) = θ ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, ofChordSpace_one]
    | succ n ih => rw [pow_succ, pow_succ, ofChordSpace_mul, ih, hθ]
  have hrm : ∀ n : ℕ, removeChord circle_ne_circledAsterisk () () (θ ^ (n + 1)) =
      ((n + 1 : ℕ) : ℂ) • θ ^ n := by
    intro n
    induction n with
    | zero => rw [pow_one, h1, Nat.cast_one, one_smul, pow_zero]
    | succ n ih =>
      rw [pow_succ, removeChord_closed_mul, ih, h1, smul_mul_assoc, ← pow_succ, mul_one,
        Nat.cast_succ (n + 1), add_smul, one_smul]
  have hf : ∀ n, framingFactor w n = (((w : ℂ) / 2) ^ n / (n.factorial : ℂ)) • θ ^ n := fun n => by
    rw [← hpow, ← map_smul]
    rfl
  rw [hf, hf, map_smul, hrm, smul_smul, smul_smul]
  congr 1
  have h : ((e + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr e.succ_ne_zero
  have h' : (e.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr e.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

/-- The removal of a chord kills the term of degree zero of `exp (w Θ / 2)`. -/
theorem removeChord_framingFactor_zero (w : ℤ) :
    removeChord circle_ne_circledAsterisk () () (framingFactor w 0) = 0 := by
  rw [framingFactor_apply_zero, removeChord_closed_one]

variable {hκ : ∀ _ : Fin m, SiteKind.interval ≠ SiteKind.circledAsterisk}
  {y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)} {a b : Fin m} {δ : ℂ}

/-- **Framing the strand `i` adds `w / 2` to the action of removing a chord on this strand.** -/
theorem removeChord_frame (i : Fin m) (w : ℤ) (hy0 : removeChord hκ a b (y 0) = 0)
    (hy : ∀ e, removeChord hκ a b (y (e + 1)) = δ • y e) :
    removeChord hκ a b (frame i w y 0) = 0 ∧
      ∀ d, removeChord hκ a b (frame i w y (d + 1)) =
        ((if a = i ∧ b = i then (w : ℂ) / 2 else 0) + δ) • frame i w y d := by
  have hD : ∀ x z, removeChord hκ a b (connSum ℂ _ i (Or.inl rfl) x z) =
      connSum ℂ _ i (Or.inl rfl)
          (((if a = i ∧ b = i then (1 : ℂ) else 0) •
            removeChord circle_ne_circledAsterisk () ()) x) z +
        connSum ℂ _ i (Or.inl rfl) x (removeChord hκ a b z) := fun x z => by
    rw [removeChord_connSum hκ circle_ne_circledAsterisk i (Or.inl rfl), LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply]
  refine ⟨?_, fun d => ?_⟩
  · simp [frame, removeChord_connSum hκ circle_ne_circledAsterisk, hy0,
      removeChord_framingFactor_zero]
  · refine map_sum_antidiagonal_of_derivation _ _ _ _ hD
      (by rw [LinearMap.smul_apply, removeChord_framingFactor_zero, smul_zero]) hy0 (fun e => ?_)
      hy d
    rw [LinearMap.smul_apply, removeChord_framingFactor_succ, smul_smul]
    split_ifs <;> simp

/-- **Normalising a strand does not change the action of removing a chord.** -/
theorem removeChord_normalize (i : Fin m) (n : ℕ) (hy0 : removeChord hκ a b (y 0) = 0)
    (hy : ∀ e, removeChord hκ a b (y (e + 1)) = δ • y e) :
    removeChord hκ a b (normalize i n y 0) = 0 ∧
      ∀ d, removeChord hκ a b (normalize i n y (d + 1)) = δ • normalize i n y d := by
  have hD : ∀ x z, removeChord hκ a b (connSum ℂ _ i (Or.inl rfl) x z) =
      connSum ℂ _ i (Or.inl rfl)
          (((if a = i ∧ b = i then (1 : ℂ) else 0) •
            removeChord circle_ne_circledAsterisk () ()) x) z +
        connSum ℂ _ i (Or.inl rfl) x (removeChord hκ a b z) := fun x z => by
    rw [removeChord_connSum hκ circle_ne_circledAsterisk i (Or.inl rfl), LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply]
  refine ⟨?_, fun d => ?_⟩
  · simp [normalize, removeChord_connSum hκ circle_ne_circledAsterisk, hy0,
      removeChord_humpPower]
  · rw [← zero_add δ]
    exact map_sum_antidiagonal_of_derivation _ _ _ _ hD
      (by rw [LinearMap.smul_apply, removeChord_humpPower, smul_zero]) hy0
      (fun e => by rw [LinearMap.smul_apply, removeChord_humpPower, smul_zero, zero_smul]) hy d

end stringLinkIntegral

end Kontsevich
