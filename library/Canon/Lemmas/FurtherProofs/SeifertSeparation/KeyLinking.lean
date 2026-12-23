/-
The keys of the key chain are not linked with each other.
-/
import Canon.Lemmas.Knot.KeyChainRound
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The linking numbers of the keys

A key bounds a disc in a half-plane through the vertical axis, and different keys lie in different
half-planes.

## Main result

* `FurtherProofs.SeifertSeparation.linkingNumber_keyChain_succ_succ`: two keys have linking
  number zero.
-/

open Knot

namespace FurtherProofs.SeifertSeparation

/-- Points of the plane at positive distances in the same direction have angles that differ by a
multiple of `2π`. -/
theorem exists_int_of_direction_eq {a b θ φ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a * Real.cos θ = b * Real.cos φ) (hs : a * Real.sin θ = b * Real.sin φ) :
    ∃ k : ℤ, θ - φ = k * (2 * Real.pi) := by
  have h1 : (a : ℂ) * Complex.exp (θ * Complex.I) = b * Complex.exp (φ * Complex.I) :=
    Complex.ext (by simpa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using hc)
      (by simpa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using hs)
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
    mul_one, Complex.norm_of_nonneg ha.le, Complex.norm_of_nonneg hb.le] at h2
  rw [h2] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hb.ne') h1)
  refine ⟨k, ?_⟩
  have h3 := congrArg Complex.im hk
  simp at h3
  linarith

/-- **Two keys of the key chain have linking number zero.** -/
theorem linkingNumber_keyChain_succ_succ {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (keyChain n).linkingNumber i.succ j.succ = 0 := by
  have h0 : linkingIntegral (keyChain n i.succ) (keyChain n j.succ) = 0 := by
    refine linkingIntegral_eq_zero_of_disc (((keyChain n).contDiff i.succ).of_le ENat.LEInfty.out)
      ((keyChain n).periodic i.succ) (((keyChain n).contDiff j.succ).of_le ENat.LEInfty.out)
      (D := fun w : ℂ => !₂[(1 + 1 / 2 * w.re) * Real.cos (2 * Real.pi * (j : ℕ) / n),
        (1 + 1 / 2 * w.re) * Real.sin (2 * Real.pi * (j : ℕ) / n), -(1 / 2 * w.im)])
      (by fun_prop) (fun t => ?_) fun w hw => ?_
    · change _ = HopfChainWitness.meridian (2 * Real.pi * (j : ℕ) / n) (1 / 2) (-t)
      ext k
      fin_cases k <;> simp [HopfChainWitness.meridian, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    · rintro ⟨s, hs⟩
      change HopfChainWitness.meridian (2 * Real.pi * (i : ℕ) / n) (1 / 2) (-s) = _ at hs
      have hw1 : -1 ≤ w.re := by
        have := Complex.abs_re_le_norm w
        rw [mem_closedBall_zero_iff] at hw
        linarith [neg_abs_le w.re]
      obtain ⟨k, hk⟩ := exists_int_of_direction_eq (a := 1 + 1 / 2 * Real.cos (-s))
        (b := 1 + 1 / 2 * w.re) (by linarith [Real.neg_one_le_cos (-s)]) (by linarith)
        (congrArg (fun x => x 0) hs) (congrArg (fun x => x 1) hs)
      exact hij (KeyChainRound.eq_of_angle_sub_eq (k := k) hk)
  rw [Link.linkingNumber_of_ne _ fun h => hij (Fin.succ_injective n h), h0, zero_div, round_zero]

end FurtherProofs.SeifertSeparation
