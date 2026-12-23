/-
The numbers with copies of a surface of genus two grow as soon as one of them is not zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckRates

/-!
# Growth of numbers with copies of a surface

Let four further copies of the surface of one neck of genus two multiply the numbers by `R` or `-R`.
Then eight further copies of any surface of genus two multiply them by `R ^ 2`, whatever the labels
of the surface are.  So the numbers grow like the powers of the fourth root of `R`, if one of them
is not zero.

## Main results

* `FurtherProofs.PropertyP.HasTrades.apply_places_add_nine`
* `FurtherProofs.PropertyP.HasTrades.hasGrowth_places`
-/

open Asymptotics Filter Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- Sequences in which every step of length `p` is a multiplication with one constant. -/
theorem hasGrowth_of_add {u : ℕ → ℂ} {c : ℂ} {r : ℝ} {p : ℕ} (hr : 0 < r) (hp : p ≠ 0)
    (hc : ‖c‖ = r ^ p) (h : ∀ m, u (m + p + 1) = c * u (m + 1)) {m : ℕ} (hm : u (m + 1) ≠ 0) :
    HasGrowth r u := fun s hs hsr h1 => by
  have h3 (j : ℕ) : u (m + p * j + 1) = c ^ j * u (m + 1) := by
    induction j with
    | zero => simp
    | succ j ih => rw [mul_add_one, ← add_assoc, h, ih, pow_succ', mul_assoc]
  have h4 : (fun j : ℕ => (r ^ p) ^ j) =O[atTop] fun j => (s ^ p) ^ j := by
    have h5 := h1.comp_tendsto (tendsto_atTop_mono (fun j : ℕ => show j ≤ m + p * j + 1 by
      nlinarith [Nat.pos_of_ne_zero hp]) tendsto_id)
    refine (IsBigO.of_bound ‖u (m + 1)‖⁻¹ (.of_forall fun j => ?_)).trans (h5.trans
      (IsBigO.of_bound (s ^ (m + 1)) (.of_forall fun j => ?_)))
    · rw [Function.comp_apply, h3, norm_mul, norm_pow c, hc, mul_comm ‖u (m + 1)‖⁻¹, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hm), mul_one, Real.norm_of_nonneg (by positivity)]
    · rw [Function.comp_apply, add_right_comm, pow_add, pow_mul, norm_mul,
        Real.norm_of_nonneg (by positivity)]
  exact isLittleO_irrefl (Eventually.frequently (.of_forall fun j => pow_ne_zero j
    (pow_ne_zero p hr.ne'))) (h4.trans_isLittleO
      (isLittleO_pow_pow_of_lt_left (by positivity) (pow_lt_pow_left₀ hsr hs hp)))

variable {n : Counting} (ht : HasTrades n) (hn : IsInvariant n) (hv : VanishesOnTori n)
  {B : BandedSurface} {R : ℚ} (hB : B.neck.HasRate n R) (hR : R ≠ 0) {K : SurfaceNeck}
  (hK : K.complexity = 2) {X : TwistedSpace} {k : K.piece → X.toPiece} (hk : Piece.IsPart k)
  {u : K → ℍ[ℝ]} (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu1 : ∀ s, u s * u s = -1)
  (huk : Piece.CarriesField k (fun x => u (K.base x).2) X.complexField) (hX : X.IsConnected)
  {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlk : ∀ p ∈ l, Disjoint p.zeros (range k))

include ht hn hv hB hR hK hu hu1 huk hX hl hlk

/-- **Eight further copies** of any surface of genus two. -/
theorem HasTrades.apply_places_add_nine (m : ℕ) :
    (n X (K.places hk (m + 9) ++ l) : ℂ) = R ^ 2 * n X (K.places hk (m + 1) ++ l) := by
  have h1 : rateSums R 2 = rateSet R := by
    ext r
    have h2 := mem_rateSums (R := R) (k := 1) (r := r)
    rw [Nat.cast_one, mul_one] at h2
    rw [h2]
    exact ⟨fun ⟨s, hs, h3⟩ => by simpa [← h3] using hs 0, fun h => ⟨fun _ => r, by simpa, by simp⟩⟩
  have h2 := ht.sequenceForm_eq_zero hn hv hB hR hk hu hu1 huk hX hl hlk (Polynomial.X ^ m)
  have h3 : Polynomial.X * (Polynomial.X ^ 8 - Polynomial.C ((R : ℂ) ^ 2)) * Polynomial.X ^ m =
      Polynomial.X ^ (m + 9) - (R : ℂ) ^ 2 • Polynomial.X ^ (m + 1) := by
    rw [Polynomial.smul_eq_C_mul]
    ring
  rw [hK, h1, prod_rateSet hR, h3, map_sub, map_smul, sequenceForm_X_pow, sequenceForm_X_pow,
    sub_eq_zero, smul_eq_mul] at h2
  exact h2

/-- **The numbers grow** with the copies of the surface, if one of them is not zero. -/
theorem HasTrades.hasGrowth_places {m : ℕ} (hm : n X (K.places hk (m + 1) ++ l) ≠ 0) :
    HasGrowth (topRate R) fun q => n X (K.places hk q ++ l) := by
  refine hasGrowth_of_add (p := 8) (topRate_pos hR) (by norm_num) ?_
    (ht.apply_places_add_nine hn hv hB hR hK hk hu hu1 huk hX hl hlk) (Int.cast_ne_zero.2 hm)
  rw [topRate, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), norm_pow, Complex.norm_ratCast]
  norm_num

end FurtherProofs.PropertyP
