import Canon.Lemmas.JonesCounting.TwelfthRootValue
import Canon.QuantumInvariant.MOO

/-!
# The Gauss sum modulo three of a link diagram

`JonesCounting.gaussThreeOf` reads a sign and an exponent from the word of a link diagram. They are
those of the official Gauss sum `MurakamiOhtsukiOkada.gaussSum` at `N = 3` of the signed Laplacian
of the checkerboard graph, which is a sign times a power of `1 + 2 ω`, for a primitive cube root of
unity `ω`.
-/

open Diagram JonesCounting LinkPoly

namespace Published2.Links.GaussSum

/-- A power of a cube root of unity depends on the exponent modulo three only. -/
theorem zpow_eq_pow_val {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (z : ℤ) :
    ω ^ z = ω ^ (z : ZMod 3).val := by
  have h3 : ω ^ (3 : ℤ) = 1 := by
    rw [zpow_ofNat]
    linear_combination (ω - 1) * hω
  have h0 : ω ≠ 0 := by
    rintro rfl
    simp at hω
  rw [← zpow_natCast, ZMod.val_intCast, Nat.cast_ofNat]
  conv_lhs => rw [← Int.emod_add_mul_ediv z 3]
  rw [zpow_add₀ h0, zpow_mul, h3, one_zpow, mul_one]

/-- The official Gauss sum at `N = 3` as a sum over vectors of integers modulo three. -/
theorem gaussSum_three_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {ω : ℂ}
    (hω : ω ^ 2 + ω + 1 = 0) :
    MurakamiOhtsukiOkada.gaussSum 3 ω A = ∑ y : Fin n → ZMod 3,
      ω ^ (y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod 3)).mulVec y).val := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [zpow_eq_pow_val hω]
  congr 2
  simp [dotProduct, Matrix.mulVec]

/-- **The sign and the exponent of the Gauss sum modulo three.** For every word of an oriented link
diagram, the official Gauss sum at `N = 3` of the signed Laplacian of its checkerboard graph is
`± (1 + 2 ω) ^ m` exactly for the sign and the exponent that are read from the word. -/
theorem gaussSum_taitLaplacian_eq_iff {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}
    (h : IsRecordOf D o p) {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (b : Bool) (m : ℕ) :
    MurakamiOhtsukiOkada.gaussSum 3 ω (taitLaplacian D) =
      (if b then -1 else 1) * (1 + 2 * ω) ^ m ↔
        (gaussThreeOf p).1 = b ∧ (gaussThreeOf p).2.length = m := by
  rw [gaussSum_three_eq _ hω, sum_pow_taitLaplacian_eq_gaussThree hω D, ← h.gaussThreeOf_eq]
  have hn : ‖1 + 2 * ω‖ ^ 2 = 3 := by
    rw [← norm_pow, show (1 + 2 * ω) ^ 2 = -3 by linear_combination 4 * hω]
    simp
  have h1 : 1 < ‖1 + 2 * ω‖ := by
    by_contra! h1
    nlinarith [norm_nonneg (1 + 2 * ω)]
  refine ⟨fun e => ?_, fun ⟨hb, hm⟩ => by rw [hb, hm]⟩
  have hs (b : Bool) : ‖(if b then -1 else 1 : ℂ)‖ = 1 := by cases b <;> simp
  have hm : (gaussThreeOf p).2.length = m := by
    refine pow_right_injective₀ (zero_lt_one.trans h1) h1.ne' ?_
    simpa only [norm_mul, norm_pow, hs, one_mul] using congrArg norm e
  refine ⟨?_, hm⟩
  rw [hm] at e
  have e' := mul_right_cancel₀ (pow_ne_zero m (norm_pos_iff.1 (zero_lt_one.trans h1))) e
  revert e'
  generalize (gaussThreeOf p).1 = b'
  cases b <;> cases b' <;> norm_num

end Published2.Links.GaussSum
