/-
The loop under the cap and the last standing 1-handle are deleted.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.CapLoop
import Canon.Lemmas.FurtherNotions.KirbyErase.CupGraph
import Canon.Lemmas.FurtherNotions.KirbyErase.Rest

/-!
# The loop under the cap is deleted

If the framed link of a relative 2-handlebody consists of the loop under the cap above the last
standing 1-handle and of the standard form over the other handles, the loop and the handle are a
cancelling pair.

## Main results

* `FurtherNotions.KirbyErase.exists_isCancellingPair_capLoop`
-/

open Set

noncomputable section

namespace FurtherNotions.KirbyErase

open RelativeHandlebody

variable {a c s t m n : ℕ} {k : ℕ → ℕ} {ε x₀ : ℝ} {S : FramedTangleB a c} {X : Set ℝ}
  {G : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

/-- The loop under the cap stays near the handle. -/
theorem capLoop_subset (i n : ℕ) (ε : ℝ) : capLoop i n ε ⊆ {p | 2 * i - 1 / 4 ≤ p 0 ∧ p 2 ≤ 3} := by
  rintro p (⟨h1, h2, -, h3⟩ | ⟨-, h1, v, h2⟩)
  · have h4 := abs_lt.1 (abs_offset_lt n.lt_succ_self)
    have h5 := spread_pos (sub_pos.2 h1)
    have h6 := spread_le_one (p 2 - 1 / 2)
    have h7 := neg_abs_le (p 0 - (2 * i + 1))
    constructor
    · nlinarith
    · linarith
  · have h3 := half_mem (le_refl n)
    have h4 := (exists_arch_iff (by linarith [h3.1]) (by norm_num)).1 ⟨v, h2⟩
    have h5 : |p 0 - (2 * i + 1)| ≤ half n n := abs_le_of_sq_le_sq (le_of_mul_le_mul_right
      (h4.trans_le (mul_le_mul_of_nonneg_left (le_flare _) (sq_nonneg _))) (flare_pos _))
        (by linarith [h3.1])
    have h6 := neg_abs_le (p 0 - (2 * i + 1))
    have h7 : p 2 - 1 = 2 + -1 * v ^ 2 := congrArg Prod.snd h2
    exact ⟨by linarith [h3.2], by linarith [sq_nonneg v]⟩

/-- **The loop under the cap and the last handle are deleted.** -/
theorem exists_isCancellingPair_capLoop {W : Handlebody s t} (hS : IsPlaced s t m k S)
    (hε : IsThin ε S) (hS2 : 2 < S.height) (hG : S.framing = upright (lines X ∪ cups x₀ n) ∪ G)
    (hG2 : ∀ q ∈ G, ∀ r, |r| ≤ ε → 2 < (q.1 + r • q.2).2.2) (hh : W.height = S.height + 2)
    (hV : W.handles = {φ | ∃ i < m + 1, φ = standardFoot (s + i) (1 / 2)})
    (hW : W.trace = ((W.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε)) ∪
        (W.region.outside : Set Space) ∩ capLoop (s + m) n ε) :
    ∃ W' : Handlebody s t, W'.IsBuiltFrom m k S ∧ W'.IsCancellingPair W := by
  have h := isHoop_capStrip_last (n := n) (by linarith) hV hε.pos
  have e := image_capStrip hε.pos h
  refine exists_isBuiltFrom_isCancellingPair hS hε hS2 hG hG2 hh hV h ?_ ?_
  · rw [e]
    exact inter_subset_right.trans (capLoop_subset _ _ _)
  · rw [e, hW]

end FurtherNotions.KirbyErase

end
