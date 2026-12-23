import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.JonesDichotomy.SiteWord
import Canon.Published3.Braid.FullTwistWord

/-!
# The inverse full twist of four strands

The inverse full twist of four strands is written as the official word of the full twist with all
signs changed, the letters being numbers. The order of the letters is kept, and the braid of the new
word is still the inverse of the full twist, because the Young–Jucys–Murphy braids are products of
palindromes and commute with each other.

## Main results

* `Published3.Links.InverseFullTwist.fullTwistInvNat_eq`: the letters.
* `Published3.Links.InverseFullTwist.mk_negative`: the braid.
-/

open Braid Braid.BraidGroup

namespace Published3.Links.InverseFullTwist

/-- **The letters of the inverse full twist** of four strands are those of the official word of the
full twist, with the signs changed. -/
theorem fullTwistInvNat_eq : JonesDichotomy.fullTwistInvNat =
    (fullTwistWord 4).map fun a => ((a.1 : ℕ), !a.2) := by
  decide

/-- **The braid of the inverse full twist.** The official word of the full twist of four strands
with the signs changed represents the inverse of the full twist. -/
theorem mk_negative : BraidGroup.mk 4 (FreeGroup.mk ((fullTwistWord 4).map fun a => (a.1, !a.2))) =
    (BraidGroup.mk 4 (FreeGroup.mk (fullTwistWord 4)))⁻¹ := by
  set a : BraidGroup 4 := σ 0
  set b : BraidGroup 4 := σ 1
  set c : BraidGroup 4 := σ 2
  have hab (x) : a * (b * (a * x)) = b * (a * (b * x)) := by
    simp only [← mul_assoc, show a * b * a = b * a * b from σ_braid rfl]
  have hbc (x) : b * (c * (b * x)) = c * (b * (c * x)) := by
    simp only [← mul_assoc, show b * c * b = c * b * c from σ_braid rfl]
  have hac (x) : a * (c * x) = c * (a * x) := by
    simp only [← mul_assoc, show a * c = c * a from σ_comm (by decide)]
  have h2 (x) : b * (a * (a * (b * (a * x)))) = a * (b * (a * (a * (b * x)))) := by
    rw [hab, ← hab]
  have h3a (x) : c * (b * (a * (a * (b * (c * (a * x)))))) =
      a * (c * (b * (a * (a * (b * (c * x)))))) := by
    rw [← hac, hab, ← hab, ← hac]
  have h3b (x) : c * (b * (a * (a * (b * (c * (b * x)))))) =
      b * (c * (b * (a * (a * (b * (c * x)))))) := by
    rw [hbc, hac, hac, ← hbc]
  have h (x) : a * (a * (b * (a * (a * (b * (c * (b * (a * (a * (b * (c * x))))))))))) =
      c * (b * (a * (a * (b * (c * (b * (a * (a * (b * (a * (a * x))))))))))) := by
    rw [← h3b, ← h3a, ← h3a, ← h3b, ← h3a, ← h3a, h2, h2]
  have hp : BraidGroup.mk 4 (FreeGroup.mk (fullTwistWord 4)) =
      a * (a * (b * (a * (a * (b * (c * (b * (a * (a * (b * c)))))))))) := by
    rw [show fullTwistWord 4 = [(0, true), (0, true), (1, true), (0, true), (0, true), (1, true),
      (2, true), (1, true), (0, true), (0, true), (1, true), (2, true)] by decide]
    rfl
  have hn : BraidGroup.mk 4 (FreeGroup.mk ((fullTwistWord 4).map fun a => (a.1, !a.2))) =
      a⁻¹ * (a⁻¹ * (b⁻¹ * (a⁻¹ * (a⁻¹ * (b⁻¹ *
        (c⁻¹ * (b⁻¹ * (a⁻¹ * (a⁻¹ * (b⁻¹ * c⁻¹)))))))))) := by
    rw [show (fullTwistWord 4).map (fun a => (a.1, !a.2)) = [(0, false), (0, false), (1, false),
      (0, false), (0, false), (1, false), (2, false), (1, false), (0, false), (0, false),
      (1, false), (2, false)] by decide]
    rfl
  have h1 := h 1
  simp only [mul_one] at h1
  rw [hp, hn, h1]
  simp only [mul_inv_rev, mul_assoc]

end Published3.Links.InverseFullTwist
