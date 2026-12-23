import Canon.Braid.Torus
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PlatFraming

/-!
# Full twists of two strands

The proofs on plats write `m` full twists of two strands as the word
`Canon.BottomTangleDiagram.pairTwists o m`, with a sign `o`. It represents the torus braid on two
strands with `2 m` twists of this sign.

## Main results

* `Published3.Links.ofWord_pairTwists`
-/

namespace Published3.Links

open _root_.Braid

/-- **Full twists of two strands.** The word `Canon.BottomTangleDiagram.pairTwists o m` represents
the torus braid on two strands with `2 m` twists, or `-2 m` twists if the sign `o` is negative. -/
theorem ofWord_pairTwists (o : Bool) (m : ℕ) :
    Canon.BraidGroup.ofWord (Canon.BottomTangleDiagram.pairTwists o m) =
      Bridge.Braid.groupEquiv 2 (torusBraid 2 (if o then 2 * m else -(2 * m))) := by
  have h : Bridge.Braid.groupEquiv 2 (torusBraid 2 (if o then 2 * m else -(2 * m))) =
      (Canon.BraidGroup.σ 0 ^ (if o then (2 : ℤ) else -2)) ^ m := by
    rw [torusBraid, map_zpow, ← zpow_natCast, ← zpow_mul]
    congr 1
    cases o <;> simp
  rw [h]
  clear h
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Canon.BottomTangleDiagram.pairTwists, Canon.BraidGroup.ofWord_append, ih, pow_succ',
      Canon.BraidGroup.ofWord_cons, Canon.BraidGroup.ofWord_cons, Canon.BraidGroup.ofWord_nil,
      mul_one]
    congr 1
    cases o <;> simp [zpow_neg, pow_two]

end Published3.Links
