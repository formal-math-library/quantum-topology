import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Bridge.Proofs.Knot.Unoriented

/-!
# Morse links

The links of period one that the proofs call Morse, `Canon.Link.IsMorse`, are the official Morse
links `Knot.Link.IsMorse` after the change of parameter `t ↦ 2πt`.

## Main result

* `Published2.Links.Morse.isMorse_iff`: for every link of period one.  For every link of period `2π`
  this is `Knot.Link.isMorse_toPeriodOne_iff`.
-/

namespace Published2.Links.Morse

/-- A link of period one is Morse in the sense of the proofs exactly when the same link, run once in
the time `2π`, is a Morse link. -/
theorem isMorse_iff (M : Canon.Link) :
    M.IsMorse ↔ (Knot.Link.ofPeriodOne M (Equiv.refl _)).IsMorse := by
  rw [← Knot.Link.isMorse_toPeriodOne_iff, Knot.Link.toPeriodOne_ofPeriodOne]

end Published2.Links.Morse
