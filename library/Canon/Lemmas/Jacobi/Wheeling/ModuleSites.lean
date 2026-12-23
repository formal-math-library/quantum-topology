import Canon.Lemmas.Jacobi.Wheeling.SiteEmb
import Canon.Lemmas.Jacobi.Wheeling.WheelSites

/-!
# Two colours among the six sites of the Wheeling theorem

The module version of the Wheeling theorem concerns diagrams on two colours, an active colour
`0` and a passive colour `1`. Its proof reads these diagrams in the six sites of
`Jacobi.wheelKinds` in two ways: with the active colour at the plain colour `3`, and with the
active colour on the strand `0`; the passive colour goes to the plain colour `4` both times.
This file fixes the two readings and records the facts about them that the general results ask
for.

## Main definitions

* `Jacobi.wheelColourInv`, `Jacobi.wheelStrandInv`: the partial inverses of the two readings
  `![3, 4]` and `![0, 4]`.
* `Jacobi.factWheelKinds`: the six sites are strands and plain colours.
-/

namespace Jacobi

/-- The six sites are strands and plain colours, so the diagrams on them form an algebra. -/
instance factWheelKinds :
    Fact (∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk) :=
  ⟨wheelKinds_eq_interval_or_asterisk⟩

/-- The site `1`, the colour of the first variable, is a plain colour. -/
theorem wheelKinds_one : wheelKinds 1 = SiteKind.asterisk :=
  rfl

/-- The site `2`, the colour of the second variable, is a plain colour. -/
theorem wheelKinds_two : wheelKinds 2 = SiteKind.asterisk :=
  rfl

/-- The partial inverse of the reading `![3, 4]` of two colours in the six sites: the sites `3`
and `4` go back to the colours `0` and `1`, and the other sites carry no colour. -/
def wheelColourInv : Fin 6 → Option (Fin 2) :=
  ![none, none, none, some 0, some 1, none]

/-- The partial inverse of the reading `![0, 4]` of two colours in the six sites: the sites `0`
and `4` go back to the colours `0` and `1`, and the other sites carry no colour. -/
def wheelStrandInv : Fin 6 → Option (Fin 2) :=
  ![some 0, none, none, none, some 1, none]

/-- `wheelColourInv` is a partial inverse of the reading `![3, 4]`. -/
theorem isPartialInv_wheelColourInv :
    Function.IsPartialInv (![3, 4] : Fin 2 → Fin 6) wheelColourInv := by
  intro s u
  revert s u
  decide

/-- `wheelStrandInv` is a partial inverse of the reading `![0, 4]`. -/
theorem isPartialInv_wheelStrandInv :
    Function.IsPartialInv (![0, 4] : Fin 2 → Fin 6) wheelStrandInv := by
  intro s u
  revert s u
  decide

/-- The sites of the reading `![3, 4]` are plain colours. -/
theorem wheelKinds_colourReading (s : Fin 2) :
    wheelKinds ((![3, 4] : Fin 2 → Fin 6) s)
      = (![SiteKind.asterisk, SiteKind.asterisk] : Fin 2 → SiteKind) s := by
  revert s
  decide

/-- The sites of the reading `![0, 4]` are the strand and a plain colour. -/
theorem wheelKinds_strandReading (s : Fin 2) :
    wheelKinds ((![0, 4] : Fin 2 → Fin 6) s)
      = (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind) s := by
  revert s
  decide

/-- A strand and a plain colour are strands or plain colours. -/
theorem interval_asterisk_eq_interval_or_asterisk (s : Fin 2) :
    (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind) s = SiteKind.interval ∨
      (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind) s = SiteKind.asterisk := by
  revert s
  decide

/-- The two readings agree away from the active colour. -/
theorem strandReading_eq_colourReading (s : Fin 2) (hs : s ≠ 0) :
    (![0, 4] : Fin 2 → Fin 6) s = (![3, 4] : Fin 2 → Fin 6) s := by
  revert s
  decide

/-- The kinds of the two colours in the two readings agree away from the active colour. -/
theorem interval_asterisk_eq_asterisk_asterisk (s : Fin 2) (hs : s ≠ 0) :
    (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind) s
      = (![SiteKind.asterisk, SiteKind.asterisk] : Fin 2 → SiteKind) s := by
  revert s
  decide

end Jacobi
