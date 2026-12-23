import Canon.Lemmas.Jacobi.Wheeling.WheelMap
import Canon.Lemmas.Jacobi.Wheeling.StrandWheeling

/-!
# Six sites for the Wheeling theorem

The proof of the Wheeling theorem takes place in the space of Jacobi diagrams on six sites: a
strand, the two plain colours of the variables, and three more plain colours for the calculus of
wheels. This file fixes the kinds of these sites and records the facts about them that the
general results ask for.

## Main definitions

* `Jacobi.wheelKinds`: the site `0` is a strand and the sites `1`, …, `5` are plain colours.
-/

namespace Jacobi

/-- The kinds of six sites: the site `0` is a strand, and the sites `1`, …, `5` are plain
colours, of which `1` and `2` serve as the colours of the two variables. -/
def wheelKinds : Fin 6 → SiteKind :=
  ![SiteKind.interval, SiteKind.asterisk, SiteKind.asterisk, SiteKind.asterisk,
    SiteKind.asterisk, SiteKind.asterisk]

/-- Each of the six sites is a strand or a plain colour. -/
theorem wheelKinds_eq_interval_or_asterisk :
    ∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk := by
  decide

/-- The site `0` is a strand. -/
theorem wheelKinds_zero : wheelKinds 0 = SiteKind.interval :=
  rfl

/-- The sites `1` and `2`, the colours of the two variables, are plain colours. -/
theorem wheelKinds_variable :
    ∀ i, wheelKinds ((![1, 2] : Fin 2 → Fin 6) i) = SiteKind.asterisk := by
  decide

/-- The site `3` is a plain colour. -/
theorem wheelKinds_three : wheelKinds 3 = SiteKind.asterisk :=
  rfl

/-- The site `4` is a plain colour. -/
theorem wheelKinds_four : wheelKinds 4 = SiteKind.asterisk :=
  rfl

/-- The site `5` is a plain colour. -/
theorem wheelKinds_five : wheelKinds 5 = SiteKind.asterisk :=
  rfl

/-- The colours of the two variables are distinct. -/
theorem injective_wheelVariable : Function.Injective (![1, 2] : Fin 2 → Fin 6) := by
  decide

/-- The colours of the two variables and the three other plain colours are five distinct
sites. -/
theorem nodup_wheelColours :
    [(![1, 2] : Fin 2 → Fin 6) 0, (![1, 2] : Fin 2 → Fin 6) 1, 3, 4, 5].Nodup := by
  decide

end Jacobi
