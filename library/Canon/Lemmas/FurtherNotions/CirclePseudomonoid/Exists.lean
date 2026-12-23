/-
The circle pseudomonoid of the oriented bordism bicategory exists.
-/
import Canon.Lemmas.BordismPresentation.Model.CircleInputExists
import Canon.Lemmas.BordismPresentation.Model.Pentagon
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonInput
import Canon.Lemmas.BordismPresentation.Model.Triangle
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid

/-!
# The circle pseudomonoid exists

* `FurtherNotions.exists_isCirclePseudomonoid`: an input of the circle is a circle pseudomonoid.
-/

open CategoryTheory Bicategory BordismB BordismPresentation.Model

/-- The circle pseudomonoid of the oriented bordism bicategory exists. -/
theorem FurtherNotions.exists_isCirclePseudomonoid :
    ∃ P : BalancedPseudomonoid (BordismBicat 1), IsCirclePseudomonoid P := by
  obtain ⟨I, hI⟩ := exists_isCircleInput
  exact ⟨{ carrier := circleObj, mul := I.mul, one := I.unit, assoc := I.assoc,
           leftUnit := I.leftUnit, rightUnit := I.rightUnit, pentagon := hI.pentagon,
           triangle := hI.triangle, braid := I.braid, twist := I.twist, hexagon := hI.hexagon,
           hexagon' := hI.hexagon', balance := hI.balanceLaw, twist_one := hI.twistUnit },
    isCirclePseudomonoid_iff_isCircleCells.2 ⟨rfl, hI.circleCells⟩⟩
