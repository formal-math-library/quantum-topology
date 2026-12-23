/-
The linking numbers of the Hopf link with a distant circle.
-/
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SplitExamples

/-!
# Linking numbers of the Hopf link with a distant circle

The two circles of the Hopf link in `Knot.hopfWithCircle` have linking number `-1`, and the
distant circle has linking number `0` with the circle that lies in its plane.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The two circles of the Hopf link have linking number `-1` beside a distant circle, too. -/
theorem linkingNumber_hopfWithCircle_zero_one : hopfWithCircle.linkingNumber 0 1 = -1 := by
  have h := Link.linkingNumber_sublink hopfWithCircle (Fin.castLEEmb (by norm_num : 2 ≤ 3))
    (0 : Fin 2) 1
  rw [hopfWithCircle_sublink, Link.linkingNumber_hopfLink (by decide)] at h
  exact h.symm

/-- The distant circle has linking number `0` with the circle of the Hopf link in its plane. -/
theorem linkingNumber_hopfWithCircle_zero_two : hopfWithCircle.linkingNumber 0 2 = 0 :=
  Link.linkingNumber_eq_zero_of_linkingIntegral_eq_zero _ (linkingIntegral_xyCircle 0 10)

end Knot
