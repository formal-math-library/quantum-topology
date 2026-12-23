/-
Complex numbers approximated in polynomial time.
-/
import Canon.Lemmas.UnitaryApprox.ApproxDecimal

/-!
# Efficiently computable numbers

* `Published3.Links.ComputableNumber.isEfficientlyComputable_iff`: the efficiently computable
  complex numbers are those approximated in polynomial time by Gaussian integers over a positive
  denominator.
-/

namespace Published3.Links.ComputableNumber

/-- **Efficiently computable numbers.**  A complex number is efficiently computable exactly when it
is approximated in polynomial time by Gaussian integers over positive denominators. -/
theorem isEfficientlyComputable_iff (z : ℂ) :
    Complexity.IsEfficientlyComputable z ↔ UnitaryApprox.IsApproxComputable z :=
  Complexity.isEfficientlyComputable_iff_isApproxComputable

end Published3.Links.ComputableNumber
