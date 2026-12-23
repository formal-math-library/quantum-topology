import Canon.Lemmas.Goeritz.ResolveSignature
import Canon.Published3.LinkPoly.OneCircleSum

/-!
# The sum over the states with one circle

The proofs take the sum over the states with one circle as a complex number, the official one is a
Gaussian integer.

## Main result

* `toComplex_oneCircleSum`: the two agree.
-/

namespace Published3.Links.LinkPoly

/-- **The sums over the states with one circle** agree. -/
theorem toComplex_oneCircleSum (D : Diagram.PD) :
    GaussianInt.toComplex (Published3.oneCircleSum D) = Goeritz.oneCircleSum D := by
  have hI : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def₂, Complex.ext_iff]
  simp only [Published3.oneCircleSum, Goeritz.oneCircleSum, Finset.sum_filter, map_sum,
    apply_ite GaussianInt.toComplex, map_pow, hI, map_zero, mul_ite, mul_one, mul_zero]

end Published3.Links.LinkPoly
