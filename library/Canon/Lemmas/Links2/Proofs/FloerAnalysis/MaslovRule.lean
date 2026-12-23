/-
Functions that give the relative Maslov grading.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleEndsInputs

/-!
# Functions that give the relative Maslov grading

The proofs ask of a function `M` on the generators of a pointed Heegaard diagram that along every
class of discs it changes by the Maslov index less twice the sum of the multiplicities at the
basepoints.  This says that the differences of `M` are the official relative Maslov grading.

## Main results

* `Published2.Links.FloerAnalysis.isMaslovRule_iff`
-/

open FloerAnalysis

namespace Published2.Links.FloerAnalysis

/-- **The relative Maslov grading.**  A function on the generators satisfies the rule of the proofs
if and only if `M x - M y` is the official degree of `x` over `y`, for all generators `x` and `y`
that have one. -/
theorem isMaslovRule_iff {D : PointedDiagram} {M : D.Generator → ℤ} :
    Link.IsMaslovRule D M ↔ ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m := by
  constructor
  · rintro h x y _ ⟨φ, μ, nw, hμ, hn, rfl⟩
    exact h x y φ μ nw hμ hn
  · exact fun h x y φ μ nw hμ hn => h x y _ ⟨φ, μ, nw, hμ, hn, rfl⟩

end Published2.Links.FloerAnalysis
