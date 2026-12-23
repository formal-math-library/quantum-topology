/-
The operators of the loops and the products of labelled sums.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Operators and labels of weighted sums

The derivatives of the disc sums along functionals of the points are operators on the complexes.
By the square of the disc sums they commute with the differential, and with one another when the
differential vanishes; by the chain map identity they pass through triangle sums.  Labelled sums
are elements of a monoid algebra over the pairs of integers, whose products have simple
coefficients when the labels of the factors lie on lines.
-/

open scoped Manifold ContDiff
open Function Set

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Weighted

/-! ### Products with labels on lines -/

section Labels

variable {R : Type*} [CommRing R]

/-- A coefficient of a sum of finite support. -/
theorem coeff_finsum {T M : Type*} {f : T → AddMonoidAlgebra R M} (hf : (support f).Finite)
    (p : M) : (∑ᶠ t, f t).coeff p = ∑ᶠ t, (f t).coeff p :=
  (AddMonoidHom.comp (Finsupp.applyAddHom p) (AddMonoidHomClass.toAddMonoidHom
    (AddMonoidAlgebra.coeffAddEquiv : AddMonoidAlgebra R M ≃+ (M →₀ R)))).map_finsum hf

end Labels

end FurtherProofs.RationalSurgery.FloerAnalysis.Weighted
