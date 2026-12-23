import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Homology of the completed double covering

Let `U` be the completion of the connected double covering `p : E → X ∖ Z` along a flat plane `Z`
of a contractible four-manifold `X`, with involution `T`.  In positive degrees `H(E) → H(U)` is
onto, and every class of `U` is `T y - y`; so it is divisible by two.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.CassonGordon

/-- Integral homology, with the coefficients lifted as in the chain complex of singular chains. -/
@[reducible] def chainHomology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

end FurtherProofs.DInvariant.CassonGordon
