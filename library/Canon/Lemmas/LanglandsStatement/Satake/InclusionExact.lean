import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion

/-!
# Direct image to the next level is exact

The inclusion of an ambient variety in that of the next level is a closed immersion, so the
direct image of D-modules along it preserves finite limits and colimits.

## Main results

* `MatrixRealisation.preservesFiniteLimits_pushforward_ambientInclusion`
* `MatrixRealisation.preservesFiniteColimits_pushforward_ambientInclusion`
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) (n : ℕ)

/-- Direct image to the next level is left exact. -/
theorem preservesFiniteLimits_pushforward_ambientInclusion :
    PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)) :=
  haveI := ρ.isClosedImmersion_ambientInclusion n k
  preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion _

/-- Direct image to the next level is right exact. -/
theorem preservesFiniteColimits_pushforward_ambientInclusion :
    PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k)) :=
  haveI := ρ.isClosedImmersion_ambientInclusion n k
  preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion _

end LanglandsStatement.MatrixRealisation

end
