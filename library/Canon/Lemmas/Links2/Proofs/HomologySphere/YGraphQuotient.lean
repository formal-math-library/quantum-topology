import Canon.Lemmas.Links2.Proofs.HomologySphere.YGraphFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxValue

/-!
# The quotients by the steps of the Y-graph filtration

The proofs read alternating sums of surgeries in the free rational module on the integral homology
3-spheres modulo a step of the Y-graph filtration. Both the module and the filtration have an
official version.

## Main definitions

* `Published2.Links.HomologySphere.yGraphQuotientEquiv`: the two quotients are isomorphic.
-/

noncomputable section

namespace Published2.Links.HomologySphere

open Manifold3 (HomologySphereClass)

/-- **The quotients agree.** For every `n`, the free rational module on the official classes of
homology spheres, modulo the step `n + 1` of the official Y-graph filtration, is the quotient of the
proofs. The isomorphism sends the class of a homology sphere to that of the same manifold. -/
def yGraphQuotientEquiv (n : ℕ) :
    ((HomologySphereClass →₀ ℚ) ⧸ HomologySphere.yGraphFiltration ℚ (n + 1)) ≃ₗ[ℚ]
      Canon.BraidGroup.YGraphQuotient n :=
  Submodule.Quotient.equiv _ _ (Finsupp.domLCongr HomologySphereClass.otherEquiv)
    (map_yGraphFiltration_eq ℚ (n + 1))

/-- The isomorphism of the quotients on the class of a homology sphere. -/
theorem yGraphQuotientEquiv_mk_single (n : ℕ) (c : HomologySphereClass) (a : ℚ) :
    yGraphQuotientEquiv n (Submodule.Quotient.mk (Finsupp.single c a)) =
      Submodule.Quotient.mk (Finsupp.single c.otherEquiv a) :=
  congrArg Submodule.Quotient.mk (Finsupp.domLCongr_single _ _ _)

end Published2.Links.HomologySphere
