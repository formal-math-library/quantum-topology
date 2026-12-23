/-
Formal sums of isotopy classes of curve diagrams, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.DiagramClass

/-!
# Formal sums of isotopy classes of diagrams

The proofs write the skein algebra of a marked surface as a quotient of the formal sums
`Canon.MarkedSurface.ClassModule` of isotopy classes of curve diagrams.  This is the free abelian
group on the official isotopy classes of transverse multicurves, for every marked surface.

## Main definition

* `Published2.Links.MarkedSurface.classModuleEquiv`: the isomorphism of the two groups.
-/

noncomputable section

open scoped Manifold

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (ClassModule CurveDiagram)

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **Formal sums of diagrams.**  The formal sums of isotopy classes of the proofs are the free
abelian group on the official isotopy classes. -/
def classModuleEquiv : ClassModule S ≃ₗ[ℤ]
    TransverseMulticurve.IsotopyClass (𝓡∂ 2) (S.marked : Set S.carrier) →₀ ℤ :=
  Finsupp.domLCongr classEquiv

/-- A multiple of the class of a diagram is the same multiple of the class of its official
multicurve. -/
theorem classModuleEquiv_single (D : CurveDiagram S) (n : ℤ) :
    classModuleEquiv (Finsupp.single (Quot.mk _ D) n) =
      Finsupp.single (.mk (toTransverseMulticurve D)) n :=
  Finsupp.domLCongr_single _ _ _

end Published2.Links.MarkedSurface
