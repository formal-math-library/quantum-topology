/-
A smooth projective variety over the one-point compactification of the points of a scheme.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Cover
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Equalizer
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme

/-!
# Smooth covers of one-point compactifications of schemes

The complex points of a separated scheme of finite type are a complex variety.  So their one-point
compactification is the image of a smooth projective variety under a continuous map that is regular
over the scheme.

## Main results

* `FurtherNotions.WeightFiltration.exists_smoothCover_onePoint`
-/

open CategoryTheory AlgebraicGeometry Module Module.Grassmannian FurtherTheory
open StatementNotions.SchemePoints

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {X : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}

/-- The constant map to infinity is regular. -/
theorem isRegularToOnePoint_infty (S : SmoothProjectiveVariety) :
    IsRegularToOnePoint π S fun _ => OnePoint.infty :=
  ⟨by simpa using S.isZariskiClosed, fun _ q hq => absurd hq.symm (OnePoint.coe_ne_infty q)⟩

variable (π) in
/-- **The one-point compactification of a complex variety is covered by a smooth projective
variety**, by a continuous map that is regular over the variety. -/
theorem exists_smoothCover_onePoint [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π] :
    ∃ (S : SmoothProjectiveVariety) (ε : S.points → OnePoint (analyticPoints (Over.mk π))),
      IsRegularToOnePoint π S ε ∧ Continuous ε ∧ Function.Surjective ε := by
  classical
  have : IsSeparated (Over.mk π).hom := ‹IsSeparated π›
  have : LocallyOfFiniteType (Over.mk π).hom := ‹LocallyOfFiniteType π›
  have : QuasiCompact (Over.mk π).hom := ‹QuasiCompact π›
  obtain ⟨S, ε, hε, hc, hsurj⟩ := (ComplexVariety.ofScheme (Over.mk π)).exists_smoothCover
  refine ⟨S, ε, ⟨hε.isZariskiClosedPair_infty S.isZariskiClosed, fun y q hq V s hV => ?_⟩, hc,
    hsurj⟩
  obtain ⟨P, Q, hQ, h⟩ := hε y q hq (fun w => w.elim 0 fun p =>
    if hp : p ∈ pointsIn V then evalHom p hp s else 0)
    (isRegularAt_ofScheme.2 ⟨V, s, hV, fun _ hp => dif_pos hp⟩)
  refine ⟨P, Q, hQ, fun z p hz hp φ ψ hφ hψ => (congrArg _ ?_).trans (h z φ ψ hφ hψ)⟩
  rw [Function.comp_apply, hz]
  exact (dif_pos hp).symm

end FurtherNotions.WeightFiltration
