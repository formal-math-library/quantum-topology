/-
Regular maps to the one-point compactification, composed with a morphism.
-/
import Canon.FurtherTheory.CompactSupportWeights
import Canon.Lemmas.FurtherTheory.AnalyticPoints

/-!
# Regular maps to the one-point compactification along a morphism

A proper morphism `j : Y ⟶ X` of complex varieties, for example a closed immersion, extends to a
map `Y(ℂ)⁺ → X(ℂ)⁺` of the one-point compactifications.  A regular map of a smooth projective
variety to `Y(ℂ)⁺` becomes a regular map to `X(ℂ)⁺`.

## Main results

* `FurtherNotions.WeightFiltration.isRegularToOnePoint_map`.
-/

open CategoryTheory AlgebraicGeometry Module.Grassmannian FurtherTheory
open StatementNotions.SchemePoints (eval_eq_evalHom)

namespace FurtherNotions.WeightFiltration

attribute [local instance] classicalTopology

/-- A regular map to the one-point compactification of the points of `Y` stays regular when it is
followed by the map of the one-point compactifications that a morphism `j : Y ⟶ X` induces. -/
theorem isRegularToOnePoint_map {X Y : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    {S : SmoothProjectiveVariety} (j : Y ⟶ X)
    {f : OnePoint (analyticPoints (Over.mk (j ≫ π))) → OnePoint (analyticPoints (Over.mk π))}
    (h1 : f OnePoint.infty = OnePoint.infty)
    (h2 : ∀ p : analyticPoints (Over.mk (j ≫ π)), f p =
      (AnalyticPoints.map (X := Over.mk (j ≫ π)) (Y := Over.mk π) (Over.homMk j) p :
        analyticPoints (Over.mk π)))
    {ε : S.points → OnePoint (analyticPoints (Over.mk (j ≫ π)))}
    (hε : IsRegularToOnePoint (j ≫ π) S ε) : IsRegularToOnePoint π S (fun x => f (ε x)) := by
  have hf : ∀ {x} {q : analyticPoints (Over.mk π)}, f x = q → ∃ p : analyticPoints _, x = p ∧
      AnalyticPoints.map (X := Over.mk (j ≫ π)) (Y := Over.mk π) (Over.homMk j) p = q := by
    intro x q h
    induction x using OnePoint.rec with
    | infty => exact absurd (h1.symm.trans h) (OnePoint.infty_ne_coe q)
    | coe p => exact ⟨p, rfl, OnePoint.coe_injective ((h2 p).symm.trans h)⟩
  refine ⟨?_, fun y q hy V s hq => ?_⟩
  · rw [show (fun x => f (ε x)) ⁻¹' {OnePoint.infty} = ε ⁻¹' {OnePoint.infty} from
      Set.ext fun x => ⟨fun h => ?_, fun h => (congrArg f h).trans h1⟩]
    · exact hε.1
    · by_contra hx
      obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 hx
      exact OnePoint.coe_ne_infty _ ((h2 p).symm.trans ((congrArg f hp).trans h))
  · obtain ⟨p, hp, rfl⟩ := hf hy
    obtain ⟨P, Q, hQ, hPQ⟩ := hε.2 y p hp (j ⁻¹ᵁ V) (j.app V s) hq
    refine ⟨P, Q, hQ, fun z q' hz hq' φ ψ hφ hψ => ?_⟩
    obtain ⟨p', hp', rfl⟩ := hf hz
    rw [← hPQ z p' hp' hq' φ ψ hφ hψ]
    exact congrArg _ (((eval_eq_evalHom _ _ _).trans (AnalyticPoints.evalHom_map _ p' hq' s)).trans
      (eval_eq_evalHom _ _ _).symm)

end FurtherNotions.WeightFiltration
