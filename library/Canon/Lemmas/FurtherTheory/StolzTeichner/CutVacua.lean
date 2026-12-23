import Canon.Lemmas.FurtherTheory.StolzTeichner.CutSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.GluedVacua

/-!
# Spinors that are inserted in a torus

## Main results

* `FurtherTheory.SuperTorus.isDeterminant_pointGluing`: their pairing with the harmonic spinors on
  the torus with periodic spin structure.
-/

open TopologicalSpace Set Module
open scoped ContDiff

noncomputable section

namespace FurtherTheory.SuperTorus

open CSManifold

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
  {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im}

/-- A spinor along the circles is paired with the harmonic spinor `θ` by its integral with it. -/
theorem isDeterminant_pointGluing {b : (pointCut hτ h0 1).1.core.oddFunctions ⊤} {w : ℂ}
    (hw : (cutCollar hτ h0 1).IsPairing b (cutTheta hτ h0) w)
    {d : (pointTorus hτ h0 1).closedSpinors [⋀^Fin 1]→ₗ[ℂ] ℂ} :
    Fermion.IsDeterminant (pointGluing hτ h0 1) ![b] d ↔ d = w • thetaBasis.det := by
  refine Fermion.isDeterminant_iff isPoint_superDomain (pointGluing hτ h0 1) thetaBasis ?_ hw
  refine (isPullback_cutFirst (ofCutCollar hτ h0 1) (isHomeomorph_ofCutCollar hτ h0 1)
    (isProperMap_proj hτ h0 1) ((subset_univ _).trans (core_closedBordism _ _).superset)).2 ?_
  exact congrArg (fun a : (pointTorus hτ h0 1).closedSpinors =>
    (cutCollar hτ h0 1).incl.onGlobal a.1) (FiniteDimensional.basisSingleton_apply _ _ _ _ _)

end FurtherTheory.SuperTorus

end
