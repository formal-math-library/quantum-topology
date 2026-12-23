/-
The linearised strip equation of a structure that varies with the time and with the point.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.FloerAnalysis.Orientation.Model.PlaneRep
import Canon.Lemmas.HeegaardFloer.StripObstruction
import Mathlib.Tactic

/-!
# A time-dependent linearisation

The family `K_{s,t}` that multiplies at `x` by `t Re x` is linearised along the strip that moves
on the real axis in the time, in the constant frame, by the potential `ξ ↦ t Re ξ`: both the
coefficient and the derivative of the structure are those of the time of the point.
-/

noncomputable section

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

namespace FloerTheory.StripFrames

/-- Along `(s, t) ↦ t`, in the constant frame, the structure `x ↦ t Re x` has the potential
`ξ ↦ t Re ξ`. -/
theorem isFamilyLinearization_timeGrowing (r : StripRep 1 (Fin 1 → ℂ))
    (hr : r = ((fun p _ => (p.2 : ℂ), fun _ => ContinuousLinearMap.id ℝ _,
      fun _ => ContinuousLinearMap.id ℝ _, fun p => p.2 • ContinuousLinearMap.pi fun _ =>
        Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.proj 0))) :
      StripRep 1 (Fin 1 → ℂ))) :
    IsFamilyLinearization r
      (fun _ t (x : Fin 1 → ℂ) => (t * (x 0).re) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) := by
  intro ξ hξ p hp
  have hn : strip ∈ nhds p := StripObstruction.strip_mem_nhds hp
  let L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    p.2 • (Complex.reCLM.comp (ContinuousLinearMap.proj 0)).smulRight (ContinuousLinearMap.id ℝ _)
  let w : ℝ × ℝ →L[ℝ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun _ => Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hJ : (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
      ((fun _ x => (p.2 * (x 0).re) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) :
        EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) (w p) (p.1, z)) = ⇑L :=
    funext fun z => ContinuousLinearMap.ext fun v => by
      simp [pathInChart, chartAt_self_eq, L, mul_smul]
      rfl
  have hu : (fun q => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (w p) (w q)) = ⇑w := by
    funext q
    simp [chartAt_self_eq]
  simp only [familyOperator, StripRep.operator, if_pos (mem_of_mem_nhds hn),
    frameInChart_eq_line, fderivWithin_of_mem_nhds hn]
  subst hr
  show _ = fderiv ℝ ξ p (1, 0) + (p.2 * (w p 0).re) • fderiv ℝ ξ p (0, 1) +
    fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
      ((fun _ x => (p.2 * (x 0).re) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) :
        EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) (w p) (p.1, z))
      (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (w p) (w p)) (ξ p)
      (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (w p) (w q)) p (0, 1))
  rw [hJ, hu, L.fderiv, w.fderiv]
  funext k
  simp [L, w, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
    Subsingleton.elim k 0]
  rw [← Complex.ofReal_mul, ← Complex.real_smul]
  rfl

end FloerTheory.StripFrames

end
