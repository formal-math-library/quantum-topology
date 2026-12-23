/-
Homotopy of framings of closed curves, of period one and of period `2π`.
-/
import Canon.Export.CGP.FramingHomotopy
import Canon.Other.Proofs.Knot.Framed.Framing
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Homotopy of framings in periods one and `2π`

`Canon.AreFramingsHomotopic` compares two framings of a closed curve of period one in `ℝ³`, and
the official `Export.IsHomotopicThroughFramings` two framings of a closed curve of period `2π`.
They agree after the change of parameter `t ↦ t / 2π`.

## Main results

* `Published3.Links.areFramingsHomotopic_iff`: the two notions agree.
-/

open scoped ContDiff
open Real

namespace Published3.Links

/-- **Homotopy of framings.**  Two fields `v`, `w` along a curve `γ` of period one are joined by a
smooth deformation through framings of `γ` exactly when the same fields along the same curve, read
with period `2π`, are homotopic through framings. -/
theorem areFramingsHomotopic_iff {γ v w : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.AreFramingsHomotopic γ v w ↔
      Export.IsHomotopicThroughFramings (fun t => γ ((2 * π)⁻¹ * t))
        (fun t => v ((2 * π)⁻¹ * t)) fun t => w ((2 * π)⁻¹ * t) := by
  have hp : 2 * π ≠ 0 := by positivity
  constructor
  · rintro ⟨F, hF, hf, rfl, rfl⟩
    refine ⟨fun u t => F u ((2 * π)⁻¹ * t),
      hF.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)), fun u t => ?_,
      fun u t a h => (hf u).ne_smul_deriv ((2 * π)⁻¹ * t) (a * (2 * π)⁻¹) ?_, rfl, rfl⟩
    · simp only [mul_add, inv_mul_cancel₀ hp]
      exact (hf u).periodic _
    · exact h.trans (by rw [deriv_comp_mul_left, smul_smul])
  · rintro ⟨G, hG, hper, hne, h0, h1⟩
    have hs : ContDiff ℝ ∞ (Function.uncurry fun u t => G u (2 * π * t)) :=
      hG.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
    refine ⟨fun u t => G u (2 * π * t), hs, fun u => ⟨hs.comp (contDiff_const.prodMk contDiff_id),
      fun t => ?_, fun t c h => hne u (2 * π * t) (c * (2 * π)) ?_⟩, funext fun t => ?_,
      funext fun t => ?_⟩
    · simp only [mul_add, mul_one]
      exact hper u _
    · refine h.trans ?_
      rw [deriv_comp_mul_left, smul_smul, mul_assoc, mul_inv_cancel₀ hp, mul_one,
        inv_mul_cancel_left₀ hp]
    · exact (congrFun h0 _).trans (congrArg v (inv_mul_cancel_left₀ hp t))
    · exact (congrFun h1 _).trans (congrArg w (inv_mul_cancel_left₀ hp t))

end Published3.Links
