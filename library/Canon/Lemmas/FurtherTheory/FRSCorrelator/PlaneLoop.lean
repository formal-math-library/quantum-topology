/-
Simple closed plane curves as closed ribbons.
-/
import Canon.Lemmas.RibbonGraph.LoopSystem

/-!
# Closed ribbons in the plane

A smooth simple closed curve in the open square is a closed ribbon of the plane of the centres of
the cube, framed to the front.

## Main definitions

* `FurtherTheory.FRSCorrelator.IsPlaneLoop c`: the curves.
* `FurtherTheory.FRSCorrelator.roundLoop ρ`: the circle of radius `ρ` run counterclockwise.

## Main results

* `FurtherTheory.FRSCorrelator.IsPlaneLoop.isLoopSystem`: the closed ribbon.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherTheory.FRSCorrelator

/-- A smooth simple closed curve in the open square, of period `1`. -/
structure IsPlaneLoop (c : ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ c
  periodic : Function.Periodic c 1
  deriv_ne_zero : ∀ s, deriv c s ≠ 0
  injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, c s = c s' → s = s' ∨ |s - s'| = 1
  mem_openSquare : ∀ s, c s ∈ openSquare

/-- The velocity of a curve in the plane of the centres. -/
theorem deriv_centre {c : ℝ → ℝ × ℝ} (hc : Differentiable ℝ c) (s : ℝ) :
    deriv (fun s => ((1 / 2 : ℝ), c s)) s = (0, deriv c s) :=
  ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hc s).hasDerivAt).deriv

/-- **The closed ribbon** along a plane loop, in the plane of the centres, framed to the front. -/
theorem IsPlaneLoop.isLoopSystem {c : ℝ → ℝ × ℝ} (h : IsPlaneLoop c) :
    IsLoopSystem (fun (_ : Fin 1) s => ((1 / 2 : ℝ), c s)) fun _ _ => (1, 0, 0) where
  strand_contDiff _ := contDiff_const.prodMk h.contDiff
  framing_contDiff _ := contDiff_const
  periodic _ := ⟨fun s => Prod.ext rfl (h.periodic s), fun _ => rfl⟩
  independent _ s _ := by
    rw [deriv_centre (h.contDiff.differentiable (by simp)), LinearIndependent.pair_iff]
    intro a b hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    have hb : b = 0 := by simpa using h1
    subst hb
    exact ⟨(smul_eq_zero.1 (by simpa using h2)).resolve_right (h.deriv_ne_zero s), rfl⟩
  injective _ _ s hs s' hs' e :=
    ⟨Subsingleton.elim _ _, h.injective s hs s' hs' (congrArg Prod.snd e)⟩
  mem_openCube _ s _ := by
    obtain ⟨h1, h2⟩ := h.mem_openSquare s
    exact ⟨⟨by norm_num, h1⟩, h2⟩

/-- The circle of radius `ρ` about the centre of the square, run counterclockwise. -/
def roundLoop (ρ s : ℝ) : ℝ × ℝ :=
  (1 / 2 - ρ * Real.sin (2 * Real.pi * s), 1 / 2 + ρ * Real.cos (2 * Real.pi * s))

end FurtherTheory.FRSCorrelator

end
