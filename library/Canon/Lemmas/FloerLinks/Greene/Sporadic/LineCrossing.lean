/-
The line and its parallels cross the lane.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.LineKnot
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Twist

/-!
# The line as a crossing curve

The translates of the line of a model by at most a quarter of its slant cross the lane with one
direction, each at its own place, so they can be twisted along it and their twists are disjoint.

## Main results

* `FloerLinks.Greene.Sporadic.Model.IsLine.isCrossing_lineKnot`: they cross the lane.
* `Model.IsLine.lineKnot_ne`: two of them are disjoint.
-/

open Set Filter Manifold3 Manifold3.TunnelOne
open scoped Topology ContDiff Real

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

namespace Model

variable {M : Model} {lam lam' : ℝ}

/-- **Two translates of the line are disjoint.** -/
theorem IsLine.lineKnot_ne (h : M.IsLine) (hlam : |lam| ≤ M.slant) (hlam' : |lam'| ≤ M.slant)
    (hne : lam ≠ lam') (s t : ℝ) : h.lineKnot hlam 0 s ≠ h.lineKnot hlam' 0 t := by
  rw [h.lineKnot_apply, h.lineKnot_apply]
  exact fun e => hne (h.eq_of_surfacePoint_eq hlam hlam' e).1

/-- **A translate of the line crosses the lane** only once, in the direction of the line. -/
theorem IsLine.isCrossing_lineKnot (h : M.IsLine) (hlam : |lam| ≤ M.slant)
    (hlam' : |lam| ≤ M.slant / 4) :
    IsCrossing M.turns M.lift M.period (fun t => h.lineKnot hlam 0 t)
      (2 * π * lam / (M.slant * M.line.length)) (2 + lam / M.slant)
      (M.line.length / (2 * π)) (M.slant * (M.line.length / (2 * π))) where
  smooth := contDiff_windingPoint _ (h.contDiff_lineVector hlam) contDiff_id
  periodic := (h.lineKnot hlam).periodic 0
  injective _ _ e := ((h.lineKnot hlam).injective e).2
  velocity t := deriv_windingPoint_ne_zero h.length_pos (h.contDiff_lineVector hlam) t
  mem_frontier := h.lineKnot_mem_frontier hlam
  slope_ne := by
    have := h.slant_spec.1
    have := h.length_pos
    have := Real.pi_pos
    positivity
  near := by
    obtain ⟨hs, -, -⟩ := h.slant_spec
    have hL : (M.line.length : ℝ) ≠ 0 := by exact_mod_cast h.length_pos.ne'
    set k : ℝ := M.line.length / (2 * π) with hk
    have hroom : |lam / M.slant| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      linarith
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |k * s| < 1 / 12 :=
      ((continuous_const.mul continuous_id).abs.tendsto 0).eventually
        (gt_mem_nhds (by simp))
    filter_upwards [hev] with s hs'
    have e : M.lineTurns (2 * π * lam / (M.slant * M.line.length) + s) =
        2 + lam / M.slant + k * s := by
      rw [lineTurns, hk]
      field_simp
      ring
    have hT : |M.lineTurns (2 * π * lam / (M.slant * M.line.length) + s) - 2| ≤ 1 / 3 := by
      rw [e, show 2 + lam / M.slant + k * s - 2 = lam / M.slant + k * s by ring]
      exact (abs_add_le _ _).trans (by linarith)
    obtain ⟨l1, l2⟩ := abs_le.1 hT
    have h3 : (3 : ℝ) ≤ M.turns := by exact_mod_cast h.turns_gt
    rw [h.lineKnot_apply, h.lineAngle_crossing hT]
    rw [e] at l1 l2 ⊢
    rw [lanePoint_eq M.turns_pos (by linarith) (by linarith)]
    congr 1
    field_simp
    ring
  meet t T e := by
    rw [lanePoint_zero M.turns_pos M.period_pos] at e
    obtain ⟨m, hm⟩ := (h.lineKnot_mem_braid_iff hlam hlam').1 (mem_iUnion.2 ⟨0, _, e.symm⟩)
    exact ⟨m, by rw [hm]; ring⟩

end Model

end FloerLinks.Greene.Sporadic

end
