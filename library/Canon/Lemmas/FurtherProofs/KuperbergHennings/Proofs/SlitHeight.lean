/-
The ends of the lines of a page at the slits.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageHeights
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The ends of the lines at the slits

The lines of a page reach the slits transversally.  So the height at which a line ends there is a
smooth function of the line.

## Main results

* `FurtherProofs.KuperbergHennings.PageLines.contDiffAt_heightInv_zero`
-/

open Set Filter Manifold.SpunDomain
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings.PageLines

variable {f : Plane → ℝ} {slit base top : Set Plane} {L : PageLines f slit base top}

/-- **The ends of the lines at the slits** depend smoothly on the line. -/
theorem contDiffAt_heightInv_zero (h : IsDefining f) {q : ℝ × ℝ}
    (hq : q.2 ^ 2 < L.rise (q.1, heightInv 1 L.heights q 0)) :
    ContDiffAt ℝ ∞ (fun r => heightInv 1 L.heights r 0) q := by
  obtain ⟨hy, hg0, -⟩ := heightInv_mem (L := L) h q le_rfl
  have hg := (heightInv_eq_zero (L := L) h q).resolve_right hq.ne'
  have hcont : Continuous fun r => heightInv 1 L.heights r 0 :=
    (isHeight h).continuousOn_heightInv.comp_continuous (f := fun r => (r, 0)) (by fun_prop)
      fun r => le_refl (0 : ℝ)
  set y := heightInv 1 L.heights q 0
  let P : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  have hG : ContDiffAt ℝ ∞ (L.gap ∘ P) (q, y) := (L.contDiff_gap.comp P.contDiff).contDiffAt
  have hinv : (fderiv ℝ (L.gap ∘ P) (q, y) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have h1 : fderiv ℝ (L.gap ∘ P) (q, y) = (fderiv ℝ L.gap (q.1, y)).comp P :=
      (((L.contDiff_gap.differentiable (by simp)) (q.1, y)).hasFDerivAt.comp (q, y)
        P.hasFDerivAt).fderiv
    have h2 : fderiv ℝ L.gap (q.1, y) (0, 1) ≠ 0 :=
      (L.fderiv_gap_pos (q.1, y) hy hg0 (hg.trans_lt one_pos)).ne'
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h2), ?_⟩
    ext
    simp [h1, P]
  refine (hG.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq ?_
  have h1 : ContinuousAt (fun r : ℝ × ℝ => (r, heightInv 1 L.heights r 0)) q := by fun_prop
  have h2 : ContinuousAt (fun r : ℝ × ℝ => L.rise (r.1, heightInv 1 L.heights r 0)) q :=
    ContinuousAt.comp (f := fun r : ℝ × ℝ => (r.1, heightInv 1 L.heights r 0)) (g := L.rise)
      (continuousAt_rise h (q := (q.1, y)) hy hg0) (by fun_prop)
  have h3 : ContinuousAt (fun r : ℝ × ℝ => r.2 ^ 2) q := by fun_prop
  filter_upwards [h1.eventually (hG.eventually_apply_eq_iff_implicitFunction (by simp) hinv),
    h3.eventually_lt h2 hq] with r hr hr'
  exact (hr.1 (((heightInv_eq_zero (L := L) h r).resolve_right hr'.ne').trans hg.symm)).symm

end FurtherProofs.KuperbergHennings.PageLines

end
