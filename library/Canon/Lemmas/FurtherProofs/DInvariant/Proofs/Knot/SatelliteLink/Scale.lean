import Canon.Lemmas.Knot.TubeFamily
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Rescaling the pattern of a satellite

Only the isotopy class of the pattern inside the solid tori matters.  In particular the disc
coordinates may be scaled by a positive factor, as long as they stay inside the open disc.

## Main results

* `FurtherProofs.DInvariant.Knot.isCoreFamily_expScale`: scaling the disc coordinate is a core
  family. -/

open scoped Manifold ContDiff

open Metric (sphere)

open Real

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

/-- Multiplying the disc coordinate by `exp (l u)` is a core family. -/
theorem isCoreFamily_expScale (l : ℝ) :
    IsCoreFamily fun u p => (p.1, (Real.exp (l * u) : ℂ) * p.2) := by
  have hne : ∀ u, ((Real.exp (l * u) : ℝ) : ℂ) ≠ 0 := fun u =>
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine ⟨?_, fun u t w => rfl, fun u t => by simp, fun u p q h₂ h₁ =>
    ⟨mul_left_cancel₀ (hne u) h₂, h₁⟩, fun u p => ?_⟩
  · exact (contDiff_fst.comp contDiff_snd).prodMk ((Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))).mul
        (contDiff_snd.comp contDiff_snd))
  · let A : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap
      (Real.exp (l * u) • ContinuousLinearMap.id ℝ ℂ)
    have hA : (fun p : ℝ × ℂ => (p.1, (Real.exp (l * u) : ℂ) * p.2)) = A := by
      funext p
      simp [A, Prod.map, Complex.ofReal_exp]
    rw [hA, A.fderiv]
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [A, ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.mk.injEq,
      ContinuousLinearMap.id_apply, smul_apply] at h
    exact Prod.ext h.1 (smul_right_injective ℂ (Real.exp_pos _).ne' h.2)

end FurtherProofs.DInvariant.Knot
