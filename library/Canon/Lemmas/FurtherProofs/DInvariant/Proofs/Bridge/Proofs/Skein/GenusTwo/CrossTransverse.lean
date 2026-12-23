import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Laws
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.SmoothLoop
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Smooth loops which cross once, made transverse

`Surface.CrossOnce` is topological: two smooth loops which cross once may be tangent.  At such a
point the second loop is, in a band about the first, the graph of a function of changing sign
over the first variable; adding to the function a small multiple of the parameter, cut off near
the point, keeps the number of common points and makes the crossing transverse.  The loops so
obtained form a smooth family, so a diffeomorphism isotopic to the identity carries one to the
other.

## Main results

* `FurtherProofs.DInvariant.Surface.IsSmoothLoop.exists_simpleClosedCurve`: a loop as a
  parametrised curve of period one. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Canon

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- A loop is the image of a simple closed curve of period one. -/
theorem IsSmoothLoop.exists_simpleClosedCurve {C : Set S} (h : IsSmoothLoop (𝓡 2) C) :
    ∃ γ : SimpleClosedCurve (𝓡 2) S, γ.range = C := by
  obtain ⟨c, hc, hper, hd, hinj, rfl⟩ := h.exists_periodic
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨⟨fun t => c (2 * Real.pi * t),
    hc.comp (contDiff_const.mul contDiff_id).contMDiff, fun t => ?_, fun s t e => ?_,
    fun t => ?_⟩, ?_⟩
  · change c (2 * Real.pi * (t + 1)) = c (2 * Real.pi * t)
    rw [mul_add, mul_one, hper]
  · obtain ⟨k, hk⟩ := hinj _ _ e
    refine ⟨-k, mul_left_cancel₀ hpi ?_⟩
    push_cast
    linarith
  · have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [show (fun t => c (2 * Real.pi * t)) = c ∘ fun t => 2 * Real.pi * t from rfl,
      mfderiv_comp (I' := 𝓘(ℝ, ℝ)) t (hc.mdifferentiableAt (by simp))
        h2.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, h2.hasFDerivAt.fderiv]
    intro h0
    refine hd (2 * Real.pi * t) (ContinuousLinearMap.ext_ring ?_)
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (2 * Real.pi * t) ((1 : ℝ) • (2 * Real.pi)) = 0 := h0
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (2 * Real.pi * t)
    have h4 : D ((2 * Real.pi) • (1 : ℝ)) = 0 :=
      (congrArg D (mul_comm (2 * Real.pi) 1)).trans h3
    rw [map_smul] at h4
    exact (smul_eq_zero.1 h4).resolve_left hpi
  · exact (mul_left_surjective₀ hpi).range_comp c

end FurtherProofs.DInvariant.Surface
