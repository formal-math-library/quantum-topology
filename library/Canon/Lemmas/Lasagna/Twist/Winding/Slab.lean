/-
Motions of the picture plane, carried to a slab about it without touching the other strands.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Plane motions in a slab

A family of diffeomorphisms of the picture plane with support in an open set `O` is the trace of
a family of `ℂ × ℝ` with support away from any closed set `S` that does not meet `O × {0}`, equal
to the product with the identity near the plane.  So plane pictures are moved while the strands
that pierce the plane stay, together with their tangents and framings.

## Main results

* `Lasagna.Winding.exists_isSupportedFamily_slab`: the family.
* `Lasagna.Winding.fderiv_slab`: its differential on the plane.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.Winding

/-- **A plane motion in a slab, off a closed set.** -/
theorem exists_isSupportedFamily_slab {O : Set ℂ} {θ : ℝ → ℂ → ℂ}
    (hθ : Manifold.IsSupportedFamily O θ) {S : Set LevelSheet.Slice} (hS : IsClosed S)
    (hSO : ∀ w ∈ O, (w, (0 : ℝ)) ∉ S) :
    ∃ Θ, Manifold.IsSupportedFamily Sᶜ Θ ∧
      (∀ t p, (Θ t p).2 = p.2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t w z, |z| < δ → Θ t (w, z) = (θ t w, z) := by
  obtain ⟨C, hC, hCO, hid⟩ := hθ.2.2.2
  obtain ⟨u, v, -, hv, hCu, h0v, huv⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x := (0 : ℝ))) hS.isOpen_compl (by
      rintro ⟨w, z⟩ ⟨hw, hz⟩
      obtain rfl : z = 0 := hz
      exact hSO w (hCO hw))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hC' : Manifold.IsSupportedFamily C θ :=
    ⟨hθ.1, hθ.2.1, hθ.2.2.1, C, hC, subset_rfl, hid⟩
  have hfam := hC'.fibre_fst β.contDiff β.hasCompactSupport.isCompact (subset_refl _)
    (fun a ha => image_eq_zero_of_notMem_tsupport ha)
  refine ⟨_, hfam.mono ?_, fun t p => rfl, ε / 4, by positivity, fun t w z hz => ?_⟩
  · rintro ⟨w, z⟩ ⟨hw, hz⟩
    refine huv ⟨hCu hw, hεv ?_⟩
    rw [β.tsupport_eq] at hz
    exact Metric.closedBall_subset_ball (half_lt_self hε) hz
  · have h1 : β z = 1 := β.one_of_mem_closedBall (by
      simpa [β, Metric.mem_closedBall, Real.dist_eq] using hz.le)
    simp only [h1, mul_one]

/-- A stage that is the product with the identity near the plane has there the product
differential. -/
theorem fderiv_slab {Φ : LevelSheet.Slice → LevelSheet.Slice} {φ : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hφ : Differentiable ℝ φ) (h : ∀ w z, |z| < δ → Φ (w, z) = (φ w, z)) (w : ℂ)
    (v : LevelSheet.Slice) :
    fderiv ℝ Φ (w, 0) v = (fderiv ℝ φ w v.1, v.2) := by
  have he : Φ =ᶠ[𝓝 (w, (0 : ℝ))] fun p => (φ p.1, p.2) := by
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (show |((w, (0 : ℝ)) : LevelSheet.Slice).2| < δ by simpa using hδ)] with p hp
    exact h p.1 p.2 hp
  have hd : HasFDerivAt (fun p : LevelSheet.Slice => (φ p.1, p.2))
      (((fderiv ℝ φ w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℝ)) (w, 0) :=
    (((hφ w).hasFDerivAt).comp (w, (0 : ℝ)) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [he.fderiv_eq, hd.fderiv]
  rfl

end Lasagna.Winding

end
