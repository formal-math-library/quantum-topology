/-
Lemmas of `FreePair`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# A small pair of circles in a coordinate

The lemmas of `FloerAnalysis.LINK.FreePair` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Link.isDisc_chart_symm'`
-/

open Set Metric Function Complex

open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

variable {τ l : ℝ}

/-- A coordinate of the maximal atlas after an affine change of the plane is a disc. -/
theorem isDisc_chart_symm' {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (k : ℂ) {a : ℂ}
    (ha : a ≠ 0) :
    BP.IsDisc (fun z => φ.symm (k + a * z)) {z | k + a * z ∈ φ.target} := by
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ => k + a * z :=
    fun z => (differentiableAt_id.const_mul a).const_add k |>.mdifferentiableAt
  have hr : ContDiff ℝ ∞ fun z : ℂ => k + a * z := contDiff_const.add
    (contDiff_const.mul contDiff_id)
  have hsymm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target := fun y hy =>
    ⟨(contMDiffOn_symm_of_mem_maximalAtlas hφ y hy).1,
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ y hy).2.restrict_scalars ℝ).of_le le_top⟩
  refine ⟨φ.open_target.preimage hr.continuous, hsymm.comp hr.contMDiff.contMDiffOn fun _ hz => hz,
    fun z hz z' hz' h => mul_left_cancel₀ ha (add_left_cancel (φ.symm.injOn hz hz' h)),
    fun z hz => BP.det_mfderiv_pos_of_complex ?_ ?_⟩
  · exact (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)).comp z (hc z)
  · have hm : φ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
    rw [show (fun z : ℂ => φ.symm (k + a * z)) = φ.symm ∘ fun z => k + a * z from rfl,
      mfderiv_comp z (hm.mdifferentiableAt_symm hz) (hc z)]
    refine (hm.symm.mfderiv_injective hz).comp ?_
    have hd : fderiv ℂ (fun z : ℂ => k + a * z) z = a • ContinuousLinearMap.id ℂ ℂ :=
      ((hasFDerivAt_id z).const_mul a |>.const_add k).fderiv
    have hinj : Injective (fderiv ℂ (fun z : ℂ => k + a * z) z) := fun u v huv => by
      simpa [hd, ha] using huv
    rw [mfderiv_eq_fderiv]
    exact hinj

end FloerAnalysis.Link

end
