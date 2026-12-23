/-
A connection with the grading three.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Grade
import Canon.Lemmas.GaugeAnalysis.ClosedTwoSpheresFlow
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.ConstantFamily

/-!
# The grading three

On two three-spheres, the second of radius `1 / s²`, three eigenvalues of the Hessians less a small
number rise on the way to the connection that is `s (i, j, k)` on the first sphere and trivial on
the second.  So the grading of that connection is three and no other class; in particular it is not
five, so the sign of the count matters.

* `GaugeAnalysis.SphereGrade.isGrade_twoForm_iff`: the grading.
-/

open Set Filter Topology
open InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace GaugeAnalysis.SphereGrade

variable {ε : ℝ} {hε : 0 < ε}

/-- The eigenvectors of the shifted Hessians of the two spheres. -/
theorem mem_eigenspace_twoModel (π : (loopFreeFamily (twoModel hε)).Element) {A : Form TwoThree}
    (hA : IsConnection A) (δ μ : ℝ) (u : Pair TwoThree) :
    u ∈ SpectralFlow.eigenspace (shiftedHessian (loopFreeFamily (twoModel hε)) π δ A) μ ↔
      IsSmoothPair u ∧ extendedHessian (twoModel hε) A u = (μ + δ) • u := by
  rw [eigenspace_shiftedHessian _ π δ hA, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h := congrArg toPair (SpectralFlow.mem_eigenspace_toPMap_iff.1 hv)
    rw [toPair_shiftedEnd, hessian_twoModel, map_smul, sub_eq_iff_eq_add, ← add_smul] at h
    exact ⟨isSmoothPair_toPair v, h⟩
  · rintro ⟨hu, h⟩
    refine ⟨ofPair _ u hu, SpectralFlow.mem_eigenspace_toPMap_iff.2 (toPair_injective ?_),
      toPair_ofPair _ _⟩
    rw [toPair_shiftedEnd, hessian_twoModel, map_smul, toPair_ofPair, h, add_smul,
      add_sub_cancel_right]

/-- **The grading of the connection that is `s (i, j, k)` on the first sphere is three**, and
nothing else, when the second has radius `1 / s²`. -/
theorem isGrade_twoForm_iff {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 50)
    (π : (loopFreeFamily (twoModel (pow_pos hs 2))).Element) (i : ZMod 8) :
    IsGrade (loopFreeFamily (twoModel (pow_pos hs 2))) π (twoForm s) i ↔ i = 3 := by
  have hline : IsPath (0 : Form TwoThree) (twoForm s) fun t => twoForm (t * s) := by
    refine ⟨by simp [twoForm_zero], by simp, fun t => isConnection_twoForm _, fun a => ?_⟩
    simp only [← smul_twoForm]
    exact contMDiff_fst.smul (((isConnection_twoForm s) a).1.comp contMDiff_snd)
  have hflow : ∀ᶠ δ in 𝓝[>] (0 : ℝ), SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian (loopFreeFamily (twoModel (pow_pos hs 2))) π δ (twoForm (t * s)))
      0 1 3 := by
    filter_upwards [Ioc_mem_nhdsGT (show 0 < 2 * s ^ 2 by positivity)] with δ hδ
    exact isSpectralFlow_twoForm hs.le hs1 hδ.1
      (hδ.2.trans (radialValue_mem hs.le (hs1.trans (by norm_num))).1) _
      fun t μ u => mem_eigenspace_twoModel π (isConnection_twoForm _) δ μ u
  exact ⟨fun h => (eq_of_isGrade h hline hflow.frequently).symm,
    fun h => h ▸ (isGrade_iff_eventually _ π).2 ⟨_, 3, hline, hflow, rfl⟩⟩

end GaugeAnalysis.SphereGrade
