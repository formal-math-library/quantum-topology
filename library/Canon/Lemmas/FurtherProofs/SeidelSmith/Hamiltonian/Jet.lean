/-
Smooth maps with prescribed values and derivatives on a closed set.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Prescribed values and derivatives

Values and derivatives along some directions are prescribed on a closed set of a vector space.  If
near each point of this set a smooth map has them, then a smooth map of the whole space does.

## Main results

* `SeidelSmith.exists_contDiff_jet`
-/

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

/-- **Gluing of values and derivatives.**  If the values `h` and the derivatives `ξ` along the
directions given by `T` are on a closed set those of smooth maps near each of its points, then they
are those of a smooth map of the whole space. -/
theorem exists_contDiff_jet {V V' V₀ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup V₀]
    [NormedSpace ℝ V₀] (T : V₀ →L[ℝ] V) {Z : Set V} (hZ : IsClosed Z) {h : V → V'}
    {ξ : V → V₀ →L[ℝ] V'}
    (hloc : ∀ z ∈ Z, ∃ (U : Set V) (g : V → V'), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ y ∈ U ∩ Z, g y = h y ∧ (fderiv ℝ g y).comp T = ξ y) :
    ∃ g : V → V', ContDiff ℝ ∞ g ∧ ∀ y ∈ Z, g y = h y ∧ (fderiv ℝ g y).comp T = ξ y := by
  have hloc' : ∀ z, ∃ (U : Set V) (g : V → V'), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ y ∈ U ∩ Z, g y = h y ∧ (fderiv ℝ g y).comp T = ξ y := fun z => by
    by_cases hz : z ∈ Z
    · exact hloc z hz
    · exact ⟨Zᶜ, 0, hZ.isOpen_compl, hz, contDiffOn_const, fun y hy => (hy.1 hy.2).elim⟩
  choose U g hU hzU hg hgZ using hloc'
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) isClosed_univ U hU
    fun z _ => mem_iUnion.2 ⟨z, hzU z⟩
  have hgf : ∀ i, ∀ y ∈ tsupport (f i), ContDiffAt ℝ ∞ (g i) y := fun i y hy =>
    (hg i).contDiffAt ((hU i).mem_nhds (hf i hy))
  refine ⟨fun y => ∑ᶠ i, f i y • g i y,
    (f.contMDiff_finsum_smul fun i y hy => (hgf i y hy).contMDiffAt).contDiff, fun y hy => ?_⟩
  -- near `y` the sum is finite
  have h1 : ∀ᶠ z in 𝓝 y, ∑ᶠ i, f i z • g i z = ∑ i ∈ f.fintsupport y, f i z • g i z := by
    filter_upwards [f.eventually_finsupport_subset y] with z hz
    refine finsum_eq_sum_of_support_subset _ fun i hi => hz ?_
    rw [SmoothPartitionOfUnity.mem_finsupport]
    exact fun h0 => hi (by simp [h0])
  have h2 : ∀ᶠ z in 𝓝 y, ∑ i ∈ f.fintsupport y, f i z = 1 := by
    filter_upwards [f.eventually_finsupport_subset y] with z hz
    exact f.sum_finsupport' z (mem_univ z) hz
  have hfd : ∀ i, DifferentiableAt ℝ (f i) y := fun i =>
    (f i).contMDiff.contDiff.differentiable (by simp) y
  have hgy : ∀ i ∈ f.fintsupport y, DifferentiableAt ℝ (g i) y ∧ g i y = h y ∧
      (fderiv ℝ (g i) y).comp T = ξ y := fun i hi => by
    rw [SmoothPartitionOfUnity.mem_fintsupport_iff] at hi
    exact ⟨(hgf i y hi).differentiableAt (by simp), hgZ i y ⟨hf i hi, hy⟩⟩
  have h3 : ∑ i ∈ f.fintsupport y, fderiv ℝ (f i) y = 0 := by
    rw [← fderiv_fun_sum fun i _ => hfd i, Filter.EventuallyEq.fderiv_eq h2, fderiv_const_apply]
  refine ⟨?_, ?_⟩
  · refine h1.self_of_nhds.trans ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [(hgy i hi).2.1], ← Finset.sum_smul,
      h2.self_of_nhds, one_smul]
  · rw [Filter.EventuallyEq.fderiv_eq h1,
      fderiv_fun_sum fun i hi => (hfd i).fun_smul (hgy i hi).1]
    ext v
    have h4 : ∀ i ∈ f.fintsupport y, fderiv ℝ (fun z => f i z • g i z) y (T v) =
        f i y • ξ y v + fderiv ℝ (f i) y (T v) • h y := fun i hi => by
      rw [fderiv_fun_smul (hfd i) (hgy i hi).1, (hgy i hi).2.1, ← (hgy i hi).2.2]
      simp
    rw [ContinuousLinearMap.comp_apply, sum_apply, Finset.sum_congr rfl h4,
      Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, h2.self_of_nhds, one_smul,
      ← sum_apply, h3]
    simp

end SeidelSmith
