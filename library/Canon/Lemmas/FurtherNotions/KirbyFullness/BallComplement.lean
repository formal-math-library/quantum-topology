/-
The complement of finitely many balls in a connected open set is connected.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.SupportedBalls
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complement of finitely many balls

Disjoint embedded closed balls do not separate a connected open set of a Euclidean space of
dimension at least two.

## Main result

* `FurtherNotions.IsBallFamily.isPreconnected_sdiff`
-/

open Set Function Metric
open scoped ContDiff Topology

namespace FurtherNotions

/-- A subset of a connected set does not separate it if it is covered by disjoint open sets, none of
which is separated by it. -/
theorem isPreconnected_sdiff_iUnion {X ι : Type*} [TopologicalSpace X] {U : Set X} {O B : ι → Set X}
    (hU : IsPreconnected U) (hO : ∀ i, IsOpen (O i)) (hOU : ∀ i, O i ⊆ U)
    (hd : Pairwise (Disjoint on O)) (hBO : ∀ i, B i ⊆ O i) (hB : IsOpen (U \ ⋃ i, B i))
    (hc : ∀ i, IsConnected (O i \ B i)) : IsPreconnected (U \ ⋃ i, B i) := by
  classical
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  have hsub : ∀ i, O i \ B i ⊆ U \ ⋃ i, B i := fun i z hz => by
    refine ⟨hOU i hz.1, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain rfl : i = j := hd.eq (not_disjoint_iff.2 ⟨z, hz.1, hBO j hj⟩)
    exact hz.2 hj
  choose p hp using fun i => (hc i).nonempty
  let g : X → Bool := fun z => if h : ∃ i, z ∈ O i then f (p h.choose) else f z
  have hg : ∀ i, ∀ z ∈ O i, g z = f (p i) := fun i z hz => by
    have h : ∃ i, z ∈ O i := ⟨i, hz⟩
    have e : h.choose = i := hd.eq (not_disjoint_iff.2 ⟨z, h.choose_spec, hz⟩)
    rw [show g z = f (p h.choose) from dif_pos h, e]
  have hgf : ∀ z ∈ U \ ⋃ i, B i, g z = f z := fun z hz => by
    by_cases h : ∃ i, z ∈ O i
    · obtain ⟨i, hi⟩ := h
      rw [hg i z hi]
      exact (hc i).isPreconnected.constant (hf.mono (hsub i)) (hp i)
        ⟨hi, fun h => hz.2 (mem_iUnion.2 ⟨i, h⟩)⟩
    · exact dif_neg h
  rw [← hgf x hx, ← hgf y hy]
  refine hU.constant (fun z hz => ContinuousAt.continuousWithinAt ?_) hx.1 hy.1
  by_cases h : ∃ i, z ∈ O i
  · obtain ⟨i, hi⟩ := h
    exact continuousAt_const.congr (Filter.eventuallyEq_of_mem ((hO i).mem_nhds hi)
      fun w hw => (hg i w hw).symm)
  · have hz' : z ∈ U \ ⋃ i, B i := ⟨hz, fun h' => h ((mem_iUnion.1 h').imp fun i hi => hBO i hi)⟩
    exact (hf.continuousAt (hB.mem_nhds hz')).congr (Filter.eventuallyEq_of_mem (hB.mem_nhds hz')
      fun w hw => (hgf w hw).symm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The outside of the unit ball is connected. -/
theorem isConnected_compl_closedBall (hE : 1 < Module.rank ℝ E) :
    IsConnected (closedBall (0 : E) 1)ᶜ := by
  have h := (isConnected_compl_singleton_of_one_lt_rank hE (0 : E)).image
    (fun x => (1 + ‖x‖⁻¹) • x) (ContinuousOn.smul (continuousOn_const.add
      (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx)) continuousOn_id)
  convert h
  ext x
  simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_singleton_iff]
  constructor
  · intro hx
    have h0 : 0 < ‖x‖ := one_pos.trans hx
    have h1 : ‖x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    have h2 : ‖(1 - ‖x‖⁻¹) • x‖ = ‖x‖ - 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, inv_mul_cancel₀ h0.ne', one_mul]
    have h3 : ‖x‖ - 1 ≠ 0 := by linarith
    refine ⟨(1 - ‖x‖⁻¹) • x, fun h => h3 (by rw [← h2, h, norm_zero]), ?_⟩
    rw [h2, smul_smul]
    convert one_smul ℝ x
    field_simp
    ring
  · rintro ⟨y, hy, rfl⟩
    have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, inv_mul_cancel₀ h0.ne', one_mul]
    linarith

/-- **Disjoint closed balls do not separate** a connected open set. -/
theorem IsBallFamily.isPreconnected_sdiff [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {U : Set E}
    {f : ι → E → E} {r : ℝ} (hr : 0 < r) (hE : 1 < Module.rank ℝ E) (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : IsBallFamily r U f) :
    IsPreconnected (U \ ⋃ i, f i '' closedBall 0 r) := by
  obtain ⟨F, hF, hFf⟩ := (hf.comp_smul hr).exists_isEmbeddedFamily hU
  have hB : ∀ i, f i '' closedBall 0 r = F i '' closedBall 0 1 := fun i => by
    have e : closedBall (0 : E) r = (fun v => r • v) '' closedBall (0 : E) 1 := by
      rw [image_smul, smul_unitClosedBall, Real.norm_of_nonneg hr.le]
    rw [e, image_image]
    exact image_congr fun v hv => (hFf i v hv).symm
  have hi : ∀ i, Injective (F i) := fun i x y h => (hF.eq_of_eq h).2
  have hopen : ∀ i, IsOpenMap (F i) := fun i => by
    have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
    refine IsOpenMap.of_nhds_le fun x => ?_
    have h := ((hF.contDiff i).contDiffAt (x := x)).hasStrictFDerivAt (by simp)
    exact (h.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (hF.bijective_fderiv i x).2)).ge
  simp only [hB]
  refine isPreconnected_sdiff_iUnion hc (O := fun i => range (F i))
    (fun i => (hopen i).isOpen_range) (fun i => range_subset_iff.2 (hF.mem i))
    (fun i j hij => disjoint_left.2 ?_)
    (fun i => image_subset_range _ _) (hU.sdiff (isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall 0 1).image (hF.contDiff i).continuous).isClosed)) fun i => ?_
  · rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact hij (hF.eq_of_eq h).1.symm
  · rw [← image_univ, ← image_sdiff (hi i), ← compl_eq_univ_sdiff]
    exact (isConnected_compl_closedBall hE).image _ (hF.contDiff i).continuous.continuousOn

end FurtherNotions
