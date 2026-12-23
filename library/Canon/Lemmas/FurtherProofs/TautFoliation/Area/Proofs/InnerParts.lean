/-
The inner parts of the boxes, where a flattened one-form is not under control.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Flattened
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Invariance
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Insides

/-!
# The inner parts of the boxes

A flow with discs lies in the kernel of the differential of a one-form.  The flow changed near the
discs lies in the kernel of the differential of the flattened form, except in the inner parts of the
boxes.

## Main definitions

* `FurtherProofs.TautFoliation.RimField.FlowDiscs.innerParts`: the inner parts, a closed set.

## Main results

* `FurtherProofs.TautFoliation.IsFlattened.extDeriv_newField`: the kernel off the inner parts;
* `FurtherProofs.TautFoliation.IsFlattened.eventually_of_notMem_innerParts`: along the orbits from
  the rims off the inner parts the flattened form is closed.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}

/-- The inner parts of the charts of a flow with discs. -/
def RimField.FlowDiscs.innerParts (D : FlowDiscs M N) (s : ℝ) : Set M := ⋃ i,
  {x ∈ (D.chart i).source | D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 ≤ 1 - s ∧
    |D.chart i x 2| ≤ 3 / 4 * D.halfHeight}

/-- The inner parts are a closed set. -/
theorem RimField.FlowDiscs.isClosed_innerParts [T2Space M] (D : FlowDiscs M N) {s : ℝ}
    (hs : 0 ≤ s) : IsClosed (D.innerParts s) := by
  have hδ := D.halfHeight_pos
  have hc : ∀ l, Continuous fun y : Space => y l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  set P : Set Space := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 1 - s ∧ |y 2| ≤ 3 / 4 * D.halfHeight}
  have hP : IsCompact P := by
    refine (isCompact_closedBall (0 : Space) (1 + D.halfHeight)).of_isClosed_subset
      ((isClosed_le (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
        (isClosed_le (hc 2).abs continuous_const)) fun y ⟨h1, h2⟩ => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (y 2), sq_abs (y 2)]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hsub : P ⊆ (D.chart i).target := fun y hy => D.disc_subset i
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have he : {x ∈ (D.chart i).source | D.chart i x ∈ P} = (D.chart i).symm '' P := by
    ext x
    constructor
    · exact fun hx => ⟨D.chart i x, hx.2, (D.chart i).left_inv hx.1⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(D.chart i).map_target (hsub hy), ?_⟩
      rwa [(D.chart i).right_inv (hsub hy)]
  exact he ▸ (hP.image_of_continuousOn ((D.chart i).continuousOn_symm.mono hsub)).isClosed

/-- The squared radius in the model. -/
theorem RimField.FlowBoxes.normSq_coord (B : FlowBoxes M N) (i : Fin N) (x : M) :
    normSq (B.coord i x).1 = B.radius ^ 2 * (B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2) := by
  rw [FlowBoxes.coord, toModel]
  simp [normSq_apply]
  ring

variable {B : FlowBoxes M N} {l l₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : ℝ}

/-- **Off the inner parts** the changed field lies in the kernel of the differential of a flattened
one-form. -/
theorem IsFlattened.extDeriv_newField (h : IsFlattened B.toFlowDiscs l l₀ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s)
    (hker : ∀ x (v : Space), Manifold.extDeriv (𝓡 3) l x ![B.field x, v] = 0) {x : M}
    (hx : x ∉ B.innerParts s) (v : Space) :
    Manifold.extDeriv (𝓡 3) l₀ x ![B.newField x, v] = 0 := by
  have hδ := B.halfHeight_pos
  have hr := B.isThreshold.one_lt
  have hx' : ∀ i, x ∈ (B.chart i).source → |B.chart i x 2| ≤ 3 / 4 * B.halfHeight →
      1 - s ≤ B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 := fun i hi h2 => by
    by_contra! h1
    exact hx (mem_iUnion.2 ⟨i, hi, h1.le, h2⟩)
  by_cases hc : x ∈ B.core
  · obtain ⟨i, hi, hl⟩ := mem_iUnion.1 hc
    have h1 : B.radius ^ 2 * (B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2) +
        (2 / B.halfHeight * B.chart i x 2) ^ 2 < 1 + 2 * B.thickness := by
      rw [← B.normSq_coord]
      exact hl
    have h0 : 0 ≤ B.chart i x 0 ^ 2 + B.chart i x 1 ^ 2 := by positivity
    have h2 : |B.chart i x 2| ≤ 3 / 4 * B.halfHeight := by
      have h3 : |2 / B.halfHeight * B.chart i x 2| < 3 / 2 := abs_lt_of_sq_lt_sq (by nlinarith)
        (by norm_num)
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hδ] at h3
      linarith
    have h3 := le_mul_of_one_le_left h0 (one_le_pow₀ hr.le (n := 2))
    have h4 := sq_nonneg (2 / B.halfHeight * B.chart i x 2)
    rw [h.extDeriv_eq_zero i x hi (by linarith) (abs_le.2 ⟨by linarith [hx' i hi h2],
      by linarith [B.thickness_pos]⟩)]
    rfl
  · obtain ⟨u, -, hu⟩ := h.exists_smul x hx'
    rw [B.newField_eq_of_notMem_core hc, hu, ContinuousAlternatingMap.smul_apply, hker, smul_zero]

/-- A flattened one-form is closed near the rims. -/
theorem IsFlattened.eventually_rim (h : IsFlattened B.toFlowDiscs l l₀ s) (hs : s ≤ 1 / 2)
    (hB : 4 * B.thickness ≤ s) (i : Fin N) {w : ℂ} (hw : ‖w‖ = 1) :
    ∀ᶠ y in 𝓝 (B.point i (w, 0)), Manifold.extDeriv (𝓡 3) l₀ y = 0 := by
  have hb := B.mem_box_rim hw
  have hx := B.point_mem_source i hb
  have hc : ∀ l, Continuous fun y : Space => y l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  have h1 : B.radius ^ 2 * (B.chart i (B.point i (w, 0)) 0 ^ 2 +
      B.chart i (B.point i (w, 0)) 1 ^ 2) = 1 := by
    rw [← B.normSq_coord, B.coord_point i hb, normSq_eq_norm_sq, hw, one_pow]
  have h2 : B.chart i (B.point i (w, 0)) 2 = 0 := by
    have h3 := congrArg Prod.snd (B.coord_point i hb)
    simpa [FlowBoxes.coord, toModel, B.halfHeight_pos.ne'] using h3
  have h3 : |B.chart i (B.point i (w, 0)) 0 ^ 2 + B.chart i (B.point i (w, 0)) 1 ^ 2 - 1| < s := by
    have h4 := B.isThreshold.one_lt
    have h5 := B.isThreshold.sq_lt
    have h6 := B.thickness_pos
    rw [abs_lt]
    constructor <;> nlinarith
  have hch := (B.chart i).continuousAt hx
  have h4 : ∀ᶠ y in 𝓝 (B.point i (w, 0)), |B.chart i y 0 ^ 2 + B.chart i y 1 ^ 2 - 1| < s :=
    hch.eventually ((((((hc 0).pow 2).add ((hc 1).pow 2)).sub continuous_const).abs).continuousAt
      |>.eventually (gt_mem_nhds h3))
  have h5 : ∀ᶠ y in 𝓝 (B.point i (w, 0)), |B.chart i y 2| < B.halfHeight :=
    hch.eventually ((hc 2).abs.continuousAt.eventually (gt_mem_nhds (by
      simpa only [h2, abs_zero] using B.halfHeight_pos)))
  filter_upwards [h4, h5, (B.chart i).open_source.mem_nhds hx] with y h4 h5 h6
  exact h.extDeriv_eq_zero i y h6 h5.le h4.le

/-- **Along an orbit that comes from a rim** and has met no inner part, a flattened one-form is
closed. -/
theorem IsFlattened.eventually_of_notMem_innerParts [T2Space M]
    (h : IsFlattened B.toFlowDiscs l l₀ s) (hs : s ≤ 1 / 2) (hB : 4 * B.thickness ≤ s)
    (hker : ∀ x (v : Space), Manifold.extDeriv (𝓡 3) l x ![B.field x, v] = 0) {ψ : ℝ → M → M}
    (hψ : IsFlowOf ψ B.newField) {i : Fin N} {w : ℂ} (hw : ‖w‖ = 1) {x : M}
    (hx : Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (w, 0))))
    (hno : ∀ t ≤ 0, ψ t x ∉ B.innerParts s) :
    ∀ᶠ y in 𝓝 x, Manifold.extDeriv (𝓡 3) l₀ y = 0 := by
  have hs0 : 0 ≤ s := by linarith [B.thickness_pos]
  obtain ⟨T, hT, hT0⟩ := ((hx.eventually (h.eventually_rim hs hB i hw).eventually_nhds).and
    (eventually_le_atBot 0)).exists
  have h1 := eventually_extDeriv_eq_zero_flow hψ h.isSmoothForm
    (B.isClosed_innerParts hs0).isOpen_compl
    (fun y hy v => h.extDeriv_newField hs hB hker hy v) (x := ψ T x) (T := -T) (fun t ht => ?_) hT
  · rwa [← hψ.map_add, neg_add_cancel, hψ.map_zero] at h1
  · rw [uIcc_of_le (by linarith)] at ht
    rw [← hψ.map_add]
    exact hno _ (by linarith [ht.2])

end FurtherProofs.TautFoliation

end
