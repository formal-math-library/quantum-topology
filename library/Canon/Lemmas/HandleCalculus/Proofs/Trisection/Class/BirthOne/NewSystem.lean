/-
The last new walls are a wall system of the field with the pair.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.NewWalls

/-!
# The wall system after a birth

With a factor slightly below one on the core, the new walls are a wall system of the field which is
read as the model field in the chart.

## Main results

* `HandleCalculus.Trisect.IsBirthWallData.isWallSystem`.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus.BirthModel

/-- The function with the pair at its two zeros. -/
theorem height_axisPoint (s : Fin 3 → ℝ) {u : ℝ} (hu : u ^ 2 = 1) :
    height s 0 (axisPoint 3 u) = -(2 / 3) * u := by
  have hn : ‖axisPoint 3 u‖ ^ 2 ≤ 1024 := by
    rw [norm_sq_eq, axisPoint_apply_zero, hu]
    simp [transSq]
  simp only [height, coeff, cutoff_eq_one hn, axisPoint_apply_zero, transForm,
    axisPoint_apply_succ]
  norm_num
  linear_combination u / 3 * hu

end HandleCalculus.BirthModel

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {ψ : OpenPartialHomeomorph M (Space 3)} {a ε b μ : ℝ} {h h' ν c : M → ℝ}
  {X Y : M → EuclideanSpace ℝ (Fin 4)} {φY : ℝ → M → M}

theorem mixShape_one (μ : ℝ) : mixShape μ 1 = fun y => (1 - μ) * plateau 55 78 y := by
  funext y
  simp [mixShape]

/-- **The last walls are a wall system.** -/
theorem IsBirthWallData.isWallSystem (hD : IsBirthWallData ψ a ε b h h' ν c)
    (hflow : IsConvergentFlow Y φY)
    (hreg : (birthWalls ψ (mixShape μ 1) h h' ν c b).IsRegular)
    (hl : IsFlowCut Y fun x => h' x + b * ν x) (hr : IsFlowCut Y fun x => h' x - b * ν x)
    (h3 : IsFlowCut Y fun x => h' x + 3 * b * ν x)
    (hln : ∀ p i, IsLinearZero Y p i → (h' p + b * ν p < 0 ↔ i ≤ 1))
    (hrn : ∀ p i, IsLinearZero Y p i → (h' p - b * ν p < 0 ↔ i ≤ 1))
    (hout : ∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x))
    (hc : ∀ x ∉ ψ.symm '' closedBall 0 120, c x = 0 →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) c x (X x))
    (hcn : ∀ p ∉ ψ.source, ∀ i, IsLinearZero Y p i → (c p < 0 ↔ i ≤ 2))
    (hzero : ∀ p ∈ ψ.source, ∀ i, IsLinearZero Y p i →
      i ≤ 2 ∧ ∃ u : ℝ, u ^ 2 = 1 ∧ ψ p = axisPoint 3 u)
    (hμ : μ ∈ Ioc (0 : ℝ) 1)
    (hpos : ∀ y : Space 3, ‖y‖ ≤ 110 →
      topForm (fun z => (1 - μ) * plateau 55 78 z) (height (morseSign 1) 0) (b / a) ε y = 0 →
      0 < fderiv ℝ (topForm (fun z => (1 - μ) * plateau 55 78 z) (height (morseSign 1) 0)
        (b / a) ε) y (flowField (morseSign 1) y))
    (hμ3 : μ < 3 * (b / a * ε)) :
    IsWallSystem Y φY (birthWalls ψ (mixShape μ 1) h h' ν c b) := by
  rw [mixShape_one] at hreg ⊢
  set r : Space 3 → ℝ := fun z => (1 - μ) * plateau 55 78 z with hrdef
  have h110 : ∀ y, 110 < ‖y‖ → r y = 0 := fun y hy => by
    rw [hrdef]
    simp only [plateau_eq_zero_of_norm (R := 110) (by norm_num : (0 : ℝ) ≤ 55)
      (by norm_num : (0 : ℝ) ≤ 78) (by norm_num) (by norm_num) hy, mul_zero]
  set T := (birthWalls ψ r h h' ν c b).top
  have hfar : ∀ x ∉ ψ.symm '' closedBall 0 110, T =ᶠ[𝓝 x] fun y => c y + (h' y - h y) := by
    intro x hx
    filter_upwards [chartFactor_eventually_zero (r := r) (hD.subset_target (by norm_num)) h110 hx]
      with y hy
    simp [T, birthWalls, hy]
  refine {
    hflow with
    cut_left := hl
    cut_right := hr
    cut_top := ⟨hreg.contMDiff_top, fun x hx => ?_⟩
    left_neg_iff := hln
    right_neg_iff := hrn
    top_neg_iff := fun p i hp => ?_
    top_pos_of_neg := hreg.top_pos_of_neg
    top_neg_of_pos := hreg.top_neg_of_pos
    top_eq_near := hreg.top_eq_near
    indep_left_right := hreg.indep_left_right }
  · by_cases h1 : x ∈ ψ.symm '' closedBall 0 110
    · obtain ⟨y, hy, rfl⟩ := h1
      have hyt : y ∈ ψ.target := hD.subset_target (by norm_num) hy
      have hxs := ψ.map_target hyt
      have hn : ‖ψ (ψ.symm y)‖ ≤ 110 := by
        rw [ψ.right_inv hyt]
        exact mem_closedBall_zero_iff.1 hy
      have he := hD.top_eventuallyEq (r := r) hxs (hn.trans_lt (by norm_num))
      have hd : DifferentiableAt ℝ (topForm r (height (morseSign 1) 0) (b / a) ε)
          (ψ (ψ.symm y)) :=
        (contDiff_topForm (contDiff_const.mul (contDiff_plateau _ _)) (contDiff_height _ _) _
          _).differentiable (by simp) _
      rw [differential_eq_fderiv_of_chart hD.mem_atlas hxs (hd.const_mul a) he, hread _ hxs hn,
        fderiv_const_mul hd]
      refine mul_pos hD.scale_pos (hpos _ hn ?_)
      have h2 := he.self_of_nhds
      dsimp only [comp_apply] at h2
      exact (mul_eq_zero.1 (h2.symm.trans hx)).resolve_left hD.scale_pos.ne'
    by_cases h2 : x ∈ ψ.symm '' closedBall 0 120
    · obtain ⟨y, hy, rfl⟩ := h2
      have hyt : y ∈ ψ.target := hD.subset_target (by norm_num) hy
      have hxs := ψ.map_target hyt
      have hn : ‖ψ (ψ.symm y)‖ ≤ 121 := by
        rw [ψ.right_inv hyt]
        linarith [mem_closedBall_zero_iff.1 hy]
      have he : T =ᶠ[𝓝 (ψ.symm y)] fun z => h' z + 3 * b * ν z := by
        filter_upwards [hfar _ h1, hD.top_eq _ hxs hn] with z hz1 hz2
        rw [hz1, hz2]
        ring
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) T (ψ.symm y) =
        differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => h' z + 3 * b * ν z) (ψ.symm y) from he.mfderiv_eq]
      exact h3.pos _ (he.self_of_nhds.symm.trans hx)
    · have h46 : x ∉ ψ.symm '' closedBall 0 46 := fun e =>
        h1 (image_mono (closedBall_subset_closedBall (by norm_num)) e)
      have he : T =ᶠ[𝓝 x] c := by
        filter_upwards [hfar _ h1, hD.new_eventuallyEq h46] with z hz1 hz2
        rw [hz1, hz2, sub_self, add_zero]
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) T x = differential (𝓡 4) 𝓘(ℝ, ℝ) c x from
        he.mfderiv_eq, hout x h2]
      exact hc x h2 (he.self_of_nhds.symm.trans hx)
  · by_cases hps : p ∈ ψ.source
    · obtain ⟨hi, u, hu, hpu⟩ := hzero p hps i hp
      have hn2 : ‖axisPoint 3 u‖ ^ 2 = 1 := by
        rw [norm_sq_eq, axisPoint_apply_zero, hu]
        simp [transSq]
      have hn : ‖ψ p‖ < 121 := by
        rw [hpu]
        nlinarith [norm_nonneg (axisPoint 3 u)]
      have hT : T p = a * topForm r (height (morseSign 1) 0) (b / a) ε (ψ p) :=
        (hD.top_eventuallyEq (r := r) hps hn).self_of_nhds
      have hr1 : r (axisPoint 3 u) = 1 - μ := by
        have h0 := transSq_nonneg (axisPoint 3 u)
        have := norm_sq_eq (axisPoint 3 u)
        simp only [hrdef]
        rw [plateau_eq_one (by norm_num) (by norm_num) (by rw [axisPoint_apply_zero, hu]; norm_num)
          (by nlinarith), mul_one]
      refine iff_of_true ?_ hi
      show T p < 0
      rw [hT, hpu, topForm, height_axisPoint _ hu, hr1,
        show axisPoint 3 u 3 = 0 from axisPoint_apply_succ u (2 : Fin 3)]
      refine mul_neg_of_pos_of_neg hD.scale_pos ?_
      have hu1 : |u| ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
      nlinarith [abs_le.1 hu1, hμ.1]
    · have h110' : p ∉ ψ.symm '' closedBall 0 110 := fun ⟨y, hy, e⟩ =>
        hps (e ▸ ψ.map_target (hD.subset_target (by norm_num) hy))
      show T p < 0 ↔ _
      rw [(hfar p h110').self_of_nhds]
      simp only [hD.eq_off p hps, sub_self, add_zero]
      exact hcn p hps i hp

end HandleCalculus.Trisect

end
