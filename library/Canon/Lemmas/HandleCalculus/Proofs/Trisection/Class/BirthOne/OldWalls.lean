/-
The walls of the old pieces in the chart of a birth of indices one and two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.Chart
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.TopChange
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.TopModel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Old walls in the chart

In the chart let the cut be `a` times the regular function and the side be `y₃ - ε`.  The third of
the walls `h + bν`, `h - bν`, `W.top` may be replaced by `h + 3bν` on the chart without changing the
pieces, and then `r` times the first wall may be taken from it for every allowed factor `r`.

## Main definitions and results

* `HandleCalculus.Trisect.chartFactor ψ r`: a factor on the chart, extended by zero.
* `HandleCalculus.Trisect.exists_chartTop`: the new third wall.
* `HandleCalculus.Trisect.isRegular_chartTop`: the regular family.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus.BirthModel

theorem plateau_eq_zero_of_norm {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR0 : 0 ≤ R)
    (hR : (A + 2) ^ 2 + (B + 2) ^ 2 ≤ R ^ 2) {y : Space 3} (hy : R < ‖y‖) : plateau A B y = 0 := by
  refine plateau_eq_zero hA hB ?_
  by_contra! h
  have := norm_sq_eq y
  nlinarith [pow_lt_pow_left₀ hy hR0 two_ne_zero]

end HandleCalculus.BirthModel

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M]

/-- A factor given in the chart, extended by zero. -/
def chartFactor (ψ : OpenPartialHomeomorph M (Space 3)) (r : Space 3 → ℝ) : M → ℝ :=
  ψ.source.indicator (r ∘ ψ)

variable {ψ : OpenPartialHomeomorph M (Space 3)} {r : Space 3 → ℝ}

theorem chartFactor_of_mem {x : M} (hx : x ∈ ψ.source) : chartFactor ψ r x = r (ψ x) :=
  indicator_of_mem hx _

theorem chartFactor_of_notMem {x : M} (hx : x ∉ ψ.source) : chartFactor ψ r x = 0 :=
  indicator_of_notMem hx _

theorem chartFactor_mem_Icc (h : ∀ y, r y ∈ Icc (0 : ℝ) 1) (x : M) :
    chartFactor ψ r x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ ψ.source
  · exact chartFactor_of_mem (r := r) hx ▸ h _
  · rw [chartFactor_of_notMem hx]
    simp

variable [T2Space M] {R : ℝ}

/-- Off the ball which holds the support a factor vanishes nearby. -/
theorem chartFactor_eventually_zero (hR : closedBall 0 R ⊆ ψ.target)
    (h0 : ∀ y, R < ‖y‖ → r y = 0) {x : M} (hx : x ∉ ψ.symm '' closedBall 0 R) :
    chartFactor ψ r =ᶠ[𝓝 x] 0 := by
  have hcl : IsClosed (ψ.symm '' closedBall 0 R) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hR)).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
  by_cases hys : y ∈ ψ.source
  · rw [chartFactor_of_mem hys]
    refine h0 _ (not_le.1 fun h => hy ⟨ψ y, mem_closedBall_zero_iff.2 h, ψ.left_inv hys⟩)
  · exact chartFactor_of_notMem hys

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
  (hball : closedBall 0 128 ⊆ ψ.target) {h ν : M → ℝ} {a b ε : ℝ}
include hψ hball

/-- On the chart the third wall may be `h + 3bν`. -/
theorem exists_chartTop {W : WallTriple M} (hW : W.IsRegular)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h) (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν)
    (hl : ∀ x, W.left x = h x + b * ν x) (hr : ∀ x, W.right x = h x - b * ν x)
    (hle : ∀ x, W.top x ≤ h x + 3 * b * ν x) {η₀ : ℝ} (hsmall : ∀ x, 4 * |b * ν x| < η₀)
    (heq : ∀ x ∈ ψ.source, ‖ψ x‖ < 125 → -η₀ < h x → W.top x = h x + 3 * b * ν x) :
    ∃ c : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c ∧ (WallTriple.mk W.left W.right c).IsRegular ∧
      (WallTriple.mk W.left W.right c).piece = W.piece ∧
      (∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → c =ᶠ[𝓝 x] fun y => h y + 3 * b * ν y) ∧
      (∀ x, c x ≤ h x + 3 * b * ν x) ∧
      ∀ x, (0 ≤ c x ∨ x ∉ ψ.source) → c =ᶠ[𝓝 x] W.top := by
  let β : ContDiffBump (0 : Space 3) := ⟨122, 124, by norm_num, by norm_num⟩
  set χ := chartFactor ψ β
  have h124 : closedBall (0 : Space 3) 124 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hβ0 : ∀ y : Space 3, 124 < ‖y‖ → β y = 0 := fun y hy =>
    β.zero_of_le_dist (by simpa using hy.le)
  have hχs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_chartExtend hψ β.contDiff h124 hβ0
  have hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := chartFactor_mem_Icc fun y => ⟨β.nonneg, β.le_one⟩
  set T := fun x => h x + 3 * b * ν x
  set c := fun x => W.top x + χ x * (T x - W.top x) with hc
  have hTs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ T := hh.add (contMDiff_const.mul hν)
  have hcs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c :=
    hW.contMDiff_top.add (hχs.mul (hTs.sub hW.contMDiff_top))
  have hcT : ∀ x, c x ≤ T x := fun x => by
    have := mul_le_mul_of_nonneg_right (hχI x).2 (sub_nonneg.2 (hle x))
    simp only [hc, T] at *
    linarith
  -- slightly below the cut and above the new wall is the old one
  have key : ∀ x, (-η₀ < h x ∨ x ∉ ψ.source) → c =ᶠ[𝓝 x] W.top := by
    intro x hx
    by_cases hK : x ∈ ψ.symm '' closedBall 0 124
    · obtain ⟨y, hy, rfl⟩ := hK
      have hs := ψ.map_target (h124 hy)
      have hn : ‖ψ (ψ.symm y)‖ < 125 := by
        rw [ψ.right_inv (h124 hy)]
        linarith [mem_closedBall_zero_iff.1 hy]
      filter_upwards [ψ.open_source.mem_nhds hs,
        (ψ.continuousAt hs).norm.eventually (eventually_lt_nhds hn),
        hh.continuous.continuousAt.eventually
          (eventually_gt_nhds (hx.resolve_right fun h => h hs))] with z hzs hzn hzh
      show W.top z + χ z * (T z - W.top z) = _
      rw [show T z = W.top z from (heq z hzs hzn hzh).symm, sub_self, mul_zero, add_zero]
    · filter_upwards [chartFactor_eventually_zero (r := β) h124 hβ0 hK] with z hz
      simp [hc, χ, hz]
  have habs : ∀ x, h x ≤ -η₀ → T x < 0 := fun x hx => by
    have h1 := hsmall x
    have h2 := le_abs_self (b * ν x)
    have h3 : (0 : ℝ) ≤ |b * ν x| := abs_nonneg _
    simp only [T]
    linarith
  obtain ⟨hreg, hpiece⟩ := hW.congr_top hcs fun x hx => key x <| .inl <| by
    rw [hl, hr] at hx
    have h1 := hsmall x
    rcases hx with hx | hx <;> linarith [le_abs_self (b * ν x), neg_abs_le (b * ν x)]
  refine ⟨c, hcs, hreg, hpiece, fun x hx hn => ?_, hcT, fun x hx => key x ?_⟩
  · filter_upwards [ψ.open_source.mem_nhds hx, (ψ.continuousAt hx).norm.eventually
      (eventually_le_nhds (show ‖ψ x‖ < 122 by linarith))] with z hzs hzn
    rw [hc]
    simp [χ, chartFactor_of_mem hzs, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hzn), T]
  · refine hx.imp_left fun hc0 => not_le.1 fun hle' => ?_
    linarith [hcT x, habs x hle']

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] hψ hball in
/-- The reading of a third wall in the chart. -/
theorem top_eq_topForm {H r : Space 3 → ℝ} (ha : a ≠ 0) (y : Space 3) :
    (1 - r y) * (a * H y) + (3 - r y) * (b * (y 3 - ε)) = a * topForm r H (b / a) ε y := by
  rw [topForm]
  field_simp

/-- The family of third walls on the chart keeps the walls regular. -/
theorem isRegular_chartTop (hν : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → ν x = ψ x 3 - ε)
    (hcut : ∀ x ∈ ψ.source, h x = a * flat (morseSign 1) (ψ x)) (ha : 0 < a) (hb : 0 < b)
    {L R c : M → ℝ} (hreg : (WallTriple.mk L R c).IsRegular) (hl : ∀ x, L x = h x + b * ν x)
    (hr : ∀ x, R x = h x - b * ν x)
    (hc : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → c =ᶠ[𝓝 x] fun y => h y + 3 * b * ν y)
    {r : Space 3 → ℝ} (hr' : IsTopShape r) (hr0 : ∀ y, 119 < ‖y‖ → r y = 0) :
    (WallTriple.mk L R fun x => c x - chartFactor ψ r x * L x).IsRegular := by
  have h119 : closedBall (0 : Space 3) 119 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  refine hreg.sub_mul_left (contMDiff_chartExtend hψ hr'.contDiff h119 hr0)
    (chartFactor_mem_Icc hr'.mem_Icc) (fun x hx => ?_) fun x hx hL => ?_
  · have hxs : x ∈ ψ.source := by_contra fun h => hx (chartFactor_of_notMem h)
    rw [chartFactor_of_mem hxs] at hx
    have hn : ‖ψ x‖ ≤ 121 := by
      by_contra hn
      exact hx (hr0 _ (by linarith [not_le.1 hn]))
    show c x = 2 * L x - R x
    rw [(hc x hxs hn).self_of_nhds, hl, hr]
    ring
  by_cases hK : x ∈ ψ.symm '' closedBall 0 119
  · obtain ⟨y, hy, rfl⟩ := hK
    have hs := ψ.map_target (h119 hy)
    have hn : ‖ψ (ψ.symm y)‖ ≤ 119 := by
      rw [ψ.right_inv (h119 hy)]
      exact mem_closedBall_zero_iff.1 hy
    have he : (fun z => c z - chartFactor ψ r z * L z) =ᶠ[𝓝 (ψ.symm y)]
        (fun w => a * topForm r (flat (morseSign 1)) (b / a) ε w) ∘ ψ := by
      filter_upwards [hc _ hs (by linarith), ψ.open_source.mem_nhds hs,
        (ψ.continuousAt hs).norm.eventually
          (eventually_le_nhds (show ‖ψ (ψ.symm y)‖ < 121 by linarith))] with z hz hzs hzn
      rw [comp_apply, ← top_eq_topForm ha.ne', hz, chartFactor_of_mem hzs, hl, hν z hzs hzn,
        hcut z hzs]
      ring
    have hd : DifferentiableAt ℝ (topForm r (flat (morseSign 1)) (b / a) ε) (ψ (ψ.symm y)) :=
      (contDiff_topForm hr'.contDiff (contDiff_flat _) _ _).differentiable (by simp) _
    refine differential_ne_zero_chart hψ hs (hd.const_mul a) he ?_
    rw [fderiv_const_mul hd]
    refine smul_ne_zero ha.ne' (fderiv_topForm_flat_ne_zero hr' (morseSign_sq 1)
      Filter.EventuallyEq.rfl (div_pos hb ha) ?_)
    have h1 := he.self_of_nhds
    dsimp only [comp_apply] at h1 hx
    exact (mul_eq_zero.1 (h1.symm.trans hx)).resolve_left ha.ne'
  · have he : (fun z => c z - chartFactor ψ r z * L z) =ᶠ[𝓝 x] c := by
      filter_upwards [chartFactor_eventually_zero (r := r) h119 hr0 hK] with z hz
      simp [hz]
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => c z - chartFactor ψ r z * L z) x =
      differential (𝓡 4) 𝓘(ℝ, ℝ) c x from he.mfderiv_eq]
    exact hreg.top_ne_zero x (he.self_of_nhds.symm.trans hx) hL

end HandleCalculus.Trisect

end
