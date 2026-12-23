/-
Orbifolds which are covered by charts at the vertices of a web.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.ConeLift
import Canon.Lemmas.FurtherProofs.WebHomology.Turnover
import Canon.Lemmas.FurtherProofs.WebHomology.VertexSphere

/-!
# Orbifolds covered by charts at the vertices

Along the axes, off the origin, the corner map is the square of a complex coordinate.  So an
orbifold is one of a web if charts at the vertices of the web lift to all of it.

## Main results

* `FurtherProofs.WebHomology.exists_vertexMap_eq_sq`: the corner map along an axis.
* `FurtherProofs.WebHomology.isBifold_of_isConeLift`
-/

open scoped Manifold ContDiff Topology
open Set Filter GaugeAnalysis.WebAtlas

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold.OrbifoldSpace TightWeb

/-- Along the first axis the corner map is the square of a complex coordinate. -/
private theorem exists_eq_sq_tip {t : ℝ} (ht : 0 < t) : ∃ F b : Space → Space,
    F (t • tip 0) = 0 ∧ IsDiffeoAt F (t • tip 0) ∧ IsDiffeoAt b 0 ∧
      ∀ᶠ x in 𝓝 (t • tip 0), vertexMap x = b (sq (F x)) := by
  set x₀ := t • tip 0 with hx₀
  have hn : ‖x₀‖ = t := by rw [hx₀, norm_smul, norm_tip, mul_one, Real.norm_of_nonneg ht.le]
  have hz : toPlane x₀ = 0 := by rw [hx₀, ← ofPlane_zero, toPlane_smul_ofPlane ht]
  have hp : 0 < ‖x₀‖ + x₀ 0 := by
    rw [hn, hx₀]
    simp [tip]
    linarith
  have hp' : ∀ᶠ x in 𝓝 x₀, 0 < ‖x‖ + x 0 :=
    (show Continuous fun x : Space => ‖x‖ + x 0 by fun_prop).continuousAt.eventually_const_lt hp
  have hP := contDiffAt_toPlane hp
  have hn' := contDiffAt_norm ℝ (n := ∞) (x := x₀) (norm_ne_zero_iff.1 (hn ▸ ht.ne'))
  have h1 : ∀ᶠ x in 𝓝 x₀, 1 + toPlane x ^ 4 ≠ 0 := by
    have h2 : ContinuousAt (fun x => 1 + toPlane x ^ 4) x₀ :=
      continuousAt_const.add (hP.continuousAt.pow 4)
    exact h2.eventually_ne (by simp [hz])
  obtain ⟨d, hd, hd0, hdd⟩ := exists_smooth_sqrt
    (c := fun x => 2 * √3 * (1 + toPlane x ^ 4)⁻¹) (x := x₀) (by
      filter_upwards [hp', h1] with x hx h1
      exact contDiffAt_const.mul ((contDiffAt_const.add ((contDiffAt_toPlane hx).pow 4)).inv h1))
    (by simp [hz])
  refine ⟨fun x => split.symm (‖x‖ - t, d x * toPlane x),
    fun v => (t + (split v).1) ^ 2 • ofPlane (split v).2, by simp [hn, hz], ⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hp', hd] with x hx hdx
    exact split.symm.contDiff.contDiffAt.comp x (((contDiffAt_norm ℝ fun h => by
      simp [h] at hx).sub contDiffAt_const).prodMk (hdx.mul (contDiffAt_toPlane hx)))
  · have h2 := (hn'.differentiableAt (by simp)).hasFDerivAt
    have h3 := (hP.differentiableAt (by simp)).hasFDerivAt
    have h4 := (split.symm : ℝ × ℂ →L[ℝ] Space).hasFDerivAt.comp x₀
      ((h2.sub_const t).prodMk (hd.differentiableAt.hasFDerivAt.mul h3))
    have h5 := h2.smul ((contDiff_ofPlane.differentiable (by simp) _).hasFDerivAt.comp x₀ h3)
    have h6 := h5.unique ((hasFDerivAt_id x₀).congr_of_eventuallyEq (by
      filter_upwards [hp'] with x hx using norm_smul_ofPlane_toPlane hx))
    refine bijective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h7 := split.symm.injective (((congrArg (· v) (HasFDerivAt.fderiv h4)).symm.trans hv).trans
      (map_zero split.symm).symm)
    simp [hz, hd0] at h7
    simpa [h7.1, h7.2] using (congrArg (· v) h6).symm
  · refine IsDiffeoAt.of_leftInverse (g := fun y => split.symm (√‖y‖ - t, toPlane y)) ?_ ?_ ?_
    · exact .of_contDiff (((contDiff_const.add split.contDiff.fst).pow 2).smul
        (contDiff_ofPlane.comp split.contDiff.snd))
    · have h8 : (t + (split 0).1) ^ 2 • ofPlane (split 0).2 = t • x₀ := by
        simp [ofPlane_zero, hx₀, smul_smul, pow_two]
      have h9 : 0 < ‖t • x₀‖ + (t • x₀) 0 := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul, ← mul_add]
        exact mul_pos ht hp
      have h10 : ‖t • x₀‖ ≠ 0 := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, hn]
        positivity
      rw [h8]
      exact (split.symm.contDiff.contDiffAt.comp _ ((((contDiffAt_norm ℝ
        (norm_ne_zero_iff.1 h10)).sqrt h10).sub contDiffAt_const).prodMk
          (contDiffAt_toPlane h9))).differentiableAt (n := ∞) (by simp)
    · filter_upwards [(continuous_fst.comp split.continuous).continuousAt.eventually_const_lt
        (by simpa using ht : -t < (split 0).1)] with v hv
      have h8 : 0 < t + (split v).1 := by
        simp at hv
        linarith
      rw [toPlane_smul_ofPlane (by positivity), norm_smul, norm_ofPlane, mul_one,
        Real.norm_of_nonneg (by positivity), Real.sqrt_sq h8.le, add_sub_cancel_left]
      exact split.symm_apply_apply v
  · filter_upwards [hp', h1, hdd] with x hx h1 hdx
    have h8 : (d x * toPlane x) ^ 2 = vertexFun (toPlane x) := by
      rw [mul_pow, hdx, vertexFun]
      ring
    conv_lhs => rw [← norm_smul_ofPlane_toPlane hx, vertexMap_smul (norm_nonneg x),
      vertexMap_ofPlane h1, ← h8]
    simp [GaugeAnalysis.WebAtlas.sq]

/-- **Along an axis**, off the origin, the corner map is the square of a complex coordinate. -/
theorem exists_vertexMap_eq_sq {x : Space} (hx : x ≠ 0) (h : vertexMap x ∈ tripod) :
    ∃ f b : Space → Space, f 0 = x ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b 0 ∧
        ∀ᶠ v in 𝓝 0, vertexMap (f v) = b (GaugeAnalysis.WebAtlas.sq v) := by
  obtain ⟨k, s, hs, hk⟩ := mem_tripod_iff_exists.1 h
  -- the axis is carried to the first one
  obtain ⟨A, hA, -⟩ := exists_isometry_tip (Equiv.swap k 0)
  obtain ⟨B, hB⟩ := exists_vertexMap_comp_eq (image_tripod_eq hA)
  have hx0 := norm_pos_iff.2 hx
  have h1 : ‖x‖ ^ 2 = s := by
    rw [← norm_vertexMap, hk, norm_smul, norm_tip, mul_one, Real.norm_of_nonneg hs]
  have h2 : vertexMap (B x) = vertexMap (‖x‖ • tip 0) := by
    have h3 := vertexMap_ofPlane (z := 0) (by simp)
    rw [vertexFun_zero, ofPlane_zero] at h3
    rw [hB, hk, map_smul, hA, Equiv.swap_apply_left, vertexMap_smul hx0.le, h1, h3]
  obtain ⟨g, hg⟩ := vertexMap_eq_iff_exists_evenFlip.1 h2
  let C := B.trans (evenFlip g)
  have hC (y : Space) : vertexMap y = A.symm (vertexMap (C y)) := by
    have h3 : vertexMap (B y) = vertexMap (C y) := vertexMap_eq_iff_exists_evenFlip.2 ⟨g, rfl⟩
    rw [← h3, hB, A.symm_apply_apply]
  obtain ⟨F, b, hF0, hF, hb, hFb⟩ := exists_eq_sq_tip hx0
  have hCx : C x = ‖x‖ • tip 0 := hg
  rw [← hCx] at hF0 hF hFb
  have h3 := isDiffeoAt_iff.1 (hF.comp (.of_linear C.toContinuousLinearEquiv))
  have h4 : h3.localInverse (F (C x)) = x := h3.localInverse_eventuallyEq_left.self_of_nhds
  have h5 := h3.localInverse_isLocalDiffeomorphAt
  have h6 := h3.localInverse_eventuallyEq_right
  have h7 := h5.contMDiffAt.continuousAt.tendsto
  rw [h4, hF0] at h7
  rw [hF0] at h4
  refine ⟨h3.localInverse, A.symm ∘ b, h4, hF0 ▸ h5,
    isDiffeoAt_iff.1 ((IsDiffeoAt.of_linear A.symm.toContinuousLinearEquiv).comp hb), ?_⟩
  filter_upwards [h7.eventually (C.continuous.continuousAt.eventually hFb), hF0 ▸ h6] with v hv hv'
  have h8 : F (C (h3.localInverse v)) = v := hv'
  rw [hC, hv, h8]
  rfl

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [Orbifold.OrbifoldSpace (𝓡 3) N]
  {K V : Set N} {ι : Type*} {c : ι → Space → N} {f : ι → Space → Cover (𝓡 3) N}

/-- **Charts at the vertices which cover the orbifold** and lift make it an orbifold of the web. -/
theorem isBifold_of_isConeLift (hc : ∀ i, IsConeChart K V (c i)) (hf : ∀ i, IsConeLift (c i) (f i))
    (hs : ∀ y, ∃ i x, f i x = y) (hr : ∀ y : Cover (𝓡 3) N, y ∈ regular ↔ proj y ∉ K) :
    IsBifold K V := by
  have hK (i : ι) (x : Space) : c i x ∈ K ↔ x ∈ tripod := by rw [← (hc i).preimage_web]; rfl
  have hV (i : ι) (x : Space) : c i x ∈ V ↔ x = 0 := by
    rw [← mem_singleton_iff, ← (hc i).preimage_vertices]
    rfl
  have h0 : (0 : Space) ∈ tripod := mem_tripod_iff_exists.2 ⟨0, 0, le_rfl, (zero_smul ℝ _).symm⟩
  have hx0 (x : Space) : vertexMap x = 0 ↔ x = 0 := by
    rw [← norm_eq_zero, norm_vertexMap, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨hr, fun {y} hy => ?_, fun {y} hy => ?_, fun {y} hy => ?_⟩
  all_goals
    obtain ⟨i, x, rfl⟩ := hs y
    rw [(hf i).proj_apply] at hy
  · rw [hK] at hy
    have hx : vertexMap x ≠ 0 := fun h => hy (h ▸ h0)
    refine Manifold.isLocalDiffeomorphAt_of_comp_right ((hf i).isLocalDiffeomorph x) ?_
    rw [show proj ∘ f i = c i ∘ vertexMap from funext (hf i).proj_apply]
    exact (isLocalDiffeomorphAt_vertexMap (not_not.1 ((vertexMap_mem_tripod_iff x).not.1 hy))).comp
      (hg := (hc i).isLocalDiffeomorphOn ⟨_, hx⟩)
  · rw [Set.mem_sdiff, hK, hV] at hy
    obtain ⟨g, b, rfl, hg, hb, hgb⟩ := exists_vertexMap_eq_sq ((hx0 x).not.1 hy.2) hy.1
    have hs0 : GaugeAnalysis.WebAtlas.sq 0 = 0 := by simp [GaugeAnalysis.WebAtlas.sq]
    have hb0 : b 0 = vertexMap (g 0) := by rw [hgb.self_of_nhds, hs0]
    refine ⟨f i ∘ g, c i ∘ b, rfl, hg.comp (hg := (hf i).isLocalDiffeomorph _),
      hb.comp (hg := (hc i).isLocalDiffeomorphOn ⟨_, fun h => hy.2 (hb0 ▸ h)⟩), ?_⟩
    filter_upwards [hgb] with v hv
    rw [Function.comp_apply, (hf i).proj_apply, hv]
    rfl
  · rw [hV, hx0] at hy
    subst hy
    exact ⟨f i, c i, rfl, (hf i).isLocalDiffeomorph 0, hc i, .of_forall (hf i).proj_apply⟩

end FurtherProofs.WebHomology
