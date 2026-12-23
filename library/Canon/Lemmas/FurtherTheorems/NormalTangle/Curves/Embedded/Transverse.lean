/-
Framed curves that leave the cube transversally.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.HalfLine
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.Lines

/-!
# Framed curves that leave the cube transversally

Baez and Dolan's tangles may touch the walls of the cube.  A small push makes them meet the walls
only at their ends, and there transversally.

## Main definitions

* `FurtherTheorems.FramedCurves.IsTransverse f`: the curves `f` do so.

## Main results

* `FurtherTheorems.FramedCurves.IsCubeTangle.exists_isTransverse`
-/

open Set Function Filter Topology FloerAnalysis.OneManifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  {f : W → EuclideanSpace ℝ (Fin (k + 2))}
  {e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The curves meet the walls of the cube only at their ends, and there transversally. -/
structure IsTransverse (f : W → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  mem_Ioo (w : W) (i : Fin (k + 1)) : f w i.castSucc ∈ Ioo (0 : ℝ) 1
  height_mem (w : W) (hw : (𝓡∂ 1).IsInteriorPoint w) : f w height ∈ Ioo (0 : ℝ) 1
  transverse (w : W) (hw : (𝓡∂ 1).IsBoundaryPoint w) :
    0 < (1 - 2 * f w height) * ⟪EuclideanSpace.single height (1 : ℝ),
      mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w (EuclideanSpace.single 0 1)⟫

variable [CompactSpace W]

/-- A smooth function vanishes at the ends of the curves, grows from there inwards, and is positive
on the rest of the curves. -/
private theorem exists_endFunction (h : IsCubeTangle f e) :
    ∃ B : EuclideanSpace ℝ (Fin (k + 2)) → ℝ, ContDiff ℝ ∞ B ∧ (∀ w, 0 ≤ B (f w)) ∧
      (∀ w, (𝓡∂ 1).IsInteriorPoint w → 0 < B (f w)) ∧ ∀ p, (𝓡∂ 1).IsBoundaryPoint p →
        B (f p) = 0 ∧ 0 < fderiv ℝ B (f p) (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f p
          (EuclideanSpace.single 0 1)) := by
  have hemb : Topology.IsClosedEmbedding f := h.contMDiff.continuous.isClosedEmbedding h.injective
  have key : ∀ p, (𝓡∂ 1).IsBoundaryPoint p → ∃ b : EuclideanSpace ℝ (Fin (k + 2)) → ℝ,
      ContDiff ℝ ∞ b ∧ b (f p) = 0 ∧ (∀ w, w ≠ p → 0 < b (f w)) ∧ 0 < fderiv ℝ b (f p)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f p (EuclideanSpace.single 0 1)) := by
    intro p hp
    set u : EuclideanSpace ℝ (Fin (k + 2)) :=
      mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f p (EuclideanSpace.single 0 1) with hu
    have hu0 : u ≠ 0 := fun h0 => one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
      (h.injective_mfderiv p (h0.trans (map_zero _).symm)))
    have hU : ∀ᶠ w in 𝓝[≠] p, 0 < ⟪u, f w - f p⟫ := by
      have := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ)
        (tendsto_slope ((h.contMDiff p).mdifferentiableAt (by simp)) hp)
      filter_upwards [this.eventually_const_lt (real_inner_self_pos.2 hu0)] with w hw
      rw [real_inner_smul_right] at hw
      exact lt_of_not_ge fun h =>
        hw.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (coord_nonneg p w)) h)
    obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ w, f w ∈ Metric.ball (f p) ρ → w ≠ p →
        0 < ⟪u, f w - f p⟫ := by
      rw [eventually_nhdsWithin_iff, hemb.nhds_eq_comap, eventually_comap] at hU
      obtain ⟨ρ, hρ, h'⟩ := Metric.eventually_nhds_iff_ball.1 hU
      exact ⟨ρ, hρ, fun w hw => h' _ hw w rfl⟩
    let χ : ContDiffBump (f p) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
    have hχ : ContDiff ℝ ∞ χ := χ.contDiff
    refine ⟨fun x => χ x * ⟪u, x - f p⟫ + (1 - χ x), (hχ.mul (contDiff_const.inner ℝ
      (contDiff_id.sub contDiff_const))).add (contDiff_const.sub hχ), ?_, fun w hw => ?_, ?_⟩
    · simp [χ.eventuallyEq_one.eq_of_nhds]
    · rcases lt_or_ge (dist (f w) (f p)) ρ with hd | hd
      · change 0 < χ (f w) * ⟪u, f w - f p⟫ + (1 - χ (f w))
        rcases χ.nonneg.eq_or_lt with h0 | h0
        · rw [← h0]
          norm_num
        · exact add_pos_of_pos_of_nonneg (mul_pos h0 (hρ' w hd hw)) (sub_nonneg.2 χ.le_one)
      · simp [χ.zero_of_le_dist hd]
    · have : (fun x => χ x * ⟪u, x - f p⟫ + (1 - χ x)) =ᶠ[𝓝 (f p)]
          fun x => innerSL ℝ u x - ⟪u, f p⟫ := by
        filter_upwards [χ.eventuallyEq_one] with x hx
        simp [hx, inner_sub_right]
      rw [this.fderiv_eq, ((innerSL ℝ u).hasFDerivAt.sub_const _).fderiv]
      exact real_inner_self_pos.2 hu0
  classical
  choose! b hb hb0 hbw hbp using key
  set P := (finite_boundary W).toFinset
  have hP : ∀ {p}, p ∈ P ↔ (𝓡∂ 1).IsBoundaryPoint p := by simp [P, ModelWithCorners.boundary]
  refine ⟨fun x => ∏ p ∈ P, b p x, contDiff_prod fun p hp => hb p (hP.1 hp),
    fun w => Finset.prod_nonneg fun p hp => ?_, fun w hw => Finset.prod_pos fun p hp => ?_,
    fun p hp => ⟨Finset.prod_eq_zero (hP.2 hp) (hb0 p hp), ?_⟩⟩
  · rcases eq_or_ne w p with rfl | hw
    · exact (hb0 w (hP.1 hp)).ge
    · exact (hbw p (hP.1 hp) w hw).le
  · exact hbw p (hP.1 hp) w fun h =>
      ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw (h ▸ hP.1 hp)
  · have hR : 0 < ∏ q ∈ P.erase p, b q (f p) := Finset.prod_pos fun q hq =>
      hbw q (hP.1 (Finset.mem_of_mem_erase hq)) p (Finset.ne_of_mem_erase hq).symm
    have hd : Differentiable ℝ fun x => ∏ q ∈ P.erase p, b q x :=
      (contDiff_prod fun q hq => hb q (hP.1 (Finset.mem_of_mem_erase hq))).differentiable (by simp)
    simp only [← Finset.mul_prod_erase P _ (hP.2 hp)]
    rw [fderiv_fun_mul ((hb p hp).differentiable (by simp) _) (hd _), hb0 p hp, zero_smul, zero_add]
    exact mul_pos hR (hbp p hp)

theorem IsCubeTangle.exists_isTransverse [IsManifold (𝓡∂ 1) ∞ W] (h : IsCubeTangle f e) :
    ∃ f' e', AreCubeIsotopic f e f' e' ∧ IsTransverse f' := by
  obtain ⟨B, hB, hB0, hB1, hB2⟩ := exists_endFunction h
  let θ : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) := fun x =>
    WithLp.toLp 2 (fun _ => 1 / 2) - x +
      ((B x - 1) * (1 / 2 - x height)) • EuclideanSpace.single height 1
  have hθh : ∀ x, θ x height = B x * (1 / 2 - x height) := fun x => by
    simp [θ]
    ring
  have hθi : ∀ x (i : Fin (k + 1)), θ x i.castSucc = 1 / 2 - x i.castSucc := fun x i => by
    simp [θ, Fin.castSucc_ne_last]
  have hθ : ContDiff ℝ ∞ θ := by
    unfold θ
    fun_prop
  obtain ⟨R, hR⟩ := (isCompact_range h.contMDiff.continuous).isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 2)))
    R).exists_bound_of_continuousOn (hθ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 2)))
    R).exists_bound_of_continuousOn hB.continuous.continuousOn
  have hf : ∀ w, f w ∈ Metric.closedBall 0 R := fun w => hR (mem_range_self w)
  obtain ⟨ε, hε, hε1, hεC, hεM⟩ : ∃ ε > 0, ε ≤ 1 / 2 ∧ ε * |C| ≤ 1 / 2 ∧ ε * |M| ≤ 1 := by
    have hpos : 0 < 2 + 2 * |C| + |M| := by positivity
    refine ⟨1 / (2 + 2 * |C| + |M|), by positivity, ?_, ?_, ?_⟩
    · exact one_div_le_one_div_of_le two_pos (by linarith [abs_nonneg C, abs_nonneg M])
    · rw [one_div_mul_eq_div, div_le_iff₀ hpos]
      linarith [abs_nonneg M]
    · rw [one_div_mul_eq_div, div_le_iff₀ hpos]
      linarith [abs_nonneg C]
  have hB' : ∀ w, ε * B (f w) ∈ Icc 0 1 := fun w => ⟨mul_nonneg hε.le (hB0 w),
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hM _ (hf w)).trans (le_abs_self M)))
      hε.le).trans hεM⟩
  have hmf : ∀ w, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w := fun w =>
    (h.contMDiff w).mdifferentiableAt (by simp)
  have hlip : ∀ w w', ‖θ (f w) - θ (f w')‖ ≤ |C| * ‖f w - f w'‖ := fun w w' =>
    (convex_closedBall 0 R).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hθ.differentiable (by simp) x) (fun x hx => (hC x hx).trans (le_abs_self C))
      (hf w') (hf w)
  have hc : ∀ w i, f w i + (ε • θ (f w)) i ∈ Icc (0 : ℝ) 1 := fun w i => by
    induction i using Fin.lastCases with
    | last =>
      have h1 := h.mem_Icc w height
      have h2 := hB' w
      simp only [PiLp.smul_apply, hθh, smul_eq_mul, ← mul_assoc]
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    | cast i =>
      have := h.mem_Icc w i.castSucc
      simp only [PiLp.smul_apply, hθi, smul_eq_mul]
      constructor <;> nlinarith [this.1, this.2]
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective fun w => f w + s • ε • θ (f w) := fun s hs w w' hw => by
    have h1 : f w - f w' = (s * ε) • (θ (f w') - θ (f w)) := by
      rw [smul_sub, mul_smul, mul_smul, sub_eq_sub_iff_add_eq_add]
      exact (show f w + _ = f w' + _ from hw).trans (add_comm _ _)
    have h2 := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 hε.le)] at h2
    refine h.injective (sub_eq_zero.1 (norm_eq_zero.1 ?_))
    have h3 := hlip w' w
    rw [norm_sub_rev (f w')] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hs.1 hε.le)
    have h5 := mul_le_mul hs.2 hεC (by positivity) zero_le_one
    nlinarith [norm_nonneg (f w - f w')]
  obtain ⟨e', he'⟩ := h.exists_line (Θ := fun x => ε • θ x) (hθ.const_smul ε) hc
    (fun w hw => by simp [hθh, (hB2 w hw).1]) hi fun w => by
      set u := FieldTheoryResults.FramedCurves.cross (e w) with hu
      have hu0 : 0 < ‖u‖ :=
        norm_pos_iff.2 (FieldTheoryResults.FramedCurves.cross_ne_zero (h.linearIndependent w))
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm u (fderiv ℝ θ (f w) u))
      have h2 := (fderiv ℝ θ (f w)).le_of_opNorm_le ((hC _ (hf w)).trans (le_abs_self C)) u
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε.le hu0.le)
      have h4 := mul_le_mul_of_nonneg_right hεC (sq_nonneg ‖u‖)
      have h5 := mul_le_mul_of_nonneg_left h1 hε.le
      have h6 := pow_pos hu0 2
      refine ⟨u, real_inner_self_pos.2 (norm_pos_iff.1 hu0), ?_⟩
      rw [fderiv_fun_const_smul (hθ.differentiable (by simp) _), smul_apply, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
  refine ⟨_, e', he', fun w i => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have := h.mem_Icc w i.castSucc
    simp only [PiLp.add_apply, PiLp.smul_apply, hθi, smul_eq_mul]
    constructor <;> nlinarith [this.1, this.2]
  · have h1 := h.mem_Icc w height
    have h2 := hB' w
    have h3 := mul_pos hε (hB1 w hw)
    simp only [PiLp.add_apply, PiLp.smul_apply, hθh, smul_eq_mul, ← mul_assoc]
    constructor <;> nlinarith [h1.1, h1.2, h2.2]
  · have hθ' : Differentiable ℝ fun x => x + ε • θ x :=
      differentiable_id.add ((hθ.const_smul ε).differentiable (by simp))
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (k + 2)), mfderiv (𝓡∂ 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w (EuclideanSpace.single 0 1) = u := ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ := hB2 w hw
    have h3 : (fderiv ℝ θ (f w) u) height = fderiv ℝ B (f w) u * (1 / 2 - f w height) := by
      have h4 := (EuclideanSpace.proj (𝕜 := ℝ) height).hasFDerivAt.comp (f w)
        (hθ.differentiable (by simp) (f w)).hasFDerivAt
      have h5 := (hB.differentiable (by simp) (f w)).hasFDerivAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) height).hasFDerivAt.const_sub (1 / 2))
      have h6 := congrArg (· u) (h4.unique (h5.congr_of_eventuallyEq (.of_forall hθh)))
      simpa [h1, mul_comm] using h6
    have h4 : 0 ≤ (1 - 2 * f w height) * u height := by
      have := inner_mfderiv_nonneg (hmf w) hw
        (y := (1 - 2 * f w height) • EuclideanSpace.single height (1 : ℝ)) fun q => ?_
      · simpa [real_inner_smul_left, hu, EuclideanSpace.inner_single_left] using this
      · have := h.mem_Icc q height
        simp only [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
        rcases h.height_eq w hw with h0 | h0 <;> rw [h0] <;> linarith [this.1, this.2]
    have h5 := mfderiv_comp_apply hθ' (hmf w) (EuclideanSpace.single 0 1)
    rw [h5, hu,
      fderiv_fun_add differentiableAt_fun_id ((hθ.const_smul ε).differentiable (by simp) _),
      fderiv_fun_const_smul (hθ.differentiable (by simp) _)]
    rw [hu] at h2
    have h6 := mul_pos hε h2
    simp only [PiLp.add_apply, PiLp.smul_apply, hθh, h1, EuclideanSpace.inner_single_left, map_one,
      add_apply, smul_apply, h3, smul_eq_mul, one_mul, zero_mul, mul_zero, add_zero, fderiv_fun_id,
      ContinuousLinearMap.id_apply]
    rcases h.height_eq w hw with h0 | h0 <;> rw [h0] at h4 ⊢ <;> nlinarith

end FurtherTheorems.FramedCurves
