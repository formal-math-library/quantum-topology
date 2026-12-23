/-
The pushed fan near the base point of the new circle.
-/
import Canon.Lemmas.Kuperberg.FanNear
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckArrival

/-!
# The fan near the new base point

Near the base point of the circle of a new handle the fan which is pushed into the neck runs towards
the middle disc, and the first vector of the frame, which is tangent to the disc, does not wind
around it.
-/

open Set Filter Kuperberg Metric Manifold3.KKT Manifold
open IsPresentedFraming (fanVelocity IsFanNear frameGradient_sq)
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h h' : M → ℝ}
  {φ : OpenPartialHomeomorph M VecThree} {Θ : VecThree → M} {k : Fin 2 → VecThree → VecThree}
  {x : Fin 2 → VecThree} {r s : ℝ} {J : VecThree → VecThree}
  {G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The height in the chart of a neck is a smooth function. -/
theorem contMDiffAt_height (hφ : IsNeckChart h h' φ) {q : VecThree} (hq : q ∈ neckBox) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p => φ p 2) (φ.symm q) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q : VecThree => q 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff
  exact h1.contMDiffAt.comp _ ((contMDiffOn_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
    (φ.open_source.mem_nhds (φ.map_target (hφ.subset_target hq))))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the height in the chart. -/
theorem mfderiv_height (hφ : IsNeckChart h h' φ) {q : VecThree} (hq : q ∈ neckBox) (u : VecThree) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p => φ p 2) (φ.symm q)
      (mfderiv (𝓡 3) (𝓡 3) φ.symm q u : VecThree) = u 2 := by
  have hqt := hφ.subset_target hq
  have h1 := ((contMDiffAt_height hφ hq).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    (((contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
      (φ.open_target.mem_nhds hqt)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun q : VecThree => q 2) q
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.hasMFDerivAt
  have h3 := h2.congr_of_eventuallyEq (f₁ := (fun p => φ p 2) ∘ φ.symm) (by
    filter_upwards [φ.open_target.mem_nhds hqt] with q' hq'
    rw [Function.comp_apply, φ.right_inv hq'])
  exact congrArg (fun L : VecThree →L[ℝ] ℝ => L u) (hasMFDerivAt_unique h1 h3)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The gradient of the height in a frame which is constant in the chart. -/
theorem frameGradient_height (hφ : IsNeckChart h h' φ) (hG : IsChartFrame φ (neckCore s) G)
    {q : VecThree} (hq : q ∈ neckCore s) :
    frameGradient G (fun p => φ p 2) (φ.symm q) = ![0, 1, 0] := by
  funext i
  rw [frameGradient, hG q hq]
  refine (mfderiv_height hφ (neckCore_subset s hq) _).trans ?_
  have h1 : (EuclideanSpace.single i (1 : ℝ) : VecThree) 1 = (![0, 1, 0] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp
  exact h1

/-- The base point of the new circle is far from the old surface. -/
theorem neckCut_base_pos : 0 < neckCut !₂[0, -1, 0] :=
  neckCut_pos rfl

/-- **The pushed fan near the new base point.** -/
theorem RunsInNeck.isFanNear [T2Space M] (hk : RunsInNeck φ Θ k x r s)
    (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s)
    (hGc : IsChartFrame φ (neckCore s) G) (hc : ContinuousOn Θ {v | v 2 ≤ 0})
    (hinj : InjOn Θ {v | v 2 < 0})
    (hneg : ∀ v, v 2 < 0 → h (Θ v) < 0) (hnonpos : ∀ v, v 2 ≤ 0 → h (Θ v) ≤ 0) :
    IsFanNear G {p | 0 ≤ -1 * h' p} {p | -1 * h' p ≤ 0} (-1) (neckPush φ J ∘ Θ)
      (φ.symm !₂[0, -1, 0]) := by
  have hcore : (!₂[0, -1, 0] : VecThree) ∈ neckCore s := by
    refine ⟨by simp [neck], (neg_nonpos.2 hs.le).trans neckCut_base_pos.le, ?_⟩
    have h1 : (!₂[0, -1, 0] : VecThree) 2 = 0 := rfl
    rw [h1]
    norm_num
  have hbase := neckCore_subset s hcore
  have hnear : ∀ᶠ q : VecThree in 𝓝 !₂[0, -1, 0], 0 < neckCut q ∧ |q 2| < 5 / 8 := by
    have h1 : Continuous fun q : VecThree => |q 2| := by fun_prop
    have h2 : |(!₂[0, -1, 0] : VecThree) 2| < 5 / 8 := by
      have h1 : (!₂[0, -1, 0] : VecThree) 2 = 0 := rfl
      rw [h1]
      norm_num
    filter_upwards [contDiff_neckCut.continuous.continuousAt (lt_mem_nhds neckCut_base_pos),
      h1.continuousAt (gt_mem_nhds h2)] with q h3 h4 using ⟨h3, h4⟩
  refine ⟨fun p => φ p 2, contMDiffAt_height hφ hbase, fun h0 => ?_, ?_, fun y hy hyp => ?_⟩
  · have h1 := mfderiv_height hφ hbase (EuclideanSpace.single 2 1)
    rw [h0] at h1
    have h2 : (0 : ℝ) = (EuclideanSpace.single 2 1 : VecThree) 2 := h1
    simp at h2
  · have h1 := (φ.continuousAt (φ.map_target (hφ.subset_target hbase))).tendsto
    rw [φ.right_inv (hφ.subset_target hbase)] at h1
    filter_upwards [hφ.image_neckBox_mem_nhds (mem_image_of_mem φ.symm hcore),
      h1.eventually hnear] with p hp hp'
    obtain ⟨q, hq, rfl⟩ := hp
    rw [φ.right_inv (hφ.subset_target hq)] at hp' ⊢
    intro hB hΘ
    by_contra h2
    have h3 : neck q < 0 := by
      have h4 : ¬ -1 * h' (φ.symm q) ≤ 0 := hB.2
      rw [← sign_eq_neg_one_iff, ← hφ.sign_neck q hq, sign_eq_neg_one_iff]
      linarith
    have h5 : q ∈ J '' {q | neckCut q < 0} := hJ.image.symm ▸ ⟨h3, h2⟩
    obtain ⟨q₁, hq₁, rfl⟩ := h5
    have h6 : q₁ ∈ neckCore s := by
      by_contra h7
      rw [hJ.eq_self (le_of_lt hq₁) h7] at hp'
      exact hp'.1.not_gt hq₁
    obtain ⟨i, w, hw, rfl⟩ := hk.cover q₁ h6 (le_of_lt hq₁)
    have hw2 : w 2 < 0 := by
      rw [← sign_eq_neg_one_iff, ← hk.sign_eq i, sign_eq_neg_one_iff]
      exact hq₁
    refine hΘ ⟨x i + r • w, ?_, ?_⟩
    · have h7 : (x i + r • w) 2 = r * w 2 := by simp [hk.plane i]
      show 0 < -1 * (x i + r • w) 2
      rw [h7]
      have := mul_neg_of_pos_of_neg hk.pos hw2
      linarith
    · rw [Function.comp_apply, hk.apply_eq i w (mem_ball_zero_iff.1 hw).le hw2.le,
        hφ.neckPush_apply (hk.mem_box i w)]
  · have hyc : Θ y ∈ φ.symm '' neckCore s := by
      by_contra h1
      rw [Function.comp_apply, hφ.neckPush_eq_self hJ (hnonpos y hy.le) h1] at hyp
      exact h1 (hyp ▸ mem_image_of_mem φ.symm hcore)
    obtain ⟨q, hq, hqy⟩ := hyc
    have hqb := neckCore_subset s hq
    have hq0 : neckCut q ≤ 0 := (hφ.apply_nonpos_iff hqb).1 (hqy ▸ hnonpos y hy.le)
    obtain ⟨i, w, hw, -, rfl, rfl⟩ := hk.exists_eq hφ hc hinj hneg hy.le hq hq0 hqy.symm
    have hr := hk.pos
    have hw2 : w 2 = 0 := by
      have h1 : (x i + r • w) 2 = r * w 2 := by simp [hk.plane i]
      exact (mul_eq_zero.1 (h1.symm.trans hy)).resolve_left hr.ne'
    have hJp : J (k i w) = !₂[0, -1, 0] := by
      rw [Function.comp_apply, ← hqy, hφ.neckPush_apply hqb] at hyp
      exact φ.symm.injOn (hφ.subset_target (hJ.mem_neckBox hs hq0 hqb)) (hφ.subset_target hbase) hyp
    obtain ⟨hA2, h1⟩ := hk.tendsto_neckPoint hJ (i := i) hw2
    rw [hJp] at h1
    have hA : Continuous fun v : VecThree => r⁻¹ • (v - x i) := by fun_prop
    have h3 : ∀ᶠ v in 𝓝 (x i + r • w), ‖r⁻¹ • (v - x i)‖ < 1 :=
      hA.norm.continuousAt (gt_mem_nhds (by
        rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne']))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3, h1.eventually hnear]
      with v hv hv1 hv2
    obtain ⟨m, hm, he⟩ := hk.exists_fanVelocity_eq hφ hJ hs G i hv1 (hA2 v hv)
    have hv0 := hk.neckCut_neg i (hA2 v hv)
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at he
    set q := J (k i (r⁻¹ • (v - x i))) with hqdef
    have h4 : q ∈ {q | neck q < 0 ∧ q 2 ≠ 0} := hJ.image ▸ mem_image_of_mem J hv0
    have hqc : q ∈ neckCore s := ⟨h4.1.le, by linarith, hv2.2.le⟩
    have hq2 := (hJ.line _ (neckSide_eq i) _ (hk.side i _) hv0).1
    have hL2 := mul_neckLine_two_pos (neckSide_eq i) h4.1.le hq2.le
      (mul_le_one_of_mem_neckCore (neckSide_eq i) hqc) (.inl h4.1.ne)
    rw [hGc.symm_apply hqc] at he
    have hP : (neckPush φ J ∘ Θ) v = φ.symm q := by
      have h5 := hk.apply_eq i _ hv1.le (hA2 v hv).le
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at h5
      rw [Function.comp_apply, h5, hφ.neckPush_apply (hk.mem_box i _)]
    have hgrad : frameGradient G ((fun p => φ p 2) ^ 2) ((neckPush φ J ∘ Θ) v) =
        ![0, 2 * q 2, 0] := by
      rw [hP, frameGradient_sq G ((contMDiffAt_height hφ
        (neckCore_subset s hqc)).mdifferentiableAt (by simp)), frameGradient_height hφ hGc hqc,
        φ.right_inv (hφ.subset_target (neckCore_subset s hqc))]
      ext j
      fin_cases j <;> simp
    rw [hgrad, he]
    have hε2 : neckSide i * neckSide i = 1 := by
      rcases neckSide_eq i with h | h <;> rw [h] <;> norm_num
    set L := neckLine (neckSide i) q
    have h5 : 0 < q 2 * L 2 := by
      have h6 := mul_pos hq2 hL2
      rwa [mul_mul_mul_comm, hε2, one_mul] at h6
    refine ⟨?_, fun a b ha hb h => ?_⟩
    · simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
        conj_trivial, mul_zero, zero_add, add_zero]
      nlinarith [mul_pos hm h5]
    · have h6 := congrArg (fun v : VecThree => v 0) h
      have h7 := congrArg (fun v : VecThree => neckSide i * v 1) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.single_apply, mul_zero, add_zero, if_true,
        one_ne_zero, if_false] at h6 h7
      have h8 : 0 ≤ a * m * (neckSide i * L 2) := by positivity
      have h9 : 0 ≤ b * (2 * (neckSide i * q 2)) := by positivity
      have h10 : a * m * (neckSide i * L 2) = 0 := by linarith
      have h11 : a = 0 := by
        rcases mul_eq_zero.1 h10 with h | h
        · exact (mul_eq_zero.1 h).resolve_right hm.ne'
        · exact absurd h hL2.ne'
      rw [h11] at h6
      simp at h6

end FurtherProofs.KuperbergFramed

end
