/-
The motion of the circles of latitude near a vertex of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Conformal
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.OfficialReflection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Share

/-!
# The motion of the circles of latitude near a vertex

The circles of latitude of a line in the projective plane shrink to a vertex at both ends of their
family.  Then the motion which carries the middle circle to them moves all points off the opposite
line to the vertex.  In the affine chart about the vertex it is a dilation, up to a bounded change
of the coordinates, so it is nearly conformal.

## Main results

* `FurtherProofs.InstantonKnot.IsLatitudeMotion.eventually_image_subset`: the points move to the
  vertex.
* `FurtherProofs.InstantonKnot.IsLatitudeMotion.exists_condition_derivMatrix_le`: the motion is
  nearly conformal.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Kirby
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- At the vertices the circles of latitude are small. -/
theorem tendsto_latitudeScale {j : Fin 3} (hj : j ≠ 2) :
    Tendsto latitudeScale (𝓝 ((j : ℕ) : ℝ)) (𝓝 0) := by
  have h1 : Continuous latitudeScale := by
    unfold latitudeScale
    fun_prop
  refine (h1.tendsto _).trans_eq (congrArg 𝓝 ?_)
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp [latitudeScale]

/-- The logarithms of the factors of the dilation by `c` in the affine chart `j`. -/
private def dilationRate (j : Fin 3) (c : ℝ) (i : Fin 3) : ℝ := if i = j then 0 else Real.log c

/-- **The dilation** in the affine chart. -/
private theorem monomial_dilationRate {j : Fin 3} {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 4)) :
    monomial (.refl _) (dilationRate j c) (chartInv j y) = chartInv j (c • y) := by
  rw [monomial_chartInv]
  congr 1
  have h (i : Fin 2) : Real.exp (dilationRate j c (j.succAbove i) - dilationRate j c j) = c := by
    rw [dilationRate, dilationRate, if_neg (Fin.succAbove_ne j i), if_pos rfl, sub_zero,
      Real.exp_log hc]
  simp only [Equiv.refl_symm, Equiv.refl_apply, h, vec_succAbove]
  exact (map_smul toR4 c (toR4.symm y)).trans (congrArg (c • ·) (toR4.apply_symm_apply y))

/-- Near a vertex the linear factors are those of a dilation, up to bounded ones. -/
private theorem eventually_latitudeRate_sub {j : Fin 3} (hj : j ≠ 2) :
    ∀ᶠ t in 𝓝[Ioo 0 1] ((j : ℕ) : ℝ),
      latitudeRate t - dilationRate j √(latitudeScale t) ∈ Icc (-2) 2 := by
  rw [eventually_nhdsWithin_iff]
  have h1 {t : ℝ} (ht : t ∈ Ioo 0 1) (h : ∀ i, ![1 - t, t, 2 * t * (1 - t)] i ≤
      4 * (if i = j then 1 else latitudeScale t) ∧ (if i = j then 1 else latitudeScale t) ≤
        4 * ![1 - t, t, 2 * t * (1 - t)] i) :
      latitudeRate t - dilationRate j √(latitudeScale t) ∈ Icc (-2) 2 := by
    have h0 := sub_pos.2 ht.2
    have h2 : 0 < latitudeScale t := mul_pos (mul_pos four_pos ht.1) h0
    have h3 (i : Fin 3) : 0 < ![1 - t, t, 2 * t * (1 - t)] i := by
      fin_cases i
      exacts [h0, ht.1, mul_pos (mul_pos two_pos ht.1) h0]
    have h4 (i : Fin 3) : (0 : ℝ) < if i = j then 1 else latitudeScale t := by
      split_ifs
      exacts [one_pos, h2]
    have h5 (i : Fin 3) : (latitudeRate t - dilationRate j √(latitudeScale t)) i =
        Real.log (![1 - t, t, 2 * t * (1 - t)] i) / 2 -
          Real.log (if i = j then 1 else latitudeScale t) / 2 := by
      rw [Pi.sub_apply, dilationRate, Real.log_sqrt h2.le]
      congr 1
      · fin_cases i <;> rfl
      · split_ifs <;> simp
    have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    have h7 (i : Fin 3) := Real.log_le_log (h3 i) (h i).1
    have h8 (i : Fin 3) := Real.log_le_log (h4 i) (h i).2
    simp only [Real.log_mul four_ne_zero (h4 _).ne'] at h7
    simp only [Real.log_mul four_ne_zero (h3 _).ne'] at h8
    exact ⟨fun i => by rw [h5, Pi.neg_apply, Pi.ofNat_apply]; linarith [h8 i],
      fun i => by rw [h5, Pi.ofNat_apply]; linarith [h7 i]⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · filter_upwards [eventually_lt_nhds (show (((0 : Fin 3) : ℕ) : ℝ) < 1 / 2 by norm_num)]
      with t ht' ht
    have h0 := sub_pos.2 ht.2
    exact h1 ht fun i => by
      fin_cases i <;> simp [latitudeScale] <;> constructor <;> nlinarith [ht.1, mul_pos ht.1 h0]
  · filter_upwards [eventually_gt_nhds (show 1 / 2 < (((1 : Fin 3) : ℕ) : ℝ) by norm_num)]
      with t ht' ht
    have h0 := sub_pos.2 ht.2
    exact h1 ht fun i => by
      fin_cases i <;> simp [latitudeScale] <;> constructor <;> nlinarith [ht.1, mul_pos ht.1 h0]

/-- The flat metric. -/
private def constantFrame : MetricFrame (𝓡 4) (EuclideanSpace ℝ (Fin 4)) 4 :=
  .ofFrame (e := fun i _ => EuclideanSpace.basisFun (Fin 4) ℝ i)
    ⟨fun _ => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent,
      fun _ => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq.ge, fun _ =>
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const⟩

private theorem derivMatrix_const_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    constantFrame.derivMatrix constantFrame (c • ·) x = c • 1 := by
  refine constantFrame.eq_of_sum_smul_frame_eq (x := c • x) fun i => ?_
  refine (MetricFrame.mfderiv_frame_eq_sum _ _ _ x i).symm.trans ?_
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => c • x)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x := (hasFDerivAt_id x).const_smul c
  rw [mfderiv_eq_fderiv, h.fderiv]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

namespace IsLatitudeMotion

variable {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane} {R : ℝ} {j : Fin 3}
  (h : IsLatitudeMotion ψ R)
include h

variable {C : Set ProjectivePlane} (hj : j ≠ 2) (hC : IsCompact C) (hCj : ∀ p ∈ C, share j p ≠ 0)
include hj hC hCj

/-- Near a vertex the motion is a dilation after a change which belongs to a smooth family. -/
private theorem exists_family :
    ∃ (Φ : (Fin 3 → ℝ) × ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane) (b : ℝ),
      ContMDiff (𝓘(ℝ, (Fin 3 → ℝ) × ℝ).prod (𝓡 4)) (𝓡 4) ∞
        (fun q : ((Fin 3 → ℝ) × ℝ) × ProjectivePlane => Φ q.1 q.2) ∧
      ∀ᶠ t in 𝓝[Ioo 0 1] ((j : ℕ) : ℝ), ∃ z ∈ Icc (-2 : Fin 3 → ℝ) 2 ×ˢ Icc (0 : ℝ) 1,
        (∀ p, ψ t p = monomial (.refl _) (dilationRate j √(latitudeScale t)) (Φ z p)) ∧
          ∀ p ∈ C, ∃ y, ‖y‖ ≤ b ∧ chartInv j y = Φ z p := by
  obtain ⟨κ, h1, h2, -, r, -, h3⟩ := h.exists_eq_monomial
  let Φ (z : (Fin 3 → ℝ) × ℝ) := (κ z.2).trans (monomialDiffeomorph (.refl _) z.1)
  have h4 : ContMDiff (𝓘(ℝ, (Fin 3 → ℝ) × ℝ).prod (𝓡 4)) (𝓡 4) ∞
      fun q : ((Fin 3 → ℝ) × ℝ) × ProjectivePlane => Φ q.1 q.2 :=
    (contMDiff_monomial (.refl _)).comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      (h2.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  have h5 (z) {p} (hp : p ∈ C) : Φ z p ∈ affine j := mem_affine_of_share_ne_zero (by
    show share j (monomial (.refl _) z.1 (κ z.2 p)) ≠ 0
    rw [h3, ne_eq, share_monomial_eq_zero_iff, share_monomial_eq_zero_iff]
    exact hCj p hp)
  obtain ⟨b, hb⟩ := ((isCompact_Icc.prod isCompact_Icc).prod hC).exists_bound_of_continuousOn
    (f := fun q : ((Fin 3 → ℝ) × ℝ) × ProjectivePlane => chartFun j (Φ q.1 q.2))
    (s := (Icc (-2) 2 ×ˢ Icc 0 1) ×ˢ C) fun q hq =>
      ((contMDiffAt_chartFun (h5 q.1 hq.2)).continuousAt.comp
        (f := fun q : ((Fin 3 → ℝ) × ℝ) × ProjectivePlane => Φ q.1 q.2)
          h4.continuous.continuousAt).continuousWithinAt
  refine ⟨Φ, b, h4, ?_⟩
  filter_upwards [eventually_latitudeRate_sub hj, self_mem_nhdsWithin] with t ht ht'
  refine ⟨(_, t), ⟨ht, Ioo_subset_Icc_self ht'⟩, fun p => ?_, fun p hp =>
    ⟨_, hb (_, p) ⟨⟨ht, Ioo_subset_Icc_self ht'⟩, hp⟩, chartInv_chartFun (h5 _ hp)⟩⟩
  show _ = monomial (.refl _) _ (monomial (.refl _) _ (κ t p))
  rw [h1, monomial_monomial]
  congr 1
  funext i
  exact (add_sub_cancel _ _).symm

/-- **The points off the opposite line move to the vertex.** -/
theorem eventually_image_subset {V : Set ProjectivePlane} (hV : V ∈ 𝓝 (chartInv j 0)) :
    ∀ᶠ t in 𝓝[Ioo 0 1] ((j : ℕ) : ℝ), ψ t '' C ⊆ V := by
  obtain ⟨Φ, b, -, h1⟩ := h.exists_family hj hC hCj
  have h2 : Tendsto (fun t => √(latitudeScale t) * b) (𝓝[Ioo 0 1] ((j : ℕ) : ℝ)) (𝓝 0) := by
    simpa using (((tendsto_latitudeScale hj).mono_left nhdsWithin_le_nhds).sqrt).mul_const b
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1
    ((continuous_chartInv j).continuousAt.preimage_mem_nhds hV)
  filter_upwards [h1, h2.eventually_lt_const hδ, self_mem_nhdsWithin] with t ⟨z, hz, ht, hy⟩ ht' ht0
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨y, hyb, hy⟩ := hy p hp
  have h4 : 0 < √(latitudeScale t) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos four_pos ht0.1) (sub_pos.2 ht0.2))
  rw [ht, ← hy, monomial_dilationRate h4]
  refine h3 (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ ht'))
  rw [norm_smul, Real.norm_of_nonneg h4.le]
  exact mul_le_mul_of_nonneg_left hyb h4.le

/-- **The motion is nearly conformal** off the opposite line. -/
theorem exists_condition_derivMatrix_le (T : MetricFrame (𝓡 4) ProjectivePlane 4) :
    ∃ b, ∀ᶠ t in 𝓝[Ioo 0 1] ((j : ℕ) : ℝ), ∀ p ∈ C,
      condition (T.derivMatrix latitudeFrame (ψ t) p) ≤ b := by
  obtain ⟨Φ, b, h1, h2⟩ := h.exists_family hj hC hCj
  let T₀ := constantFrame
  have hinv (x) : (T₀.derivMatrix latitudeFrame (chartInv j) x).det ≠ 0 :=
    MetricFrame.det_derivMatrix_ne_zero (g := chartFun j)
      ((contMDiff_chartInv j).mdifferentiableAt (by simp))
      ((contMDiffAt_chartFun (chartInv_mem_affine j x)).mdifferentiableAt (by simp))
      (.of_forall (chartFun_chartInv j))
  obtain ⟨b₁, hb₁⟩ := MetricFrame.exists_condition_derivMatrix_le (T' := T) (T := latitudeFrame)
    h1 (fun z p => MetricFrame.det_derivMatrix_ne_zero (g := (Φ z).symm)
      ((Φ z).contMDiff.mdifferentiableAt (by simp))
      ((Φ z).symm.contMDiff.mdifferentiableAt (by simp))
      (.of_forall (Φ z).symm_apply_apply)) ((isCompact_Icc.prod isCompact_Icc).prod hC)
  obtain ⟨b₂, hb₂⟩ := MetricFrame.exists_condition_derivMatrix_le (T' := T₀) (T := latitudeFrame)
    (r := fun _ : ℝ => chartInv j) ((contMDiff_chartInv j).comp contMDiff_snd) (fun _ => hinv)
    ((isCompact_singleton (x := (0 : ℝ))).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) b))
  refine ⟨b₁ * (b₂ * b₂), ?_⟩
  filter_upwards [h2, self_mem_nhdsWithin] with t ⟨z, hz, ht, hy⟩ ht0 p hp
  obtain ⟨y, h9, hy⟩ := hy p hp
  set c := √(latitudeScale t)
  have hc : 0 < c := Real.sqrt_pos.2 (mul_pos (mul_pos four_pos ht0.1) (sub_pos.2 ht0.2))
  let δ := monomialDiffeomorph (.refl _) (dilationRate j c)
  have h7 : T.derivMatrix latitudeFrame (ψ t) p =
      T.derivMatrix latitudeFrame (Φ z) p * latitudeFrame.derivMatrix latitudeFrame δ (Φ z p) := by
    rw [← MetricFrame.derivMatrix_comp (δ.contMDiff.mdifferentiableAt (by simp))
      ((Φ z).contMDiff.mdifferentiableAt (by simp))]
    exact MetricFrame.derivMatrix_congr (.of_forall ht)
  have h8 : T₀.derivMatrix latitudeFrame (chartInv j) y *
      latitudeFrame.derivMatrix latitudeFrame δ (chartInv j y) =
        c • T₀.derivMatrix latitudeFrame (chartInv j) (c • y) := by
    have h9 : δ ∘ chartInv j = chartInv j ∘ (c • ·) := funext (monomial_dilationRate hc)
    rw [← MetricFrame.derivMatrix_comp (δ.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_chartInv j).mdifferentiableAt (by simp)), h9,
      MetricFrame.derivMatrix_comp (T' := T₀) (f := fun x : EuclideanSpace ℝ (Fin 4) => c • x)
        ((contMDiff_chartInv j).mdifferentiableAt (by simp))
        (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.const_smul c)),
      derivMatrix_const_smul, Matrix.smul_mul, one_mul]
  have h10 : c ≤ 1 := Real.sqrt_le_one.2 (by rw [latitudeScale]; nlinarith [sq_nonneg (2 * t - 1)])
  have h11 {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ b) :
      condition (T₀.derivMatrix latitudeFrame (chartInv j) x) ≤ b₂ :=
    hb₂ (0, x) ⟨rfl, mem_closedBall_zero_iff.2 hx⟩
  have h12 : condition (latitudeFrame.derivMatrix latitudeFrame δ (chartInv j y)) ≤ b₂ * b₂ := by
    have h13 := congrArg ((T₀.derivMatrix latitudeFrame (chartInv j) y)⁻¹ * ·) h8
    beta_reduce at h13
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hinv y).isUnit, one_mul] at h13
    rw [h13]
    refine (condition_mul_le _ _).trans ?_
    rw [condition_inv (hinv y), condition_smul hc.ne' (hinv _)]
    refine mul_le_mul (h11 h9) (h11 ?_) (condition_nonneg _) ((condition_nonneg _).trans (h11 h9))
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_of_le_one_left (norm_nonneg y) h10).trans h9
  rw [h7, ← hy]
  exact (condition_mul_le _ _).trans (mul_le_mul (hb₁ (z, p) ⟨hz, hp⟩) h12 (condition_nonneg _)
    ((condition_nonneg _).trans (hb₁ (z, p) ⟨hz, hp⟩)))

end IsLatitudeMotion

end FurtherProofs.InstantonKnot
