/-
Functions which are zero near a point, one outside a small set, and whose derivatives are small in
all Lebesgue spaces with exponents at most `5 / 2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FillPerturbation

/-!
# Cut-offs with small derivatives

On a four-manifold there are functions which are zero near a given point, one outside a small set,
and whose derivative is small in the mean: points have capacity zero.  This holds in the Lebesgue
spaces with exponents less than four.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_cutoff_eLpNorm_le`
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold Metric MeasureTheory Filter Topology
open FurtherProofs.PropertyP (IsFrameChart)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (T : MetricFrame I M 4)

/-- **Cut-offs with bounded derivatives** about the centre of an adapted chart. -/
theorem exists_cutoff_ball {k : T.Index} {p : EuclideanSpace ℝ (Fin 4) → T.piece k}
    {r : T.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ}
    (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ) (hθ : θ ≤ 1 / 8) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, 0 < ρ → b * ρ < R → ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧ (∀ y, ‖y‖ ≤ a * ρ → ψ (p y) = 1) ∧
      tsupport ψ ⊆ (fun y => (p y : M)) '' closedBall 0 (b * ρ) ∧
      ∀ x i, |frameDeriv T.frame i ψ x| ≤ C / ρ := by
  have := T.sigmaCompactSpace_piece k
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨a, b, ha, hab⟩
  obtain ⟨K, hK⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (f.contDiff.continuous_fderiv one_ne_zero)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨8 * (K + 1), by positivity, fun ρ hρ hρR => ?_⟩
  have hn (y : EuclideanSpace ℝ (Fin 4)) : ‖ρ⁻¹ • y‖ = ‖y‖ / ρ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div]
  obtain ⟨Y, hY, -, hYp, hY1⟩ := hp.exists_invariant_extension
    (isTwist_trivialGroup (T.gaugeFrame k)) (fun g y _ _ => Subsingleton.elim _ _) hρR
    (contDiff_const.sub (f.contDiff.comp (contDiff_const_smul ρ⁻¹)) :
      ContDiff ℝ ∞ fun y => 1 - f (ρ⁻¹ • y)) fun y hy => by
        rw [f.zero_of_le_dist (by rwa [dist_zero_right, hn, le_div_iff₀ hρ]), sub_zero]
  set ψ : M → ℝ := Function.extend Subtype.val (fun z => 1 - Y z) 0
  have hψk (z : T.piece k) : ψ z = 1 - Y z := Subtype.val_injective.extend_apply _ _ z
  have hψp {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) : ψ (p y) = f (ρ⁻¹ • y) := by
    rw [hψk, hYp y hy, sub_sub_cancel]
  have hcb : closedBall (0 : EuclideanSpace ℝ (Fin 4)) (b * ρ) ⊆ ball 0 R :=
    closedBall_subset_ball hρR
  have hsupp : tsupport ψ ⊆ (fun y => (p y : M)) '' closedBall 0 (b * ρ) := by
    refine closure_minimal (fun x hx => ?_) (((isCompact_closedBall _ _).image_of_continuousOn
      (continuous_subtype_val.comp_continuousOn (hp.contMDiffOn.continuousOn.mono hcb))).isClosed)
    by_contra h
    refine hx ?_
    by_cases hk : x ∈ T.source k
    · rw [hψk ⟨x, hk⟩, hY1 _ fun g => ?_, sub_self]
      rw [smul_trivialGroup]
      rintro ⟨y, hy, hyx⟩
      exact h ⟨y, ball_subset_closedBall hy, congrArg Subtype.val hyx⟩
    · exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hk (hz ▸ z.2)
  have hs : ContMDiff I 𝓘(ℝ) ∞ ψ := fun x => by
    by_cases hk : x ∈ T.source k
    · have h1 : (fun z : T.piece k => ψ z) = fun z => 1 - Y z := funext hψk
      exact (contMDiffAt_subtype_iff (x := (⟨x, hk⟩ : T.piece k))).1
        (h1 ▸ (contMDiff_const.sub hY) _)
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hk ?_)
      obtain ⟨y, -, rfl⟩ := hsupp h
      exact (p y).2
  refine ⟨ψ, hs, fun x => ?_, fun y hy => ?_, hsupp, fun x i => ?_⟩
  · by_cases hx : x ∈ tsupport ψ
    · obtain ⟨y, hy, rfl⟩ := hsupp hx
      rw [hψp (hcb hy)]
      exact ⟨f.nonneg, f.le_one⟩
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [hψp (hcb (mem_closedBall_zero_iff.2 (by nlinarith)))]
    exact f.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, hn, div_le_iff₀ hρ])
  · by_cases hx : x ∈ tsupport ψ
    · obtain ⟨y, hy, rfl⟩ := hsupp hx
      have h1 : MDifferentiableAt I 𝓘(ℝ) (fun z : T.piece k => ψ z) (p y) :=
        ((hs _).comp (p y) (contMDiff_subtype_val _)).mdifferentiableAt (by simp)
      refine (T.norm_frameDeriv_le (hs.mdifferentiable (by simp) _) i).trans
        ((hp.sum_abs_frameDeriv_le hθ (hcb hy) h1).trans ?_)
      have h2 : (fun z : T.piece k => ψ z) ∘ p =ᶠ[𝓝 y] fun y => f (ρ⁻¹ • y) := by
        filter_upwards [isOpen_ball.mem_nhds (hcb hy)] with z hz using hψp hz
      have h3 : ‖fderiv ℝ (fun y => f (ρ⁻¹ • y)) y‖ ≤ K / ρ := by
        rw [fderiv_comp_smul, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hK _) (by positivity)
      rw [h2.fderiv_eq, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by norm_num)
      gcongr
      linarith
    · rw [frameDeriv_eq_zero_of_notMem_tsupport _ _ hx, abs_zero]
      positivity

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

/-- **Cut-offs with small derivatives** near a point. -/
theorem exists_cutoff_eLpNorm_le {x : M} {N : Set M} (hN : N ∈ 𝓝 x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : M → ℝ) (S : Set M) (c : ℝ), ContMDiff I 𝓘(ℝ) ∞ Y ∧ Y =ᶠ[𝓝 x] 0 ∧ IsOpen S ∧
      S ⊆ N ∧ (∀ y ∉ S, Y y = 1) ∧ 1 ≤ c ∧
      (∀ y i, |frameDeriv T.frame i Y y| ≤ S.indicator (fun _ => c) y) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≤ 5 / 2 → eLpNorm (S.indicator fun _ => c) p T.volume ≤ ε := by
  set k := T.index x
  have ho : IsOpenEmbedding (Subtype.val : T.piece k → M) := (T.piece k).isOpenEmbedding'
  have := T.sigmaCompactSpace_piece k
  have he := T.isLocalFrameOn_gaugeFrame k
  have ht := isTwist_trivialGroup (T.gaugeFrame k)
  obtain ⟨C', hC', hconst⟩ := PropertyP.exists_eLpNorm_const_translates_le (I := I)
    (M := T.piece k) (G := TrivialGroup (T.piece k))
  obtain ⟨p, r, R, hp, hp0, hpN⟩ := PropertyP.exists_isFrameChart he ⟨x, T.mem_source_index x⟩
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hN) (θ := 1 / 8) (by norm_num)
  obtain ⟨C, hC, hcut⟩ := T.exists_cutoff_ball hp le_rfl one_pos (by norm_num : (1 : ℝ) < 3 / 2)
  -- the radius
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hρR, hρε⟩ : ∃ ρ : ℝ, ρ ∈ Ioo 0 1 ∧ 2 * ρ < R ∧
      ENNReal.ofReal (C' * (C + 1) * ρ ^ (3 / 5 : ℝ)) ≤ ε := by
    have h1 : Tendsto (fun ρ : ℝ => ENNReal.ofReal (C' * (C + 1) * ρ ^ (3 / 5 : ℝ))) (𝓝[>] 0)
        (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 (3 / 5) (.inr (by norm_num))).tendsto.const_mul
        (C' * (C + 1))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [Real.zero_rpow (by norm_num), mul_zero] at h
      simpa using ENNReal.tendsto_ofReal h
    have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Ioo 0 (R / 2) := Ioo_mem_nhdsGT (half_pos hp.pos)
    obtain ⟨ρ, h3, h4, h5⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
      (h2.and (h1.eventually (ge_mem_nhds hε)))).exists
    exact ⟨ρ, h3, by linarith [h4.2], h5⟩
  obtain ⟨ψ, hψ, -, hψ1, hψs, hψd⟩ := hcut ρ hρ (by linarith)
  set B := p '' ball 0 (2 * ρ) with hB
  have hBo : IsOpen B := (hp.mono (by positivity) hρR.le).isOpen_image
  have hψB : tsupport ψ ⊆ Subtype.val '' B := by
    rw [hB, image_image]
    exact hψs.trans (image_mono (closedBall_subset_ball (by linarith)))
  refine ⟨fun y => 1 - ψ y, Subtype.val '' B, (C + 1) / ρ, contMDiff_const.sub hψ, ?_,
    ho.isOpenMap _ hBo, ?_, fun y hy => ?_, (one_le_div hρ).2 (by linarith), fun y i => ?_,
    fun q hq hq2 => ?_⟩
  · have h1 : p '' ball 0 ρ ∈ 𝓝 (p 0) :=
      (hp.mono hρ (by linarith)).isOpen_image.mem_nhds (mem_image_of_mem p (mem_ball_self hρ))
    rw [hp0] at h1
    filter_upwards [ho.image_mem_nhds.2 h1]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hψ1 z (by rw [one_mul]; exact (mem_ball_zero_iff.1 hz).le), sub_self, Pi.zero_apply]
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hpN ⟨z, ball_subset_ball hρR.le hz, rfl⟩
  · exact sub_eq_self.2 (image_eq_zero_of_notMem_tsupport fun h => hy (hψB h))
  · have h1 := frameDeriv_fun_add T.frame i (f := fun y => 1 - ψ y) (g := ψ) (x := y)
      ((contMDiff_const.sub hψ).mdifferentiable (by simp) _) (hψ.mdifferentiable (by simp) _)
    simp only [sub_add_cancel, frameDeriv_fun_const] at h1
    rw [eq_neg_of_add_eq_zero_left h1.symm, abs_neg]
    by_cases hy : y ∈ Subtype.val '' B
    · rw [indicator_of_mem hy]
      exact (hψd y i).trans (by gcongr; linarith)
    · rw [indicator_of_notMem hy,
        frameDeriv_eq_zero_of_notMem_tsupport _ _ fun h => hy (hψB h), abs_zero]
  · have hqt : q ≠ ⊤ := (hq2.trans_lt (ENNReal.div_lt_top (by simp) (by simp))).ne
    have hq' : 3 / 5 ≤ 4 / q.toReal - 1 := by
      have h1 := ENNReal.toReal_mono (ENNReal.div_lt_top (by simp) (by simp)).ne hq2
      have h2 : 1 ≤ q.toReal := (ENNReal.toReal_mono hqt hq).trans_eq' ENNReal.toReal_one.symm
      rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at h1
      rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
      linarith
    rw [← T.eLpNorm_comp_val (k := k) fun y hy => ?_]
    · have h1 := hconst hp ht hρ hρR hq hqt measurableSet_ball subset_rfl hBo.measurableSet
        ((C + 1) / ρ)
      have h2 : ⋃ g : TrivialGroup (T.piece k), (fun x => g • x) '' (p '' ball 0 (2 * ρ)) = B := by
        simp only [smul_trivialGroup, image_id', iUnion_const, hB]
      have h3 : (fun y : T.piece k => (Subtype.val '' B).indicator (fun _ => (C + 1) / ρ) (y : M)) =
          B.indicator fun _ => (C + 1) / ρ := funext fun y => by
        by_cases hy : y ∈ B <;> simp [hy, Subtype.val_injective.mem_set_image]
      rw [h3, ← h2]
      refine h1.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) hρε)
      rw [abs_of_nonneg (by positivity), mul_assoc, mul_assoc, div_mul_eq_mul_div, mul_div_assoc,
        ← Real.rpow_sub_one hρ.ne']
      gcongr _ * (_ * ?_)
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hq'
    · obtain ⟨z, _, rfl⟩ := mem_of_indicator_ne_zero hy
      exact z.2

end FurtherProofs.InstantonKnot.MetricFrame
