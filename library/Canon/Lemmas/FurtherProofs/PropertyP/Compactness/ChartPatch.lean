/-
Patches of twisted gauges from gauges on balls in adapted charts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Patches
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Tame
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TwistedExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth

/-!
# Patches in adapted charts

Gauges of a family of connections on a ball in a chart adapted to the frame give twisted gauges on
the translates of this ball. Norms of forms on the manifold and in coordinates are comparable.

## Main results

* `FurtherProofs.PropertyP.IsFrameChart.eLpNorm_toForm_le`: norms of forms.
* `FurtherProofs.PropertyP.IsTwist.eLpNorm_iUnion_smul_le`: norms on the translates of a set.
* `FurtherProofs.PropertyP.IsFrameChart.exists_isPatch`: patches.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {p : E₄ → M} {r : M → E₄} {R θ : ℝ}

/-- The size of a form in an adapted chart. -/
theorem IsFrameChart.norm_toForm_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 8) {y : E₄}
    (hy : y ∈ ball 0 R) (B : Fin 4 → M → ℍ[ℝ]) :
    ‖toForm B (p y)‖ ≤ 2 * ‖components (formPullback he p B y)‖ := by
  set b := components (formPullback he p B y)
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (h.abs_sub_le 0 (mem_ball_self h.pos) 0 0)
  set S := ∑ i, ‖B i (p y)‖
  have hS : S ^ 2 ≤ 4 * ‖toForm B (p y)‖ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖B i (p y)‖)
    rw [PiLp.norm_sq_eq_of_L2]
    simpa using h1
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h1 : ‖b - toForm B (p y)‖ ^ 2 ≤ 4 * (θ * S) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (h.norm_formPullback_sub_le hy B i) 2).trans_eq ?_
    simp [S]
  have h2 : ‖b - toForm B (p y)‖ ≤ 1 / 2 * ‖toForm B (p y)‖ := by
    refine abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity) |>.2
    have h3 : θ ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ hθ0 hθ 2
    have h4 : 0 ≤ S ^ 2 := sq_nonneg S
    nlinarith
  have h3 := norm_le_norm_add_norm_sub' (toForm B (p y)) b
  rw [norm_sub_rev] at h3
  linarith

section Volume

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The norms of a form in an adapted chart. -/
theorem IsFrameChart.eLpNorm_toForm_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 8) {s : Set E₄}
    (hs : MeasurableSet s) (hsR : s ⊆ ball 0 R) {B : Fin 4 → M → ℍ[ℝ]} {k : ℝ≥0∞} (hk : 1 ≤ k)
    (hB : AEStronglyMeasurable (toForm B) ((frameVolume e).restrict (p '' s))) :
    eLpNorm (toForm B) k ((frameVolume e).restrict (p '' s)) ≤
      4 * eLpNorm (fun y => components (formPullback he p B y)) k (volume.restrict s) := by
  obtain ⟨h1, h2⟩ := h.restrict_image_le hs hsR
  have hm : AEMeasurable p (volume.restrict s) :=
    (h.contMDiffOn.continuousOn.mono hsR).aemeasurable hs
  have h3 : AEStronglyMeasurable (toForm B) ((volume.restrict s).map p) :=
    (hB.smul_measure 2).mono_measure h2
  have h4 : (2 : ℝ≥0∞) ^ (1 / k).toReal ≤ 2 := by
    have h5 : (1 / k).toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      rw [ENNReal.ofReal_one, one_div]
      exact ENNReal.inv_le_one.2 hk
    refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two h5).trans_eq (ENNReal.rpow_one 2)
  calc eLpNorm (toForm B) k ((frameVolume e).restrict (p '' s))
      ≤ eLpNorm (toForm B) k ((2 : ℝ≥0∞) • (volume.restrict s).map p) := eLpNorm_mono_measure _ h1
    _ ≤ 2 * eLpNorm (toForm B ∘ p) k (volume.restrict s) := by
        rw [← eLpNorm_map_measure h3 hm]
        refine (eLpNorm_smul_measure_le _ _ _ _).trans ?_
        rw [smul_eq_mul]
        gcongr
    _ ≤ 2 * (2 * eLpNorm (fun y => components (formPullback he p B y)) k (volume.restrict s)) := by
        gcongr
        have h5 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2) (p := k) (μ := volume.restrict s)
          (f := toForm B ∘ p) (g := fun y => components (formPullback he p B y)) (by
            filter_upwards [ae_restrict_mem hs] with y hy
            exact h.norm_toForm_le hθ (hsR hy) B)
        simpa using h5
    _ = _ := by rw [← mul_assoc]; norm_num

/-- The norm over the translates of a set. -/
theorem IsTwist.eLpNorm_iUnion_smul_le [BoundarylessManifold I M] [SigmaCompactSpace M]
    {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} (ht : IsTwist e q)
    {V : Set M} (hV : MeasurableSet V) {F : Type*} [NormedAddCommGroup F] {f : M → F}
    (hf : ∀ (g : G), ∀ x ∈ V, ‖f (g • x)‖ = ‖f x‖) {k : ℝ≥0∞} (hk : 1 ≤ k) (hk' : k ≠ ⊤) :
    eLpNorm f k ((frameVolume e).restrict (⋃ g : G, (fun x => g • x) '' V)) ≤
      Fintype.card G * eLpNorm f k ((frameVolume e).restrict V) := by
  have hk0 : k ≠ 0 := (one_pos.trans_le hk).ne'
  have h1 : ∀ g : G, ∫⁻ x in (fun x => g • x) '' V, ‖f x‖ₑ ^ k.toReal ∂frameVolume e =
      ∫⁻ x in V, ‖f x‖ₑ ^ k.toReal ∂frameVolume e := fun g => by
    rw [← (ht.measurePreserving g).setLIntegral_comp_emb (ht.homeomorph g).measurableEmbedding]
    refine setLIntegral_congr_fun hV fun x hx => ?_
    simp only [← ofReal_norm, hf g x hx]
  have hk1 : 0 ≤ 1 / k.toReal := by positivity
  have hk2 : 1 / k.toReal ≤ 1 := by
    have h2 : 1 ≤ k.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hk' hk
    exact div_le_one_of_le₀ h2 (by positivity)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hk0 hk',
    eLpNorm_eq_lintegral_rpow_enorm_toReal hk0 hk']
  calc _ ≤ (Fintype.card G * ∫⁻ x in V, ‖f x‖ₑ ^ k.toReal ∂frameVolume e) ^ (1 / k.toReal) := by
        refine ENNReal.rpow_le_rpow ((lintegral_iUnion_le _ _).trans_eq ?_) hk1
        rw [tsum_fintype, Finset.sum_congr rfl fun g _ => h1 g]
        simp
    _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hk1]
        gcongr
        have h3 : (1 : ℝ≥0∞) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
        exact (ENNReal.rpow_le_rpow_of_exponent_le h3 hk2).trans_eq (ENNReal.rpow_one _)

end Volume

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Conjugation by the quaternion of the neutral element is trivial. -/
theorem IsTwist.conj_one {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G]
    [MulAction G M] {q : G → ℍ[ℝ]} (ht : IsTwist e q) (X : ℍ[ℝ]) : q 1 * X * (q 1)⁻¹ = X := by
  have h0 := ht.ne_zero 1
  rcases ht.mul 1 1 with h1 | h1 <;> rw [mul_one] at h1
  · have h2 : q 1 = 1 := by simpa [h0] using h1
    simp [h2]
  · have h2 : q 1 = -1 := by
      have h3 : q 1 * (-1) = q 1 * q 1 := by rw [mul_neg_one, ← neg_eq_iff_eq_neg.2 h1]
      exact (mul_left_cancel₀ h0 h3).symm
    simp [h2]

/-- The difference of two forms in coordinates. -/
theorem formPullback_sub (A B : Fin 4 → M → ℍ[ℝ]) (y : E₄) :
    formPullback he p (A - B) y = formPullback he p A y - formPullback he p B y := by
  ext1 v
  simp only [sub_apply, formPullback_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]}

omit [T2Space M] in
/-- The norm of a twisted form over the translates of a ball in an adapted chart. -/
theorem IsFrameChart.eLpNorm_iUnion_smul_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 8)
    (ht : IsTwist e q) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {D : Fin 4 → M → ℍ[ℝ]}
    (hDc : ContinuousOn (toForm D) (p '' ball 0 ρ)) (hD : ∀ (g : G), ∀ x ∈ p '' ball 0 ρ, ∀ i,
      D i (g • x) = q g * D i x * (q g)⁻¹) {k : ℝ≥0∞} (hk : k ∈ ({2, 4} : Set ℝ≥0∞)) :
    eLpNorm (toForm D) k
        ((frameVolume e).restrict (⋃ g : G, (fun x => g • x) '' (p '' ball 0 ρ))) ≤
      Fintype.card G * (4 * eLpNorm (fun y => components (formPullback he p D y)) k
        (volume.restrict (ball 0 ρ))) := by
  have hk1 : 1 ≤ k ∧ k ≠ ⊤ := by
    rcases hk with rfl | rfl <;> norm_num
  have hVm := (h.mono hρ hρR).isOpen_image.measurableSet
  refine (ht.eLpNorm_iUnion_smul_le hVm (fun g x hx => ?_) hk1.1 hk1.2).trans ?_
  · rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [toForm_apply, toForm_apply, hD g x hx i]
    simp [ht.norm_eq_one g]
  · gcongr
    exact h.eLpNorm_toForm_le hθ measurableSet_ball (ball_subset_ball hρR) hk1.1
      (hDc.aestronglyMeasurable hVm)

/-- **Patches in adapted charts.**  Gauges on a ball in a chart give twisted gauges on its
translates, in which the forms have comparable norms. -/
theorem IsFrameChart.exists_isPatch (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 8)
    (ht : IsTwist e q) (hA : ∀ n, IsConnection I q (A n)) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hV : ∀ g : G, ∀ y ∈ p '' ball 0 ρ, g • y ∈ p '' ball 0 ρ → g = 1) {u : κ → E₄ → ℍ[ℝ]}
    (hu : ∀ᶠ n in l, ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) {Z₀ : Set E₄}
    (hZ : ∀ y ∈ ball 0 ρ \ Z₀, ∃ s K, 0 < s ∧ 0 ≤ K ∧ ∀ᶠ n in l,
      IsMorreyGauge (formPullback he p (A n)) (ball y s) K (u n)) :
    ∃ F : κ → M → ℍ[ℝ], (∀ᶠ n in l, ∀ k ∈ ({2, 4} : Set ℝ≥0∞),
      eLpNorm (toForm (gaugeTransform e (F n) (A n))) k
          ((frameVolume e).restrict (⋃ g : G, (fun x => g • x) '' (p '' ball 0 ρ))) ≤
        Fintype.card G * (4 * eLpNorm
          (fun y => components (gaugeForm (u n) (formPullback he p (A n)) y)) k
            (volume.restrict (ball 0 ρ)))) ∧
      ∀ ε : ℝ≥0∞, (∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ k ∈ ({2, 4} : Set ℝ≥0∞),
      eLpNorm (fun y => components (gaugeForm (u m) (formPullback he p (A m)) y) -
        components (gaugeForm (u n) (formPullback he p (A n)) y)) k
          (volume.restrict (ball 0 ρ)) ≤ ε) →
      IsPatch he q l A F (⋃ g : G, (fun x => g • x) '' (p '' ball 0 ρ))
        (⋃ g : G, (fun x => g • x) '' (p '' Z₀)) (Fintype.card G * (4 * ε)) := by
  have hb := ball_subset_ball (x := (0 : E₄)) hρR.le
  set V := p '' ball 0 ρ with hVdef
  have hVo : IsOpen V := (h.mono hρ hρR.le).isOpen_image
  choose F hF hF1 hFl using fun n => ht.exists_isTwisted_extension hVo hV (u n ∘ r)
  have hrd : ∀ y ∈ ball (0 : E₄) ρ, ContMDiffAt I 𝓘(ℝ, E₄) ∞ r (p y) := fun y hy =>
    h.contMDiffOn_inv.contMDiffAt (h.isOpen_image.mem_nhds (mem_image_of_mem p (hb hy)))
  have hpd : ∀ y ∈ ball (0 : E₄) ρ, ContMDiffAt 𝓘(ℝ, E₄) I ∞ p y := fun y hy =>
    h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hb hy))
  -- on the ball the twisted functions are the given ones
  have hloc : ∀ n, ∀ y ∈ ball (0 : E₄) ρ, F n ∘ p =ᶠ[𝓝 y] u n := fun n y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    have h1 := (hFl n 1 (p z) (mem_image_of_mem p hz)).self_of_nhds
    simp only [one_smul, inv_one, ht.conj_one, Function.comp_apply, h.left_inv z (hb hz)] at h1
    exact h1
  have hFd : ∀ n, ContDiff ℝ ∞ (u n) → ∀ x ∈ V, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F n) x := by
    rintro n hn _ ⟨y, hy, rfl⟩
    have h1 := hFl n 1 (p y) (mem_image_of_mem p hy)
    simp only [one_smul, inv_one, ht.conj_one] at h1
    exact (hn.contMDiff.contMDiffAt.comp (p y) (hrd y hy)).congr_of_eventuallyEq h1
  have hconj : ∀ n (g : G), F n = fun y => q g * F n (g⁻¹ • y) * (q g)⁻¹ := fun n g =>
    funext fun y => by rw [← hF n g, smul_inv_smul]
  have hUo : IsOpen (⋃ g : G, (fun x => g • x) '' V) :=
    isOpen_iUnion fun g => (ht.homeomorph g).isOpenMap _ hVo
  have hFU : ∀ n, (ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) → ∀ x ∈ ⋃ g : G, (fun x => g • x) '' V,
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F n) x ∧ ‖F n x‖ = 1 := fun n hn x hx => by
    obtain ⟨g, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨?_, ?_⟩
    · have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F n) (g⁻¹ • g • p y) := by
        rw [inv_smul_smul]
        exact hFd n hn.1 _ (mem_image_of_mem p hy)
      have h2 := (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g) (q g)⁻¹).contDiff.contMDiff
        |>.contMDiffAt.comp (g • p y) (h1.comp (g • p y) (ht.contMDiff_smul g⁻¹ _))
      rw [hconj n g]
      exact h2
    · simp only [hF n g (p y), norm_mul, norm_inv, ht.norm_eq_one g, inv_one, one_mul, mul_one]
      rw [show F n (p y) = u n y from (hloc n y hy).self_of_nhds]
      exact hn.2 y
  have hF1 : ∀ j, (ContDiff ℝ ∞ (u j) ∧ ∀ x, ‖u j x‖ = 1) → ∀ x ∈ V,
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F j) x ∧ ‖F j x‖ = 1 := fun j hj x hx =>
    hFU j hj x (mem_iUnion.2 ⟨1, x, hx, one_smul G x⟩)
  -- the transforms are twisted, and in coordinates they are the given ones
  have htw : ∀ j, (ContDiff ℝ ∞ (u j) ∧ ∀ x, ‖u j x‖ = 1) → ∀ (g : G), ∀ x ∈ V, ∀ i,
      gaugeTransform e (F j) (A j) i (g • x) =
        q g * gaugeTransform e (F j) (A j) i x * (q g)⁻¹ := fun j hj g x hx i => by
    conv_lhs => rw [hconj j g]
    exact ht.gaugeTransform_conj ((hF1 j hj x hx).1.mdifferentiableAt (by simp)) (hA j i).2.2 g
  have hpb : ∀ j, (ContDiff ℝ ∞ (u j) ∧ ∀ x, ‖u j x‖ = 1) → ∀ y ∈ ball (0 : E₄) ρ,
      formPullback he p (gaugeTransform e (F j) (A j)) y =
        gaugeForm (u j) (formPullback he p (A j)) y := fun j hj y hy => by
    rw [formPullback_gaugeTransform ((hpd y hy).mdifferentiableAt (by simp))
      ((hF1 j hj _ (mem_image_of_mem p hy)).1.mdifferentiableAt (by simp)), gaugeForm,
      gaugeForm, (hloc j y hy).fderiv_eq, (hloc j y hy).eq_of_nhds]
  have hUc : IsCompact (⋃ g : G, (fun x => g • x) '' (p '' closedBall 0 ρ)) :=
    isCompact_iUnion fun g => ((isCompact_closedBall _ _).image_of_continuousOn
      (h.contMDiffOn.continuousOn.mono (closedBall_subset_ball hρR))).image
        (ht.contMDiff_smul g).continuous
  have hUc' : ⋃ g : G, (fun x => g • x) '' V ⊆ ⋃ g : G, (fun x => g • x) '' (p '' closedBall 0 ρ) :=
    iUnion_mono fun g => image_mono (image_mono ball_subset_closedBall)
  refine ⟨F, hu.mono fun n hn k hk => ?_, fun ε hε => ⟨hUo, ?_, hF, hu.mono hFU, ?_, ?_,
    ⟨_, hu, fun m hm n hn D hD hDU => ?_⟩, _, hUc, _, hu,
      fun m _ n _ x hx => absurd (hUc' hx.1) hx.2⟩⟩
  · refine (h.eLpNorm_iUnion_smul_le hθ ht hρ hρR.le (continuousOn_toForm_gaugeTransform he hVo
      (hF1 n hn) (hA n)) (htw n hn) hk).trans_eq ?_
    congr 2
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [hpb n hn y hy]
  · intro g x hx
    obtain ⟨g', y, hy, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨g * g', y, hy, mul_smul g g' y⟩
  · rintro x ⟨hx, hxZ⟩
    obtain ⟨g, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    refine IsTame.smul ?_ ht hA hF g
    obtain ⟨s, K, hs, hK, hun⟩ := hZ y ⟨hy, fun hyZ => hxZ (mem_iUnion.2 ⟨g, _,
      mem_image_of_mem p hyZ, rfl⟩)⟩
    have hs' : 0 < min s (ρ - ‖y‖) := lt_min hs (by simpa using hy)
    have hsub : ball y (min s (ρ - ‖y‖)) ⊆ ball 0 ρ := ball_subset_ball' (by
      rw [dist_zero_right]
      linarith [min_le_right s (ρ - ‖y‖)])
    refine h.isTame hs' hK (hsub.trans hb) (hun.mono fun n hn => ?_)
    exact (hn.mono (ball_subset_ball (min_le_left _ _))).congr isOpen_ball (fun _ _ => rfl)
      fun z hz => (hloc n z (hsub hz)).self_of_nhds.symm
  · obtain ⟨s, hs, hsε⟩ := hε
    refine ⟨_, inter_mem hs hu, fun m hm n hn k hk => ?_⟩
    refine (h.eLpNorm_iUnion_smul_le hθ ht hρ hρR.le
      (D := gaugeTransform e (F m) (A m) - gaugeTransform e (F n) (A n))
      ((continuousOn_toForm_gaugeTransform he hVo (hF1 m hm.2) (hA m)).sub
        (continuousOn_toForm_gaugeTransform he hVo (hF1 n hn.2) (hA n))) (fun g x hx i => ?_)
          hk).trans ?_
    · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, htw m hm.2 g x hx, htw n hn.2 g x hx, ← sub_mul,
        ← mul_sub]
    · gcongr
      refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (hsε m hm.1 n hn.1 k hk)
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [formPullback_sub, map_sub, hpb m hm.2 y hy, hpb n hn.2 y hy]
  · refine (hUc.of_isClosed_subset hD (hDU.trans hUc')).exists_bound_of_continuousOn
      (ContinuousOn.mono ?_ hDU)
    exact (continuousOn_toForm_gaugeTransform he hUo (hFU m hm) (hA m)).sub
      (continuousOn_toForm_gaugeTransform he hUo (hFU n hn) (hA n))

end FurtherProofs.PropertyP
