/-
The sutures of thin children cross a layer sheet once near each layer suture.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CutCrossings
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerSheet

/-!
# The crossings of a layer sheet with the sutures of thin children

At small width the sutures of the cut along the levels of a function cross a layer sheet
transversally inside the layer, and each of its components as often as it meets the layer sutures.

## Main results

* `FurtherTheorems.ZeroSurgery.IsLayerSheet.eventually_encard_crossings`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- The sine of a small angle has the sign of the angle. -/
private theorem sin_two_pi_mul_nonneg_iff {t : ℝ} (ht : |t| < 1 / 2) :
    0 ≤ Real.sin (2 * π * t) ↔ 0 ≤ t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hπ := Real.pi_pos
  rcases lt_trichotomy t 0 with h | rfl | h
  · refine ⟨fun h0 => absurd h0 (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_).not_ge,
      fun h0 => absurd h0 h.not_ge⟩ <;> nlinarith
  · simp
  · exact ⟨fun _ => h.le, fun _ => (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith)).le⟩

/-- The imaginary part of the level map near a level. -/
private theorem im_levelMap {N : Type} (W : N → ℝ) (x : N) (m : ℤ) :
    (levelMap W x).im = Real.sin (2 * π * (W x - (m + 1 / 2))) := by
  rw [levelMap, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    show 2 * π * (W x - (m + 1 / 2)) = 2 * π * W x - π - m * (2 * π) by ring,
    Real.sin_sub_int_mul_two_pi, Real.sin_sub_pi]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {W : N → ℝ} {i : ℤ} {σ : N → ℂ}

/-- The part of a sheet in a layer. -/
def layerPart (P : Piece N) (W : N → ℝ) (i : ℤ) (σ : N → ℂ) : Set N :=
  {y ∈ layer P W i | σ y = 1}

/-- Near a point of the sheet the map is one where its imaginary part vanishes. -/
private theorem eventually_eq_one_iff (h : IsLayerSheet P W i σ) {p : N} (hp : σ p = 1) :
    ∀ᶠ y in 𝓝 p, 0 ≤ P.height y → (σ y = 1 ↔ (σ y).im = 0) := by
  have hre : ∀ᶠ y in 𝓝 p, 0 < (σ y).re := continuousAt_const.eventually_lt
    (Complex.continuous_re.comp h.contMDiff.continuous).continuousAt (by simp [hp])
  filter_upwards [hre] with y hy hy0
  exact ⟨fun h1 => by simp [h1], eq_one_of_im_eq_zero (h.norm_eq_one y hy0) hy⟩

/-- Near a point of the sheet inside the layer. -/
private theorem eventually_mem_iff (h : IsLayerSheet P W i σ) (hW : Continuous W) {p : N}
    (hp : σ p = 1) (hlt : |W p - i| < 1 / 2) :
    ∀ᶠ y in 𝓝 p, y ∈ layerPart P W i σ ↔ 0 ≤ P.height y ∧ (σ y).im = 0 := by
  have hc : Continuous fun y => |W y - i| := (hW.sub continuous_const).abs
  filter_upwards [eventually_eq_one_iff h hp, hc.continuousAt.eventually_lt continuousAt_const hlt]
    with y hy hyW
  exact ⟨fun hm => ⟨hm.1.1, (hy hm.1.1).1 hm.2⟩, fun hm => ⟨⟨hm.1, hyW.le⟩, (hy hm.1).2 hm.2⟩⟩

/-- Near a point of the sheet on a level next to the layer. -/
private theorem eventually_mem_iff_level (h : IsLayerSheet P W i σ) (hW : Continuous W) {p : N}
    (hp : σ p = 1) (hlev : |W p - i| = 1 / 2) :
    ∀ᶠ y in 𝓝 p, y ∈ layerPart P W i σ ↔
      0 ≤ P.height y ∧ 0 ≤ (i - W p) * (levelMap W y).im ∧ (σ y).im = 0 := by
  have key : ∀ᶠ y in 𝓝 p, |W y - i| ≤ 1 / 2 ↔ 0 ≤ (i - W p) * (levelMap W y).im := by
    have hnear : ∀ᶠ y in 𝓝 p, |W y - W p| < 1 / 2 :=
      ((hW.sub continuous_const).abs.continuousAt (x := p)).eventually_lt continuousAt_const
        (by simp)
    filter_upwards [hnear] with y hy
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hlev with h3 | h3
    · have h4 : W p = i + 1 / 2 := by linarith
      have h5 := sin_two_pi_mul_nonneg_iff (t := -(W y - W p)) (by rwa [abs_neg])
      rw [mul_neg, Real.sin_neg] at h5
      rw [im_levelMap W y i, ← h4, show (i : ℝ) - W p = -(1 / 2) by linarith, abs_le]
      constructor
      · rintro ⟨-, h6⟩
        have := h5.2 (by linarith)
        linarith
      · intro h6
        have := h5.1 (by linarith)
        constructor <;> linarith
    · have h4 : W p = (i - 1 : ℤ) + 1 / 2 := by push_cast; linarith
      have h5 := sin_two_pi_mul_nonneg_iff hy
      rw [im_levelMap W y (i - 1), ← h4, show (i : ℝ) - W p = 1 / 2 by linarith, abs_le]
      constructor
      · rintro ⟨h6, -⟩
        have := h5.2 (by linarith)
        linarith
      · intro h6
        have := h5.1 (by linarith)
        constructor <;> linarith
  filter_upwards [eventually_eq_one_iff h hp, key] with y hy hyW
  exact ⟨fun hm => ⟨hm.1.1, hyW.1 hm.1.2, (hy hm.1.1).1 hm.2⟩,
    fun hm => ⟨⟨hm.1, hyW.2 hm.2.1⟩, (hy hm.1).2 hm.2.2⟩⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- On the levels the imaginary part of the level map moves with the function. -/
theorem mvfderiv_im_levelMap (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W) {x : N} (hx : levelMap W x = 1)
    (X : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (levelMap W y).im) x X = 2 * π * mvfderiv (𝓡 3) W x X :=
  mfderiv_im_apply (contMDiff_levelMap hW) hW hx (.of_forall fun y => by
    rw [norm_levelMap, Complex.ofReal_one, one_mul]) X

/-- On the levels the function may be replaced by the imaginary part of the level map. -/
theorem surjective_mfderiv_im_levelMap (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W) {F : N → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) {x : N} (hx : levelMap W x = 1)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, W y, F y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (levelMap W y).im, F y)) x) := by
  have hd {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have hh := P.isCompactSide.contMDiff
  refine (surjective_mfderiv_triple_iff (hd hh)
    (hd (Complex.imCLM.contDiff.contMDiff.comp (contMDiff_levelMap hW))) (hd hF)).2 fun α β γ => ?_
  obtain ⟨X, h1, h2, h3⟩ := (surjective_mfderiv_triple_iff (hd hh) (hd hW) (hd hF)).1 h α
    (β / (2 * π)) γ
  exact ⟨X, h1, (mvfderiv_im_levelMap hW hx X).trans
    (by rw [h2, mul_div_cancel₀ _ Real.two_pi_pos.ne']), h3⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The level map is one in a layer on the levels next to it. -/
theorem levelMap_eq_one_iff_of_mem_layer {x : N} (hx : |W x - i| ≤ 1 / 2) :
    levelMap W x = 1 ↔ |W x - i| = 1 / 2 := by
  rw [levelMap_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [hm] at hx ⊢
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    have h3 : m = i ∨ m = i - 1 := by
      have h4 : (m : ℝ) < (i + 1 : ℤ) := by push_cast; linarith
      have h5 : ((i - 2 : ℤ) : ℝ) < m := by push_cast; linarith
      have := Int.cast_lt.1 h4
      have := Int.cast_lt.1 h5
      omega
    rcases h3 with rfl | rfl
    · norm_num
    · push_cast
      rw [show (i : ℝ) - 1 + 1 / 2 - i = -(1 / 2) by ring, abs_neg]
      norm_num
  · intro h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h1 | h1
    · exact ⟨i, by linarith⟩
    · exact ⟨i - 1, by push_cast; linarith⟩

omit [IsManifold (𝓡 3) ∞ N] in
theorem isCompact_layerPart (hW : Continuous W) (hσ : Continuous σ) :
    IsCompact (layerPart P W i σ) := by
  have h1 : IsClosed {x | |W x - i| ≤ 1 / 2} :=
    isClosed_le (hW.sub continuous_const).abs continuous_const
  convert P.isCompact_side.inter_right (h1.inter (isClosed_eq hσ continuous_const)) using 1
  exact ext fun x => and_assoc

/-- **The crossings of a layer sheet.** At small width the sutures of the cut along the levels are
transversal to the sheet in the layer, and cross each of its components as often as it meets the
layer sutures. -/
theorem IsLayerSheet.eventually_encard_crossings [T2Space N] (h : IsLayerSheet P W i σ)
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W) (hφ : P.IsSheet (levelMap W))
    (h0 : ∀ x ∈ P.sutures, levelMap W x ≠ 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ y ∈ cutCrossings P (levelMap W) (layerPart P W i σ) δ,
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z =>
          (Piece.cutGauge (levelMap W) z * P.height z, P.cutSign (levelMap W) z, (σ z).im)) y)) ∧
      ∀ x, (connectedComponentIn (layerPart P W i σ) x ∩
          cutCrossings P (levelMap W) (layerPart P W i σ) δ).encard =
        (connectedComponentIn (layerPart P W i σ) x ∩ layerSutures P W i).encard := by
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (σ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp h.contMDiff
  have hcomp (x : N) : connectedComponentIn (layerPart P W i σ) x ∩ layerSutures P W i =
      connectedComponentIn (layerPart P W i σ) x ∩ (layerPart P W i σ ∩ layerSutures P W i) := by
    rw [← inter_assoc, inter_eq_left.2 (connectedComponentIn_subset _ _)]
  simp only [hcomp]
  have hsq {x : N} (hx : |W x - i| = 1 / 2) : (2 * (i - W x)) ^ 2 = 1 := by
    rw [← sq_abs, abs_mul, abs_sub_comm, hx]
    norm_num
  refine eventually_encard_cutCrossings hφ.contMDiff.continuous
    (isCompact_layerPart hW.continuous h.contMDiff.continuous) (fun x hx => hx.1.1)
    inter_subset_left ?_ ?_
  · rintro q ⟨⟨⟨hq0, hqi⟩, hq1⟩, hqe, hqs⟩
    by_cases hs : P.sign q = 0
    · have hne := h0 q ⟨hqe, hs⟩
      exact .of_mem_sutures hφ hF ⟨hqe, hs⟩ hne (by simp [hq1])
        (eventually_mem_iff h hW.continuous hq1 (hqi.lt_of_ne fun h1 =>
          hne ((levelMap_eq_one_iff_of_mem_layer hqi).2 h1)))
        (h.transverse_sutures q ⟨hq0, hqi⟩ hq1 hqe hs)
    · have hlev : |W q - i| = 1 / 2 ∧ 0 < 2 * (i - W q) * P.sign q := by
        rcases hqs with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1 hs
        · rw [h1]
          norm_num [h2]
        · rw [h1]
          norm_num [h2]
      refine .of_mem_rim (hsq hlev.1) hφ hF
        ⟨hqe, (levelMap_eq_one_iff_of_mem_layer hqi).2 hlev.1⟩ hlev.2 (by simp [hq1]) ?_
        (surjective_mfderiv_im_levelMap hW hF ((levelMap_eq_one_iff_of_mem_layer hqi).2 hlev.1)
          (h.transverse_corner q ⟨hq0, hqi⟩ hq1 hlev.1 hqe))
      filter_upwards [eventually_mem_iff_level h hW.continuous hq1 hlev.1] with y hy
      rw [hy, mul_assoc 2, mul_nonneg_iff_of_pos_left (c := (2 : ℝ)) two_pos]
  · rintro x ⟨hx, hxT⟩ hx0
    by_cases hoff : x ∈ P.sutures ∪ P.rim (levelMap W)
    · -- a corner at which the new sutures run on the other side of the level
      have hs : x ∉ P.sutures := fun hs => hxT ⟨hx, hs.1, .inl hs.2⟩
      obtain ⟨hxe, hx1⟩ := hoff.resolve_left hs
      have hlev := (levelMap_eq_one_iff_of_mem_layer hx.1.2).1 hx1
      have hneg : (i - W x) * P.sign x < 0 := by
        have hsx : P.sign x ≠ 0 := fun h1 => hs ⟨hxe, h1⟩
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hlev with h1 | h1
        · have : 0 < P.sign x := (not_lt.1 fun h2 => hxT ⟨hx, hxe, .inr (.inr ⟨by linarith, h2⟩)⟩
            ).lt_of_ne' hsx
          nlinarith
        · have : P.sign x < 0 := (not_lt.1 fun h2 => hxT ⟨hx, hxe, .inr (.inl ⟨by linarith, h2⟩)⟩
            ).lt_of_ne hsx
          nlinarith
      filter_upwards [eventually_mem_iff_level h hW.continuous hx.2 hlev,
        (continuous_const.mul P.continuous_sign).continuousAt.eventually_lt_const hneg]
        with y hy hys hyZ hpos hcut
      obtain ⟨hy0, hyl, -⟩ := hy.1 hyZ
      have h1 : Piece.cutGauge (levelMap W) y * ((i - W x) * P.sign y) =
          P.height y * ((i - W x) * (levelMap W y).im) := by
        rw [Piece.cutSign] at hcut
        linear_combination (i - W x) * hcut
      exact ((mul_nonneg hy0 hyl).trans_eq h1.symm).not_gt
        (mul_neg_of_pos_of_neg (pos_of_mul_pos_left hpos hy0) hys)
    · have := hφ.isSheetFamily.eventually_cutSign_ne_zero (p := (0, x)) hx.1.1 hx0 hoff
      filter_upwards [((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousAt this]
        with y hy _ using hy

end FurtherTheorems.ZeroSurgery

end
