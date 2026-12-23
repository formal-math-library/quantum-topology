/-
Sheets of necks in the inner layers of a tight pair.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CrossStrip
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerCriterion
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.RiseWindow

/-!
# Necks in the inner layers

In the layer of a tight pair about a level `i` with `0 < i < k + l` the sheet at which the rises of
the two turns add up to one is the strip across the crossings over `i`.  It is a sheet of necks: at
an end of a crossing arc the suture function has one sign, so one of the two corners of the strip
there is a suture of the layer.

## Main results

* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_isLayerSheet_inner`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- The points of the plane at which the level is in the layer and the first rise is the given
function of it. -/
theorem riseWindow_eq_iff {w c : ℝ} (hw : 0 < w) (hc : riseWindow w c = 3 / 4) {a b : ℝ} (m : ℤ) :
    |m + (riseWindow w a - riseWindow w b)| ≤ 1 / 2 ∧
      riseWindow w a = 1 / 2 + (m + (riseWindow w a - riseWindow w b)) / 2 ↔
        m = 0 ∧ b = -a ∧ |a| ≤ c := by
  have hc' : riseWindow w (-c) = 1 / 4 := by rw [riseWindow_neg, hc]; norm_num
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨ha0, ha1⟩ := riseWindow_mem_Icc (w := w) a
    obtain ⟨hb0, hb1⟩ := riseWindow_mem_Icc (w := w) b
    obtain ⟨h1, h1'⟩ := abs_le.1 h1
    obtain rfl : m = 0 := by
      have h3 : (-1 : ℝ) < m := by linarith
      have h4 : (m : ℝ) < 1 := by linarith
      norm_cast at h3 h4
      lia
    rw [Int.cast_zero] at h1 h1' h2
    have h3 : riseWindow w b = riseWindow w (-a) := by
      rw [riseWindow_neg]
      linarith
    exact ⟨rfl, eq_of_riseWindow_eq hw h3 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨le_of_riseWindow_le hw (by linarith) (by rw [hc']; constructor <;> norm_num),
        le_of_riseWindow_le hw (by linarith) ⟨by linarith, by linarith⟩⟩⟩
  · rintro ⟨rfl, rfl, h⟩
    have h1 := monotone_riseWindow hw (abs_le.1 h).1
    have h2 := monotone_riseWindow hw (abs_le.1 h).2
    rw [riseWindow_neg, Int.cast_zero]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by ring⟩

section

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {w : ℝ}

/-- The clip keeps the numbers in the inner layers. -/
theorem levelClip_inner {n : ℕ} {i : ℤ} (hi : i ∈ Ioo (0 : ℤ) n) {t : ℝ} (ht : |t - i| ≤ 1 / 2) :
    levelClip n t = t := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi.2
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  exact levelClip_of_mem ⟨by linarith, by linarith⟩

/-- The clip brings no number to an inner layer. -/
theorem levelClip_inner_iff {n : ℕ} {i : ℤ} (hi : i ∈ Ioo (0 : ℤ) n) {t : ℝ} :
    |levelClip n t - i| ≤ 1 / 2 ↔ |t - i| ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi.2
  rw [abs_sub_le_iff, abs_sub_le_iff, sub_le_comm (b := levelClip n t), sub_le_comm (b := t),
    le_levelClip_iff ⟨by linarith, by linarith⟩, sub_le_iff_le_add, sub_le_iff_le_add (a := t),
    levelClip_le_iff ⟨by linarith, by linarith⟩]

/-- In a component of the strip across the crossings the lift exceeds twice the turn by the same
whole number. -/
theorem connectedComponentIn_crossStrip (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    {c : ℝ} (hc : c < 1 / 2) (i : ℤ) {x : N} (hx : x ∈ crossStrip P φ ψ c)
    (hxi : v x = i + 2 * turn (φ x)) :
    connectedComponentIn {y ∈ crossStrip P φ ψ c | v y = i + 2 * turn (φ y)} x =
      connectedComponentIn (crossStrip P φ ψ c) x := by
  refine (connectedComponentIn_mono x fun y hy => hy.1).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩)
  have hcont : ContinuousOn (fun y => v y - 2 * turn (φ y)) (crossStrip P φ ψ c) := fun y hy =>
    have hy1 := hd.isSheet_left.norm_eq_one y hy.1
    (hd.contMDiff.continuous.continuousAt.sub (continuousAt_const.mul
      ((contDiffAt_turn (mem_slitPlane_of_abs_turn_lt (fun h0 => by simp [h0] at hy1)
        (hy.2.2.trans_lt hc))).continuousAt.comp
          hd.isSheet_left.contMDiff.continuous.continuousAt))).continuousWithinAt
  have := eq_of_isPreconnected_of_int isPreconnected_connectedComponentIn
    (hcont.mono (connectedComponentIn_subset _ x)) (fun z hz => ?_) hy (mem_connectedComponentIn hx)
  · simp only [hxi] at this
    linarith
  · have hz := connectedComponentIn_subset _ _ hz
    obtain ⟨m, hm, -⟩ := exists_lift_eq hd hw hw4 hz.1
    exact ⟨m, by rw [hm, hz.2.1]; ring⟩

/-- The sheet of an inner layer is a part of the strip across the crossings. -/
theorem layer_inner_eq (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4) {c : ℝ}
    (hc : riseWindow w c = 3 / 4) {n : ℕ} {i : ℤ} (hi : i ∈ Ioo (0 : ℤ) n) :
    {y ∈ layer P (fun x => levelClip n (levelFun w v φ ψ x)) i |
      layerMap w (fun t => 1 / 2 + (t - i) / 2) φ (levelFun w v φ ψ) y = 1} =
        {y ∈ crossStrip P φ ψ c | v y = i + 2 * turn (φ y)} := by
  ext y
  by_cases hy : 0 ≤ P.height y
  swap
  · exact iff_of_false (fun h => hy h.1.1) fun h => hy h.1.1
  obtain ⟨m, hm, hU⟩ := exists_lift_eq hd hw hw4 hy
  have hφ := hd.isSheet_left.norm_eq_one y hy
  have key := riseWindow_eq_iff hw hc (a := turn (φ y)) (b := turn (ψ y)) (m - i)
  have hUi : levelFun w v φ ψ y - i = (m - i : ℤ) +
      (riseWindow w (turn (φ y)) - riseWindow w (turn (ψ y))) := by
    rw [hU]
    push_cast
    ring
  rw [← hUi] at key
  have hone (h : |levelFun w v φ ψ y - i| ≤ 1 / 2) :=
    layerMap_eq_one_iff (c := fun t => 1 / 2 + (t - i) / 2) (U := levelFun w v φ ψ) hw hw4 hφ
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [levelClip_inner_iff hi] at h1
    obtain ⟨h3, h4, h5⟩ := key.1 ⟨h1, (hone h1).1 h2⟩
    refine ⟨⟨hy, h4, h5⟩, ?_⟩
    rw [hm, h4, sub_eq_zero.1 h3]
    ring
  · rintro ⟨⟨-, h1, h2⟩, h3⟩
    have h4 : (m : ℝ) = i := by
      rw [hm, h1] at h3
      linarith
    obtain ⟨h5, h6⟩ := key.2 ⟨sub_eq_zero.2 (Int.cast_injective h4), h1, h2⟩
    exact ⟨⟨hy, (levelClip_inner_iff hi).2 h5⟩, (hone h5).2 h6⟩

end

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {δ : ℝ} {o : N → ℝ}
  {e : N × ℝ → N} {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ φ ψ : N → ℂ} {v : N → ℝ} {V : Set N}

/-- **Necks.**  In an inner layer the strip across the crossings consists of annuli off the sutures
of the layer and discs that cross them twice. -/
theorem IsTightPair.exists_isNeck_inner (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ c ∈ Ioo 0 w, riseWindow w c = 3 / 4 →
      ∀ i ∈ Ioo (0 : ℤ) (k + l), ∀ W : N → ℝ,
      (∀ x ∈ crossStrip P φ ψ c, v x = i + 2 * turn (φ x) →
        W x = i + (2 * riseWindow w (turn (φ x)) - 1)) →
      ∀ x ∈ crossStrip P φ ψ c, v x = i + 2 * turn (φ x) →
        let C := connectedComponentIn {y ∈ crossStrip P φ ψ c | v y = i + 2 * turn (φ y)} x
        (∃ y ∈ C, P.height y = 0 ∨ |W y - i| = 1 / 2) ∧
          (HasEulerChar C 0 ∧ Disjoint C (layerSutures P W i) ∨
            HasEulerChar C 1 ∧ (C ∩ layerSutures P W i).ncard = 2) := by
  obtain ⟨r₀, hr₀, hstrip⟩ := exists_crossStrip h.isTransversePair
  refine ⟨min r₀ (1 / 4), by positivity, fun w hw c hc hwc i hi W hW x hx hxi => ?_⟩
  obtain ⟨hwr, hw4⟩ := lt_min_iff.1 hw.2
  have heq := connectedComponentIn_crossStrip h.isLiftedPair hw.1 hw4.le (by linarith [hc.2]) i hx
    hxi
  have hC : connectedComponentIn (crossStrip P φ ψ c) x ⊆
      {y ∈ crossStrip P φ ψ c | v y = i + 2 * turn (φ y)} := heq ▸ connectedComponentIn_subset _ _
  rw [heq]
  intro C
  obtain ⟨⟨y, hy, hyc⟩, h1⟩ := hstrip c ⟨hc.1, hc.2.trans hwr⟩ x hx
  refine ⟨⟨y, hy, .inr ?_⟩, h1.imp (fun h1 => ⟨h1.1, ?_⟩) ?_⟩
  · rw [hW y (hC hy).1 (hC hy).2, hyc, hwc]
    norm_num
  · exact disjoint_left.2 fun y hy hys => h1.2 y hy hys.1
  rintro ⟨hχ, g, hg, hgC, hgu⟩
  refine ⟨hχ, ?_⟩
  have hwc' : riseWindow w (-c) = 1 / 4 := by rw [riseWindow_neg, hwc]; norm_num
  have hsut {y : N} (hy : y ∈ C) (hy0 : P.height y = 0) : P.sign y ≠ 0 := fun hs => by
    obtain ⟨h2, h3⟩ := hC hy
    have h4 := abs_le.1 h2.2.2
    have h5 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have h6 : (i : ℝ) + 1 ≤ k + l := by exact_mod_cast hi.2
    exact h.notMem_Ioo_of_suture ⟨hy0, hs⟩ ⟨by linarith [hc.2], by linarith [hc.2]⟩
  have hsign (b : Bool) {t t' : ℝ} (ht : t ∈ Icc (-c) c) (ht' : t' ∈ Icc (-c) c)
      (h0 : 0 < P.sign (g b t)) : 0 < P.sign (g b t') := by
    by_contra! h1
    obtain ⟨s, hs, hs0⟩ := isPreconnected_Icc.intermediate_value ht' ht
      (P.contMDiff_sign.continuous.comp (hg b)).continuousOn ⟨h1, h0.le⟩
    exact hsut (hgC b s hs).1 (hgC b s hs).2.1 hs0
  have hW' {y : N} (hy : y ∈ C) : W y = i + (2 * riseWindow w (turn (φ y)) - 1) :=
    hW y (hC hy).1 (hC hy).2
  have h0 : (0 : ℝ) ∈ Icc (-c) c := ⟨by linarith [hc.1], hc.1.le⟩
  have hend (b : Bool) : ∃ t ∈ Icc (-c) c, ∀ y ∈ C, P.height y = 0 → g b (turn (φ y)) = y →
      (y ∈ layerSutures P W i ↔ turn (φ y) = t) := by
    by_cases h1 : 0 < P.sign (g b 0)
    · refine ⟨-c, ⟨le_rfl, by linarith [hc.1]⟩, fun y hy hy0 hyb => ?_⟩
      have hs : 0 < P.sign y := hyb ▸ hsign b h0 (abs_le.1 (hC hy).1.2.2) h1
      refine ⟨fun hys => ?_, fun ht => ⟨hy0, .inr (.inl ⟨?_, hs⟩)⟩⟩
      · obtain ⟨-, h2 | ⟨h2, -⟩ | ⟨-, h2⟩⟩ := hys
        · exact absurd h2 hs.ne'
        · rw [hW' hy] at h2
          exact eq_of_riseWindow_eq hw.1 (by linarith) ⟨by linarith, by linarith⟩
        · exact absurd h2 hs.not_gt
      · rw [hW' hy, ht, hwc']
        ring
    · refine ⟨c, ⟨by linarith [hc.1], le_rfl⟩, fun y hy hy0 hyb => ?_⟩
      have hs : P.sign y < 0 := (hsut hy hy0).lt_of_le (not_lt.1 fun h2 => h1
        (hsign b (abs_le.1 (hC hy).1.2.2) h0 (hyb.symm ▸ h2)))
      refine ⟨fun hys => ?_, fun ht => ⟨hy0, .inr (.inr ⟨?_, hs⟩)⟩⟩
      · obtain ⟨-, h2 | ⟨-, h2⟩ | ⟨h2, -⟩⟩ := hys
        · exact absurd h2 hs.ne
        · exact absurd h2 hs.not_gt
        · rw [hW' hy] at h2
          exact eq_of_riseWindow_eq hw.1 (by linarith) ⟨by linarith, by linarith⟩
      · rw [hW' hy, ht, hwc]
        ring
  choose t ht hty using hend
  have hmem (b : Bool) : g b (t b) ∈ C ∩ layerSutures P W i := by
    obtain ⟨h1, h2, h3⟩ := hgC b (t b) (ht b)
    exact ⟨h1, (hty b _ h1 h2 (by rw [h3])).2 h3⟩
  have : C ∩ layerSutures P W i = {g false (t false), g true (t true)} := by
    ext y
    constructor
    · rintro ⟨hy, hys⟩
      obtain ⟨b, hb, -⟩ := hgu y hy hys.1
      have := (hty b y hy hys.1 hb).1 hys
      cases b
      · left
        rw [← this]
        exact hb.symm
      · right
        rw [← this]
        exact hb.symm
    · rintro (rfl | rfl)
      exacts [hmem _, hmem _]
  rw [this, ncard_pair]
  intro h2
  have h3 := (hgC true (t true) (ht true)).2.2
  have h4 := (hgC false (t false) (ht false)).2.2
  refine Bool.false_ne_true ((hgu _ (hmem true).1 (hgC true (t true) (ht true)).2.1).unique ?_ ?_)
  · rw [← h2, h4]
  · rw [h3]

/-- **Necks of the inner layers.** -/
theorem IsTightPair.exists_isLayerSheet_inner (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ W : N → ℝ,
      W = (fun x => levelClip (k + l) (levelFun w v φ ψ x)) →
      (∀ x, P.IsParallelToFilled (levelMap W) x → x ∈ P.filledBand δ) →
      ∀ i ∈ Ioo (0 : ℤ) (k + l), ∃ (σ : N → ℂ) (θ : N → ℝ), ContinuousOn θ P.side ∧
        (∀ x ∈ P.side, σ x = φ x * (Circle.exp (θ x) : ℂ)) ∧ IsLayerSheet P W i σ := by
  obtain ⟨w₁, hw₁, hneck⟩ := h.exists_isNeck_inner
  obtain ⟨w₂, hw₂, hw₂4, hof⟩ := h.exists_isLayerSheet_of
  refine ⟨min w₁ w₂, lt_min hw₁ hw₂, fun w ⟨hw, hlt⟩ W hW hpar i hi => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
  have hw4 : w ≤ 1 / 4 := h2.le.trans hw₂4
  obtain ⟨c, hc, hwc⟩ := exists_riseWindow_eq hw
  set f : ℝ → ℝ := fun t => 1 / 2 + (t - i) / 2 with hf
  have hi' : i ∈ Ioo (0 : ℤ) (k + l : ℕ) := by exact_mod_cast hi
  have hlayer := layer_inner_eq h.isLiftedPair hw hw4 hwc hi'
  rw [← hW] at hlayer
  refine hof w ⟨hw, h2⟩ _ W rfl hW hpar i f
    (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const 2)) (fun x hx hx1 hxb => ?_)
    fun x hx hx1 => ?_
  · obtain ⟨hxc, -⟩ : x ∈ {y ∈ crossStrip P φ ψ c | v y = i + 2 * turn (φ y)} := hlayer ▸ ⟨hx, hx1⟩
    have h3 : |turn (φ x)| < w := hxc.2.2.trans_lt hc.2
    exact absurd ⟨hxc.1, h3, by rwa [hxc.2.1, abs_neg]⟩ hxb
  · have hx' : x ∈ {y ∈ crossStrip P φ ψ c | v y = i + 2 * turn (φ y)} := hlayer ▸ ⟨hx, hx1⟩
    rw [hlayer]
    refine hneck w ⟨hw, h1⟩ c hc hwc i hi W (fun y hy hyi => ?_) x hx'.1 hx'.2
    obtain ⟨⟨-, h3⟩, h4⟩ : y ∈ {y ∈ layer P W i | layerMap w f φ (levelFun w v φ ψ) y = 1} :=
      hlayer ▸ ⟨hy, hyi⟩
    simp only [hW] at h3 ⊢
    rw [levelClip_inner_iff hi'] at h3
    rw [levelClip_inner hi' h3]
    have h5 := abs_le.1 h3
    rw [layerMap_eq_one_iff hw hw4 (h.isLiftedPair.isSheet_left.norm_eq_one y hy.1)
      ⟨by simp only [hf]; linarith, by simp only [hf]; linarith⟩] at h4
    rw [h4, hf]
    ring

end FurtherTheorems.ZeroSurgery

end
