/-
Paths next to `R₋` and next to a sheet are pushed into the germ of the rounded cuts.
-/
import Canon.KnotFloer.Proofs.Fibred.SlabSlide

/-!
# Paths of the germ of the rounded cuts

A path next to `R₋` off the sheet is pushed down to small heights, and a path in the collar above
the sheet down to the sheet.  There the suture function of the rounded cuts is negative, and so it
is on the tracks of the ends when these are low, or close to the sheet.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_homotopicIn_cutGerm_of_rMinus`
* `FurtherTheorems.ZeroSurgery.exists_joinedIn_cutGerm_of_collarAbove`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured Canon.Sutured.Piece FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

/-- A path is homotopic to the path along the other three sides of a square. -/
theorem exists_homotopicIn_of_square {X : Type*} [TopologicalSpace X] {A M : Set X} {x y : X}
    (p : Path x y) (F : C(I × I, X)) (hF : ∀ t, F (0, t) = p t) (hM : ∀ z, F z ∈ M)
    (h0 : ∀ u, F (u, 0) ∈ A) (h1 : ∀ u, F (u, 1) ∈ A) (hA : ∀ t, F (1, t) ∈ A) :
    ∃ q : Path x y, (∀ t, q t ∈ A) ∧ p.HomotopicIn M q := by
  let e₁ : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun u => (u, 0), by fun_prop⟩, rfl, rfl⟩
  let e₂ : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let e₃ : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let e₄ : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun u => (u, 1), by fun_prop⟩, rfl, rfl⟩
  let e := (e₁.trans e₂).trans e₄.symm
  have := unitInterval.simplyConnectedSpace_prod
  have he : ∀ t, e t ∈ F ⁻¹' A :=
    Path.trans_mem (Path.trans_mem (fun u => h0 u) fun t => hA t) (Path.symm_mem fun u => h1 u)
  refine ⟨(e.map F.continuous).cast (by simp [hF]) (by simp [hF]), fun t => he t,
    fun t => hF t ▸ hM _, fun t => hM _, ?_⟩
  refine Path.Homotopic.of_forall_eq (fun t => Subtype.ext ?_) (fun t => ?_)
    ((SimplyConnectedSpace.paths_homotopic e₃ e).map
      (⟨fun z => ⟨F z, hM z⟩, by fun_prop⟩ : C(I × I, M)))
  exacts [(hF t).symm, rfl]

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- **Down to `R₋`.**  A path next to `R₋` off the sheet, with low ends that lie off the sheet or
above it, is homotopic off the sheet to a path of the germ of the rounded cuts. -/
theorem exists_homotopicIn_cutGerm_of_rMinus (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η > (0 : ℝ), ∀ m > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∀ {x y : N} (q : Path x y),
        (∀ t, q t ∈ cutInterior P φ ∧ P.height (q t) ≤ e ∧ P.sign (q t) ≤ -η) →
        (∀ w, w = x ∨ w = y → P.height w ≤ κ ∧
          (m ≤ cutGauge φ w ∨ 0 < (φ w).re ∧ (φ w).im ∈ Ioo 0 e)) →
        ∃ q' : Path x y, (∀ t, q' t ∈ cutGerm P φ δ) ∧ q.HomotopicIn (cutInterior P φ) q' := by
  obtain ⟨Φ, hc, h0, e, he, h⟩ := exists_heightFlow hφ
  refine ⟨e, he, fun η hη m hm δ hδ => ?_⟩
  set E := min (e ^ 2) 2
  set S := min η e
  have hE : 0 < E := lt_min (by positivity) two_pos
  have hS : 0 < S := lt_min hη he
  -- the flow down the height
  have key : ∀ x ∈ cutInterior P φ, P.height x ≤ e → P.sign x ≤ -η → ∀ r ∈ Ico 0 (P.height x),
      Φ r x ∈ cutInterior P φ ∧ P.height (Φ r x) = P.height x - r ∧ P.sign (Φ r x) ≤ -S ∧
        min (cutGauge φ x) E ≤ cutGauge φ (Φ r x) ∧
        (0 < (φ x).re ∧ (φ x).im ∈ Ioo 0 e → φ (Φ r x) = φ x) := by
    intro x hx hxe hxη r hr
    obtain ⟨h1, h2, h3⟩ := h x hxe (by linarith) r ⟨hr.1, hr.2.le⟩
    have hpos : 0 < P.height (Φ r x) := by linarith [hr.2]
    refine ⟨⟨hpos, fun h4 => hx.2 ?_⟩, h1, ?_, ?_, fun h4 => h3 (.inl ⟨?_, h4.1⟩)⟩
    · rw [← h3 (.inr (by simp [h4, he]))]
      exact h4
    · rcases h2 with h2 | h2
      · linarith [min_le_left η e]
      · linarith [min_le_right η e]
    · by_cases h4 : |(φ (Φ r x)).im| < e ∧ 0 < (φ (Φ r x)).re
      · rw [cutGauge, cutGauge, h3 (.inr h4)]
        exact min_le_left _ _
      · obtain ⟨-, h5, -, h6, -⟩ := cutGauge_bounds hφ hpos.le
        refine (min_le_right _ _).trans ?_
        rcases not_and_or.1 h4 with h7 | h7
        · refine (min_le_left _ _).trans (le_trans ?_ h5)
          rw [← sq_abs (φ (Φ r x)).im]
          exact pow_le_pow_left₀ he.le (not_lt.1 h7) 2
        · exact (min_le_right _ _).trans (by linarith [not_lt.1 h7])
    · rw [abs_of_pos h4.2.1]
      exact h4.2.2
  have germ : ∀ y ∈ cutInterior P φ, ∀ c, P.height y ≤ c → 4 * c < δ →
      P.height y * -(φ y).im < cutGauge φ y * -P.sign y → y ∈ cutGerm P φ δ := by
    intro y hy c hyc hc hs
    have h1 := cutGauge_pos_of_ne hy.2
    obtain ⟨-, -, h2, -⟩ := cutGauge_bounds hφ hy.1.le
    refine ⟨⟨mul_pos h1 hy.1, ?_⟩, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right h2 hy.1.le]
    · rw [cutSign]
      linarith
  have sign : ∀ y ∈ cutInterior P φ, ∀ g > (0 : ℝ), P.height y < g * S → P.sign y ≤ -S →
      g ≤ cutGauge φ y → P.height y * -(φ y).im < cutGauge φ y * -P.sign y := by
    intro y hy g hg hyg hs hg'
    obtain ⟨h1, -⟩ := cutGauge_bounds hφ hy.1.le
    have h2 : P.height y * -(φ y).im ≤ P.height y * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h1).1]) hy.1.le
    have h3 : g * S ≤ cutGauge φ y * -P.sign y :=
      mul_le_mul hg' (by linarith) hS.le (hg.le.trans hg')
    linarith
  have hgc : Continuous fun x => cutGauge φ x :=
    Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)
  refine ⟨min (δ / 8) (min m E * S / 2), by positivity, fun {x y} q hq hxy => ?_⟩
  obtain ⟨g, hg, hgq⟩ := exists_pos_le (isCompact_range q.continuous) hgc.continuousOn
    (forall_mem_range.2 fun t => cutGauge_pos_of_ne (hq t).1.2)
  have hgE : 0 < min g E * S := by positivity
  obtain ⟨l, hl, hle⟩ : ∃ l ∈ Ioo (0 : ℝ) 1, l * e ≤ min (δ / 8) (min g E * S / 2) := by
    refine ⟨min (1 / 2) (min (δ / 8) (min g E * S / 2) / e), ⟨by positivity,
      (min_le_left _ _).trans_lt one_half_lt_one⟩, ?_⟩
    rw [← le_div_iff₀ he]
    exact min_le_right _ _
  have hr : ∀ w : N, 0 < P.height w → ∀ u : I,
      u * (1 - l) * P.height w ∈ Ico 0 (P.height w) := fun w hw u => by
    have h1 : 0 ≤ u * (1 - l) := mul_nonneg u.2.1 (by linarith [hl.2])
    have h2 : u * (1 - l) < 1 := (mul_le_of_le_one_left (by linarith [hl.2]) u.2.2).trans_lt
      (by linarith [hl.1])
    exact ⟨mul_nonneg h1 hw.le, mul_lt_of_lt_one_left hw h2⟩
  have hend : ∀ w, w = x ∨ w = y → ∀ u : I,
      Φ (u * (1 - l) * P.height w) w ∈ cutGerm P φ δ := by
    intro w hw u
    obtain ⟨h1, h2⟩ := hxy w hw
    obtain ⟨h3, h4, h5⟩ : w ∈ cutInterior P φ ∧ P.height w ≤ e ∧ P.sign w ≤ -η := by
      rcases hw with rfl | rfl
      · simpa using hq 0
      · simpa using hq 1
    obtain ⟨k1, k2, k3, k4, k5⟩ := key w h3 h4 h5 _ (hr w h3.1 u)
    have h6 : P.height (Φ (u * (1 - l) * P.height w) w) ≤ min (δ / 8) (min m E * S / 2) := by
      linarith [(hr w h3.1 u).1]
    refine germ _ k1 _ h6 (by linarith [min_le_left (δ / 8) (min m E * S / 2)]) ?_
    rcases h2 with h2 | h2
    · have h7 : 0 < min m E * S := by positivity
      exact sign _ k1 (min m E) (by positivity)
        (by linarith [min_le_right (δ / 8) (min m E * S / 2)]) k3
        ((min_le_min_right E h2).trans k4)
    · have h7 := mul_pos k1.1 h2.2.1
      have h8 := mul_pos (cutGauge_pos_of_ne k1.2) (hS.trans_le (le_neg_of_le_neg k3))
      rw [k5 h2]
      linarith
  refine exists_homotopicIn_of_square q ⟨fun z => Φ (z.1 * (1 - l) * P.height (q z.2)) (q z.2),
    hc.comp ((((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      (P.continuous_height.comp (q.continuous.comp continuous_snd))).prodMk
        (q.continuous.comp continuous_snd))⟩ (fun t => by simp [h0])
    (fun z => (key _ (hq z.2).1 (hq z.2).2.1 (hq z.2).2.2 _ (hr _ (hq z.2).1.1 z.1)).1)
    (fun u => by simpa using hend x (.inl rfl) u) (fun u => by simpa using hend y (.inr rfl) u)
    fun t => ?_
  obtain ⟨h1, h2, h3⟩ := hq t
  obtain ⟨k1, k2, k3, k4, -⟩ := key _ h1 h2 h3 _ (hr _ h1.1 1)
  rw [Icc.coe_one, one_mul] at k1 k2 k3 k4
  have h4 : P.height (Φ ((1 - l) * P.height (q t)) (q t)) ≤ min (δ / 8) (min g E * S / 2) := by
    have := mul_le_mul_of_nonneg_left h2 hl.1.le
    linarith
  show Φ (((1 : I) : ℝ) * (1 - l) * P.height (q t)) (q t) ∈ cutGerm P φ δ
  rw [Icc.coe_one, one_mul]
  exact germ _ k1 _ h4 (by linarith [min_le_left (δ / 8) (min g E * S / 2)])
    (sign _ k1 (min g E) (by positivity) (by linarith [min_le_right (δ / 8) (min g E * S / 2)]) k3
      ((min_le_min_right E (hgq _ (mem_range_self t))).trans k4))

/-- **Down to the sheet.**  A path of the collar above the sheet that begins close to the sheet is
pushed down to it; its other end moves at the same height to a point that is joined to the beginning
in the germ of the rounded cuts. -/
theorem exists_joinedIn_cutGerm_of_collarAbove (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ a ≤ e, ∀ m > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ v > (0 : ℝ), ∀ z w,
      JoinedIn (collarAbove P φ a) z w → m ≤ P.height z → (φ z).im ≤ v → P.height w < e →
        ∃ y ∈ collarAbove P φ a, JoinedIn (cutGerm P φ δ) z y ∧ P.height y = P.height w ∧
          (P.sign y = P.sign w ∨ e ≤ P.sign w ∨ P.sign y ≤ -e) := by
  obtain ⟨Φ, hc, h0, e, he, h⟩ := exists_collarFlow hφ
  have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hφ.contMDiff.continuous
  obtain ⟨C, hC⟩ := P.isCompact_side.exists_bound_of_continuousOn
    (P.continuous_height.prodMk P.continuous_sign).continuousOn
  set B := max C 1
  have hB : 1 ≤ B := le_max_right _ _
  have hbd : ∀ y, 0 ≤ P.height y → P.height y ≤ B ∧ P.sign y ≤ B := fun y hy => by
    have h1 := (hC y hy).trans (le_max_left C 1)
    exact ⟨(le_abs_self _).trans ((norm_fst_le _).trans h1),
      (le_abs_self _).trans ((norm_snd_le _).trans h1)⟩
  -- points close to the sheet and not too low lie in the germ
  have germ : ∀ y, 0 < P.height y → 0 < (φ y).re → 0 < (φ y).im → ∀ δ, ∀ g ≤ P.height y,
      (φ y).im ≤ min 1 (min δ g / (4 * B)) → y ∈ cutGerm P φ δ := by
    intro y hy hre hy' δ g hg hv
    obtain ⟨h1, h2⟩ := le_min_iff.1 hv
    rw [le_div_iff₀ (by positivity)] at h2
    obtain ⟨h3, h4⟩ := hbd y hy.le
    have h5 := cutGauge_le_two_mul_sq hφ hy.le hre.le
    have h6 : 0 < cutGauge φ y := cutGauge_pos_of_ne fun h => by simp [h] at hy'
    have h7 := h2.trans (min_le_left δ g)
    have h8 := h2.trans (min_le_right δ g)
    have h9 : (φ y).im ^ 2 ≤ (φ y).im := by nlinarith
    have h10 : 0 < (φ y).im * B := by positivity
    refine ⟨⟨mul_pos h6 hy, ?_⟩, ?_⟩
    · have : cutGauge φ y * P.height y ≤ 2 * (φ y).im * B :=
        mul_le_mul (by linarith) h3 hy.le (by linarith)
      linarith
    · have h11 : cutGauge φ y * P.sign y ≤ 2 * (φ y).im ^ 2 * B :=
        (mul_le_mul_of_nonneg_left h4 h6.le).trans
          (mul_le_mul_of_nonneg_right h5 (zero_le_one.trans hB))
      rw [cutSign]
      nlinarith
  refine ⟨e, he, fun a ha m hm δ hδ => ⟨min 1 (min δ (min m e) / (4 * B)), by positivity,
    fun z w hzw hz hzv hw => ?_⟩⟩
  obtain ⟨p, hp⟩ := hzw
  obtain ⟨g, hg, hgp⟩ := exists_pos_le (isCompact_range p.continuous)
    P.continuous_height.continuousOn (forall_mem_range.2 fun t => (hp t).1)
  obtain ⟨l, hl, hle⟩ : ∃ l ∈ Ioo (0 : ℝ) 1, l * e ≤ min 1 (min δ (min g e) / (4 * B)) := by
    refine ⟨min (1 / 2) (min 1 (min δ (min g e) / (4 * B)) / e), ⟨by positivity,
      (min_le_left _ _).trans_lt one_half_lt_one⟩, ?_⟩
    rw [← le_div_iff₀ he]
    exact min_le_right _ _
  have key : ∀ x ∈ collarAbove P φ a, ∀ s ∈ Icc 0 (1 - l),
      Φ (s * (φ x).im) x ∈ collarAbove P φ a ∧
        (φ (Φ (s * (φ x).im) x)).im = (1 - s) * (φ x).im ∧
        min (P.height x) e ≤ P.height (Φ (s * (φ x).im) x) := by
    intro x hx s hs
    have hx' := hx.2.2.1
    have h1 : s * (φ x).im ≤ (φ x).im := mul_le_of_le_one_left hx'.le (by linarith [hs.2, hl.1])
    have h2 : 0 ≤ s * (φ x).im := mul_nonneg hs.1 hx'.le
    obtain ⟨k1, k2, k3, -⟩ := h x hx.1.le hx.2.1 (hx.2.2.2.le.trans ha) _ ⟨h2, by linarith⟩
    have h3 : min (P.height x) e ≤ P.height (Φ (s * (φ x).im) x) :=
      k3.elim (fun h => h ▸ min_le_left _ _) fun h => (min_le_right _ _).trans h.2
    have h4 : 0 < (1 - s) * (φ x).im := mul_pos (by linarith [hs.2, hl.1]) hx'
    refine ⟨⟨(lt_min hx.1 he).trans_le h3, k2, ?_⟩, by rw [k1]; ring, h3⟩
    rw [k1]
    exact ⟨by linarith, by linarith [hx.2.2.2]⟩
  have hz' : z ∈ collarAbove P φ a := by simpa using hp 0
  have hw' : w ∈ collarAbove P φ a := by simpa using hp 1
  have hl' : 1 - l ∈ Icc 0 (1 - l) := right_mem_Icc.2 (by linarith [hl.2])
  refine ⟨Φ ((1 - l) * (φ w).im) w, (key w hw' _ hl').1, JoinedIn.trans
    (y := Φ ((1 - l) * (φ z).im) z)
    ⟨{ toFun := fun u => Φ (u * (1 - l) * (φ z).im) z
       continuous_toFun := hc.comp (((continuous_subtype_val.mul continuous_const).mul
         continuous_const).prodMk continuous_const)
       source' := by simp [h0]
       target' := by simp }, fun u => ?_⟩
    ⟨{ toFun := fun t => Φ ((1 - l) * (φ (p t)).im) (p t)
       continuous_toFun := hc.comp ((continuous_const.mul (him.comp p.continuous)).prodMk
         p.continuous)
       source' := by simp
       target' := by simp }, fun t => ?_⟩, ?_⟩
  · have hu : (u : ℝ) * (1 - l) ∈ Icc 0 (1 - l) :=
      ⟨mul_nonneg u.2.1 hl'.1, mul_le_of_le_one_left hl'.1 u.2.2⟩
    obtain ⟨k1, k2, k3⟩ := key z hz' _ hu
    refine germ _ k1.1 k1.2.1 k1.2.2.1 δ (min m e) ((min_le_min_right e hz).trans k3) ?_
    rw [k2]
    exact (mul_le_of_le_one_left hz'.2.2.1.le (by linarith [hu.1])).trans hzv
  · obtain ⟨k1, k2, k3⟩ := key _ (hp t) _ hl'
    refine germ _ k1.1 k1.2.1 k1.2.2.1 δ (min g e)
      ((min_le_min_right e (hgp _ (mem_range_self t))).trans k3) ?_
    rw [k2, sub_sub_cancel]
    exact (mul_le_mul_of_nonneg_left ((hp t).2.2.2.le.trans ha) hl.1.le).trans hle
  · have h1 := hw'.2.2.1
    obtain ⟨-, -, k3, k4⟩ := h w hw'.1.le hw'.2.1 (hw'.2.2.2.le.trans ha) ((1 - l) * (φ w).im)
      ⟨mul_nonneg hl'.1 h1.le, by nlinarith [hl.1]⟩
    exact ⟨k3.resolve_right fun h => hw.not_ge h.1, (k4 hw).imp_right
      (Or.imp (fun h => h.1) fun h => h.2)⟩

end FurtherTheorems.ZeroSurgery
