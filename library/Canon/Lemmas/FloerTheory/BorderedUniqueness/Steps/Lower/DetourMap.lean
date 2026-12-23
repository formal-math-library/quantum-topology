/-
The detour of a circle through a band sum.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.FloerAnalysis.SURG.TriangleWindows
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The detour

For a band path of bands `G` from the circle `s` to `j` and small `ε` and `η`, the detour follows
the circle `s` near the foot of the path, leaves it by a strand of the band, goes once round the
copy of `j` at height `η` and comes back by the other strand.  The map that carries the foot to
the detour and fixes the other points keeps smooth regular curves along the circle smooth and
regular.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.detour`: the detour, in the coordinate along the foot.
* `FloerTheory.BorderedUniqueness.Lower.detourMap`: the map.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.image_detour`: its points.
* `FloerTheory.BorderedUniqueness.Lower.regular_detourMap`: regular curves stay regular.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*}

/-- The detour by the parameter along it: down to `-ε` and from `2π - ε` on the foot, in between
the strands and the copy. -/
def detourPath (G : n → ℝ × ℝ → S) (j : n) (ψ : ℝ × ℝ → S) (w₀ ε η τ : ℝ) : S :=
  if τ ≤ 0 then ψ (-(strand ε η ((τ + ε) / ε)).1, (strand ε η ((τ + ε) / ε)).2)
  else if τ ≤ 2 * π - 2 * ε then G j (w₀ + ε + τ, η)
  else ψ (strand ε η ((2 * π - ε - τ) / ε))

/-- The parameter along the detour of a point of the foot. -/
def detourShift (ε x : ℝ) : ℝ :=
  x + (2 * π - 2 * ε) * Real.smoothTransition ((x + ε) / (2 * ε))

/-- The detour, in the coordinate along the foot. -/
def detour (G : n → ℝ × ℝ → S) (j : n) (ψ : ℝ × ℝ → S) (w₀ ε η x : ℝ) : S :=
  detourPath G j ψ w₀ ε η (detourShift ε x)

/-- The foot of the path on the circle `s`. -/
def footSet (G : n → ℝ × ℝ → S) (s : n) (u₀ δ : ℝ) : Set S :=
  (fun x => G s (u₀ + x, 0)) '' Ioo (-δ) δ

open Classical in
/-- The map that carries the foot to the detour and fixes the other points. -/
def detourMap (G : n → ℝ × ℝ → S) (s j : n) (ψ : ℝ × ℝ → S) (u₀ w₀ δ ε η : ℝ) (p : S) : S :=
  if p ∈ footSet G s u₀ δ then
    detour G j ψ w₀ ε η (invFunOn (fun x => G s (u₀ + x, 0)) (Ioo (-δ) δ) p)
  else p

/-- A curve that runs as a local diffeomorphism of a regular plane curve is regular. -/
theorem regular_comp {Φ : ℝ × ℝ → S} {q : ℝ → ℝ × ℝ} {γ : ℝ → S} {t : ℝ} {v : ℝ × ℝ}
    (hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Φ (q t)) (hq : ContDiffAt ℝ ∞ q t)
    (hv : HasDerivAt q v t) (hv0 : v ≠ 0) (hγ : γ =ᶠ[𝓝 t] Φ ∘ q) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ t ∧ curveVelocity γ t ≠ 0 := by
  refine ⟨(hΦ.contMDiffAt.comp t (contMDiffAt_iff_contDiffAt.2 hq)).congr_of_eventuallyEq hγ, ?_⟩
  rw [Surgery.curveVelocity_comp (hΦ.mdifferentiableAt (by simp)) hv hγ]
  intro h
  exact hv0 ((hΦ.bijective_mfderiv (by simp)).1 (h.trans (map_zero _).symm))

variable {G : n → ℝ × ℝ → S} {K B : Set S} {s j : n} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ}

/-- The shift before the foot of the strands. -/
theorem detourShift_of_le {x : ℝ} (hε : 0 < ε) (h : x ≤ -ε) : detourShift ε x = x := by
  rw [detourShift, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero]

/-- The shift after it. -/
theorem detourShift_of_ge {x : ℝ} (hε : 0 < ε) (h : ε ≤ x) :
    detourShift ε x = x + (2 * π - 2 * ε) := by
  rw [detourShift, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith)), mul_one]

/-- The shift is smooth with positive slope. -/
theorem hasDerivAt_detourShift (hε : 0 < ε) (hεπ : ε ≤ π) (x : ℝ) :
    ∃ v, 1 ≤ v ∧ HasDerivAt (detourShift ε) v x := by
  have hd : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y =>
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) y).hasDerivAt
  refine ⟨_, ?_, (hasDerivAt_id x).add (((hd _).comp x
    (((hasDerivAt_id x).add_const ε).div_const (2 * ε))).const_mul (2 * π - 2 * ε))⟩
  have h0 := (Real.smoothTransition.monotone.deriv_nonneg : 0 ≤ deriv Real.smoothTransition
    ((x + ε) / (2 * ε)))
  have h1 : (0 : ℝ) ≤ 1 / (2 * ε) := by positivity
  have := mul_nonneg (show (0 : ℝ) ≤ 2 * π - 2 * ε by linarith) (mul_nonneg h0 h1)
  simp only [id]
  linarith

/-- The shift is smooth. -/
theorem contDiff_detourShift (ε : ℝ) : ContDiff ℝ ∞ (detourShift ε) :=
  contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)))

/-- The shift is increasing. -/
theorem strictMono_detourShift (hεπ : ε ≤ π) (hε : 0 < ε) : StrictMono (detourShift ε) := by
  refine strictMono_of_deriv_pos fun x => ?_
  obtain ⟨v, hv, hd⟩ := hasDerivAt_detourShift hε hεπ x
  rw [hd.deriv]
  linarith

/-- The shift carries `[-ε, ε]` onto the part of the detour between the strands' ends. -/
theorem image_detourShift (hεπ : ε ≤ π) (hε : 0 < ε) :
    detourShift ε '' Icc (-ε) ε = Icc (-ε) (2 * π - ε) := by
  have hc : Continuous (detourShift ε) := (contDiff_detourShift ε).continuous
  have h1 := detourShift_of_le hε le_rfl
  have h2 : detourShift ε ε = 2 * π - ε := by rw [detourShift_of_ge hε le_rfl]; ring
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨h1 ▸ (strictMono_detourShift hεπ hε).monotone hx.1,
      h2 ▸ (strictMono_detourShift hεπ hε).monotone hx.2⟩
  · intro τ hτ
    exact intermediate_value_Icc (by linarith) hc.continuousOn (by rwa [h1, h2])

variable (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ) (hε : 0 < ε) (hεδ : ε < δ)
  (hη : 0 < η) (hηδ : η < δ)

include hψ hεδ in
/-- The width is less than a half period. -/
theorem width_le_pi : ε ≤ π := by linarith [hψ.lt, Real.pi_gt_three]

include hψ hηδ in
/-- The height is less than one. -/
theorem height_lt_one : η < 1 := by linarith [hψ.lt]

include hψ in
/-- The rectangle of the path is a local diffeomorphism and injective. -/
theorem rect_chart : InjOn ψ (Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ p ∈ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ p := by
  obtain ⟨U, -, hsub, -, hinj, hloc⟩ := hψ.chart
  exact ⟨hinj.mono hsub, fun p hp => hloc p (hsub hp)⟩

include hψ in
/-- The bottom of the rectangle. -/
theorem rect_zero {X : ℝ} (hX : |X| ≤ δ) : ψ (X, 0) = G s (u₀ + X, 0) :=
  hψ.apply_start X 0 hX (by simpa using hψ.pos.le)

include hψ hη hηδ in
/-- The rectangle at the height of the copy. -/
theorem rect_top {X : ℝ} (hX : |X| ≤ δ) : ψ (X, 1 - η) = G j (w₀ - X, η) :=
  hψ.apply_end X η hX (by rw [abs_of_pos hη]; exact hηδ.le)

/-- The points of the detour: in the rectangle above its bottom and up to the copy, or on the
copy. -/
def detourSpace (G : n → ℝ × ℝ → S) (j : n) (ψ : ℝ × ℝ → S) (δ η : ℝ) : Set S :=
  ψ '' (Ioo (-δ) δ ×ˢ Ioc 0 (1 - η)) ∪ range fun w => G j (w, η)

include hG hψ hη hηδ in
/-- The detour meets the middle circle of no band. -/
theorem detourSpace_notMem_core {p : S} (hp : p ∈ detourSpace G j ψ δ η) (k : n) (u : ℝ) :
    p ≠ G k (u, 0) := by
  have h1 : |(0 : ℝ)| < 1 := by norm_num
  have hδ1 : δ < 1 := by linarith [hψ.lt]
  rcases hp with ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩ | ⟨w, rfl⟩
  · have hX' : |X| ≤ δ := abs_le.2 ⟨hX.1.le, hX.2.le⟩
    intro he
    rcases le_or_gt Y δ with hY1 | hY1
    · have hY' : |Y| ≤ δ := abs_le.2 ⟨by linarith [hY.1, hψ.pos], hY1⟩
      rw [hψ.apply_start X Y hX' hY'] at he
      obtain rfl := hG.eq_of_apply_eq _ _ _ _ (hY'.trans_lt hδ1) h1 he
      exact hY.1.ne' ((hG.isBand _).injective _ _ (hY'.trans_lt hδ1) h1 he).1
    rcases lt_or_ge Y (1 - δ) with hY2 | hY2
    · exact hψ.apply_between X Y hX' hY1 hY2 k (u, 0) (by simpa using hψ.pos.le) he
    · have hY' : |1 - Y| ≤ δ := abs_le.2 ⟨by linarith [hY.2, hψ.pos], by linarith⟩
      have h := hψ.apply_end X (1 - Y) hX' hY'
      rw [sub_sub_cancel] at h
      rw [h] at he
      obtain rfl := hG.eq_of_apply_eq _ _ _ _ (hY'.trans_lt hδ1) h1 he
      have := ((hG.isBand _).injective _ _ (hY'.trans_lt hδ1) h1 he).1
      simp only at this
      linarith [hY.2]
  · have hη1 : |η| < 1 := by rw [abs_of_pos hη]; linarith
    intro he
    obtain rfl := hG.eq_of_apply_eq _ _ _ _ hη1 h1 he
    exact hη.ne' ((hG.isBand _).injective _ _ hη1 h1 he).1

include hψ hε hεδ hηδ in
/-- A point of the left strand is in the rectangle. -/
theorem left_mem {τ : ℝ} (hτ : τ ∈ Ioc (-δ) 0) :
    (-(strand ε η ((τ + ε) / ε)).1, (strand ε η ((τ + ε) / ε)).2) ∈
      Ioo (-δ) δ ×ˢ Icc (0 : ℝ) (1 - η) := by
  refine ⟨?_, strand_snd_mem (ε := ε) (height_lt_one hψ hηδ) _⟩
  show -(strand ε η ((τ + ε) / ε)).1 ∈ _
  rcases le_or_gt τ (-ε) with h | h
  · have ht : (τ + ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [strand_of_nonpos ht]
    dsimp only
    rw [show -(ε * (1 - (τ + ε) / ε)) = τ by field_simp; ring]
    exact ⟨hτ.1, by linarith [hτ.2, hψ.pos]⟩
  · have := strand_fst_mem (η := η) hε (t := (τ + ε) / ε)
      ⟨div_nonneg (by linarith) hε.le, (div_le_one hε).2 (by linarith [hτ.2])⟩
    constructor <;> linarith [this.1, this.2]

include hψ hε hεδ hηδ in
/-- A point of the right strand is in the rectangle. -/
theorem right_mem {τ : ℝ} (hτ : τ ∈ Ico (2 * π - 2 * ε) (2 * π - 2 * ε + δ)) :
    strand ε η ((2 * π - ε - τ) / ε) ∈ Ioo (-δ) δ ×ˢ Icc (0 : ℝ) (1 - η) := by
  refine ⟨?_, strand_snd_mem (ε := ε) (height_lt_one hψ hηδ) _⟩
  rcases le_or_gt (2 * π - ε) τ with h | h
  · rw [strand_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    show ε * (1 - (2 * π - ε - τ) / ε) ∈ _
    rw [show ε * (1 - (2 * π - ε - τ) / ε) = τ - (2 * π - 2 * ε) by field_simp; ring]
    exact ⟨by linarith [hτ.1, hψ.pos], by linarith [hτ.2]⟩
  · have := strand_fst_mem (η := η) hε (t := (2 * π - ε - τ) / ε)
      ⟨div_nonneg (by linarith) hε.le, (div_le_one hε).2 (by linarith [hτ.1])⟩
    constructor <;> linarith [this.1, this.2]

include hG hψ hε hεδ hη hηδ in
/-- The three readings of the detour agree near the upper ends of the strands. -/
theorem eventuallyEq_detourPath :
    (detourPath G j ψ w₀ ε η =ᶠ[𝓝 0]
      fun τ => ψ (-(strand ε η ((τ + ε) / ε)).1, (strand ε η ((τ + ε) / ε)).2)) ∧
    detourPath G j ψ w₀ ε η =ᶠ[𝓝 (2 * π - 2 * ε)]
      fun τ => ψ (strand ε η ((2 * π - ε - τ) / ε)) := by
  have hL : 0 < 2 * π - 2 * ε := by
    linarith [width_le_pi hψ hεδ, hψ.lt, Real.pi_gt_three]
  have hm : (0 : ℝ) < min (δ - ε) (2 * π - 2 * ε) := lt_min (by linarith) hL
  constructor
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hm] with τ hτ
    rw [Metric.mem_ball, Real.dist_0_eq_abs, lt_min_iff, abs_lt, abs_lt] at hτ
    rcases le_or_gt τ 0 with h | h
    · rw [detourPath, if_pos h]
    · rw [detourPath, if_neg h.not_ge, if_pos hτ.2.2.le,
        strand_of_one_le ((one_le_div hε).2 (by linarith)),
        show ε * ((τ + ε) / ε) = τ + ε by field_simp]
      rw [rect_top hψ hη hηδ (abs_le.2 ⟨by linarith [hτ.1.2], by linarith⟩)]
      congr 2
      ring
  · filter_upwards [Metric.ball_mem_nhds (2 * π - 2 * ε) hm] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hτ
    rcases le_or_gt τ (2 * π - 2 * ε) with h | h
    · rw [detourPath, if_neg (not_le.2 (by linarith [hτ.2.1])), if_pos h,
        strand_of_one_le ((one_le_div hε).2 (by linarith)),
        show ε * ((2 * π - ε - τ) / ε) = 2 * π - ε - τ by field_simp,
        rect_top hψ hη hηδ (abs_le.2 ⟨by linarith, by linarith [hτ.1.1]⟩),
        ← (hG.isBand j).periodic (w₀ - (2 * π - ε - τ)) η]
      congr 2
      ring
    · rw [detourPath, if_neg (not_le.2 (by linarith)), if_neg h.not_ge]

include hG hψ hε hεδ hη hηδ in
/-- The detour is regular. -/
theorem regular_detourPath {τ : ℝ} (hτ : τ ∈ Ioo (-δ) (2 * π - 2 * ε + δ)) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (detourPath G j ψ w₀ ε η) τ ∧
      curveVelocity (detourPath G j ψ w₀ ε η) τ ≠ 0 := by
  have hη1 := height_lt_one hψ hηδ
  obtain ⟨e0, eL⟩ := eventuallyEq_detourPath hG hψ hε hεδ hη hηδ
  have hrect : Ioo (-δ) δ ×ˢ Icc (0 : ℝ) (1 - η) ⊆ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Ioo_subset_Icc_self (Icc_subset_Icc_right (by linarith))
  have hL : 0 < 2 * π - 2 * ε := by linarith [width_le_pi hψ hεδ, hψ.lt, Real.pi_gt_three]
  by_cases h0 : τ ≤ 0
  · have he : detourPath G j ψ w₀ ε η =ᶠ[𝓝 τ]
        ψ ∘ fun τ => (-(strand ε η ((τ + ε) / ε)).1, (strand ε η ((τ + ε) / ε)).2) := by
      rcases h0.eq_or_lt with rfl | h
      · exact e0
      · filter_upwards [Iic_mem_nhds h] with u hu
        rw [detourPath, if_pos (show u ≤ 0 from hu)]
        rfl
    obtain ⟨v, hv, hd⟩ := exists_hasDerivAt_strand hε hη1 ((τ + ε) / ε)
    have h1 := hd.scomp τ (((hasDerivAt_id τ).add_const ε).div_const ε)
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ h1
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ h1
    refine regular_comp ((rect_chart hψ).2 _ (hrect (left_mem hψ hε hεδ hηδ ⟨hτ.1, h0⟩)))
      ?_ (hfst.neg.prodMk hsnd) ?_ he
    · have := (contDiff_strand ε η).comp ((contDiff_id.add (contDiff_const (c := ε))).div_const ε)
      exact (this.fst.neg.prodMk this.snd).contDiffAt
    · intro h
      obtain ⟨ha, hb⟩ := Prod.mk.inj h
      refine hv (Prod.ext ?_ ?_)
      · simpa [hε.ne'] using ha
      · simpa [hε.ne'] using hb
  by_cases h1 : 2 * π - 2 * ε ≤ τ
  · have he : detourPath G j ψ w₀ ε η =ᶠ[𝓝 τ]
        ψ ∘ fun τ => strand ε η ((2 * π - ε - τ) / ε) := by
      rcases h1.eq_or_lt with rfl | h
      · exact eL
      · filter_upwards [Ioi_mem_nhds h] with u hu
        rw [detourPath, if_neg (not_le.2 (hL.trans hu)), if_neg (not_le.2 (show _ < u from hu))]
        rfl
    obtain ⟨v, hv, hd⟩ := exists_hasDerivAt_strand hε hη1 ((2 * π - ε - τ) / ε)
    refine regular_comp ((rect_chart hψ).2 _ (hrect (right_mem hψ hε hεδ hηδ ⟨h1, hτ.2⟩)))
      ((contDiff_strand ε η).comp
        (((contDiff_const (c := 2 * π - ε)).sub contDiff_id).div_const ε)).contDiffAt
      (hd.scomp τ (((hasDerivAt_id τ).const_sub (2 * π - ε)).div_const ε)) ?_ he
    simp [hε.ne', hv]
  · rw [not_le] at h0 h1
    refine regular_comp ((hG.isBand j).isLocalDiffeomorphAt (w₀ + ε + τ, η)
      (show |η| < 1 by rw [abs_of_pos hη]; exact hη1))
      (((contDiff_const (c := w₀ + ε)).add contDiff_id).prodMk (contDiff_const (c := η))).contDiffAt
      (((hasDerivAt_id τ).const_add (w₀ + ε)).prodMk (hasDerivAt_const τ η)) (by simp) ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with u hu
    rw [detourPath, if_neg (not_le.2 hu.1), if_pos hu.2.le]
    rfl

include hG hψ hε hεδ hη hηδ in
/-- The detour is injective. -/
theorem injOn_detourPath :
    InjOn (detourPath G j ψ w₀ ε η) (Ioo (-δ) (2 * π - 2 * ε + δ)) := by
  have hη1 := height_lt_one hψ hηδ
  have hδ1 : δ < 1 := by linarith [hψ.lt]
  set L := 2 * π - 2 * ε with hL
  have hrect : Ioo (-δ) δ ×ˢ Icc (0 : ℝ) (1 - η) ⊆ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Ioo_subset_Icc_self (Icc_subset_Icc_right (by linarith))
  -- a point of the rectangle on the copy is on its top, at the same angle
  have hmeet : ∀ p ∈ Ioo (-δ) δ ×ˢ Icc (0 : ℝ) (1 - η), ∀ w, ψ p = G j (w, η) →
      p.2 = 1 - η ∧ ∃ k : ℤ, w - (w₀ - p.1) = k * (2 * π) := by
    rintro ⟨X, Y⟩ ⟨hX, hY⟩ w he
    have hX' : |X| ≤ δ := abs_le.2 ⟨hX.1.le, hX.2.le⟩
    have hη' : |η| < 1 := by rw [abs_of_pos hη]; exact hη1
    rcases le_or_gt Y δ with hY1 | hY1
    · have hY' : |Y| ≤ δ := abs_le.2 ⟨by linarith [hY.1, hψ.pos], hY1⟩
      rw [hψ.apply_start X Y hX' hY'] at he
      exact absurd (hG.eq_of_apply_eq _ _ _ _ (hY'.trans_lt hδ1) hη' he) hψ.ne
    rcases lt_or_ge Y (1 - δ) with hY2 | hY2
    · exact absurd he (hψ.apply_between X Y hX' hY1 hY2 j (w, η)
        (by simp only [abs_of_pos hη]; exact hηδ.le))
    · have hY' : |1 - Y| ≤ δ := abs_le.2 ⟨by linarith [hY.2, hψ.pos], by linarith⟩
      have h := hψ.apply_end X (1 - Y) hX' hY'
      rw [sub_sub_cancel] at h
      rw [h] at he
      obtain ⟨h2, k, hk⟩ := (hG.isBand j).injective _ _ (hY'.trans_lt hδ1) hη' he
      refine ⟨by simp only at h2 ⊢; linarith, -k, ?_⟩
      push_cast
      simp only at hk ⊢
      linarith
  set a : ℝ → ℝ × ℝ := fun τ => (-(strand ε η ((τ + ε) / ε)).1, (strand ε η ((τ + ε) / ε)).2)
  set c : ℝ → ℝ × ℝ := fun τ => strand ε η ((2 * π - ε - τ) / ε)
  have hA : ∀ τ ∈ Ioc (-δ) 0, a τ ∈ Ioo (-δ) δ ×ˢ Icc (0 : ℝ) (1 - η) ∧ (a τ).1 < 0 := by
    intro τ hτ
    refine ⟨left_mem hψ hε hεδ hηδ hτ, ?_⟩
    show -(strand ε η ((τ + ε) / ε)).1 < 0
    rcases le_or_gt τ (-ε) with h | h
    · have ht : (τ + ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      rw [strand_of_nonpos ht]
      dsimp only
      rw [show -(ε * (1 - (τ + ε) / ε)) = τ by field_simp; ring]
      linarith
    · exact neg_lt_zero.2 (strand_fst_mem hε ⟨div_nonneg (by linarith) hε.le,
        (div_le_one hε).2 (by linarith [hτ.2])⟩).1
  have hC : ∀ τ ∈ Ioo L (L + δ), c τ ∈ Ioo (-δ) δ ×ˢ Icc (0 : ℝ) (1 - η) ∧ 0 < (c τ).1 ∧
      (c τ).2 < 1 - η := by
    intro τ hτ
    refine ⟨right_mem hψ hε hεδ hηδ ⟨hτ.1.le, hτ.2⟩, ?_,
      strand_snd_lt (ε := ε) hη1 ((div_lt_one hε).2 (by linarith [hτ.1]))⟩
    rcases le_or_gt (2 * π - ε) τ with h | h
    · have ht : (2 * π - ε - τ) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp only [c, strand_of_nonpos ht]
      rw [show ε * (1 - (2 * π - ε - τ) / ε) = τ - L by rw [hL]; field_simp; ring]
      linarith [hτ.1]
    · exact (strand_fst_mem hε ⟨div_nonneg (by linarith) hε.le,
        (div_le_one hε).2 (by linarith [hτ.1])⟩).1
  have hAB : ∀ τ ∈ Ioc (-δ) 0, ∀ σ ∈ Ioc 0 L, ψ (a τ) ≠ G j (w₀ + ε + σ, η) := by
    intro τ hτ σ hσ he
    obtain ⟨h2, k, hk⟩ := hmeet _ (hA τ hτ).1 _ he
    have ht : τ = 0 := le_antisymm hτ.2 (not_lt.1 fun h0 =>
      (strand_snd_lt (ε := ε) hη1 ((div_lt_one hε).2 (show τ + ε < ε by linarith))).ne h2)
    subst ht
    simp only [a, zero_add, div_self hε.ne', strand_of_one_le le_rfl, mul_one] at hk
    have : σ = k * (2 * π) := by linarith
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [hσ.1, Real.pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [hσ.2, Real.pi_pos]
  have hBC : ∀ σ ∈ Ioc 0 L, ∀ τ ∈ Ioo L (L + δ), ψ (c τ) ≠ G j (w₀ + ε + σ, η) := fun σ _ τ hτ he =>
    (hC τ hτ).2.2.ne (hmeet _ (hC τ hτ).1 _ he).1
  have hAC : ∀ τ ∈ Ioc (-δ) 0, ∀ σ ∈ Ioo L (L + δ), ψ (a τ) ≠ ψ (c σ) := fun τ hτ σ hσ he => by
    have := (rect_chart hψ).1 (hrect (hA τ hτ).1) (hrect (hC σ hσ).1) he
    linarith [(hA τ hτ).2, (hC σ hσ).2.1, congrArg Prod.fst this]
  have hval : ∀ τ ∈ Ioo (-δ) (L + δ), (τ ∈ Ioc (-δ) 0 ∧ detourPath G j ψ w₀ ε η τ = ψ (a τ)) ∨
      (τ ∈ Ioc 0 L ∧ detourPath G j ψ w₀ ε η τ = G j (w₀ + ε + τ, η)) ∨
      (τ ∈ Ioo L (L + δ) ∧ detourPath G j ψ w₀ ε η τ = ψ (c τ)) := by
    intro τ hτ
    rcases le_or_gt τ 0 with h | h
    · exact Or.inl ⟨⟨hτ.1, h⟩, by rw [detourPath, if_pos h]⟩
    rcases le_or_gt τ L with h' | h'
    · exact Or.inr (Or.inl ⟨⟨h, h'⟩, by rw [detourPath, if_neg h.not_ge, if_pos h']⟩)
    · exact Or.inr (Or.inr ⟨⟨h', hτ.2⟩, by rw [detourPath, if_neg h.not_ge, if_neg h'.not_ge]⟩)
  intro τ hτ σ hσ he
  rcases hval τ hτ with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases hval σ hσ with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2] at he
  · have hp := (rect_chart hψ).1 (hrect (hA τ h1).1) (hrect (hA σ h2).1) he
    obtain ⟨hx, hy⟩ := Prod.mk.inj hp
    have := injOn_strand (η := η) hε hη1 (show (τ + ε) / ε ∈ Iic 1 from (div_le_one hε).2
      (by linarith [h1.2])) (show (σ + ε) / ε ∈ Iic 1 from (div_le_one hε).2 (by linarith [h2.2]))
      (Prod.ext (neg_inj.1 hx) hy)
    field_simp at this
    linarith
  · exact absurd he (hAB τ h1 σ h2)
  · exact absurd he (hAC τ h1 σ h2)
  · exact absurd he.symm (hAB σ h2 τ h1)
  · have hη' : |η| < 1 := by rw [abs_of_pos hη]; exact hη1
    have := congrArg Prod.fst ((hG.isBand j).eq_of_abs_lt (p := (w₀ + ε + τ, η))
      (q := (w₀ + ε + σ, η)) hη' hη' he
      (abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h2.1, h1.2]⟩))
    simpa using this
  · exact absurd he.symm (hBC τ h1 σ h2)
  · exact absurd he.symm (hAC σ h2 τ h1)
  · exact absurd he (hBC σ h2 τ h1)
  · have hp := (rect_chart hψ).1 (hrect (hC τ h1).1) (hrect (hC σ h2).1) he
    have := injOn_strand (η := η) hε hη1 (show (2 * π - ε - τ) / ε ∈ Iic 1 from (div_le_one hε).2
      (by linarith [h1.1])) (show (2 * π - ε - σ) / ε ∈ Iic 1 from (div_le_one hε).2
      (by linarith [h2.1])) hp
    field_simp at this
    linarith

include hψ hεδ hε in
/-- The shift of the foot stays in the detour. -/
theorem detourShift_mem {x : ℝ} (hx : x ∈ Ioo (-δ) δ) :
    detourShift ε x ∈ Ioo (-δ) (2 * π - 2 * ε + δ) := by
  have hm := strictMono_detourShift (width_le_pi hψ hεδ) hε
  have h1 := hm hx.1
  have h2 := hm hx.2
  rw [detourShift_of_le hε (by linarith : -δ ≤ -ε)] at h1
  rw [detourShift_of_ge hε hεδ.le] at h2
  exact ⟨h1, by linarith⟩

include hψ hε hεδ in
/-- Off the inner foot the detour is the circle `s`. -/
theorem detour_eq_foot {x : ℝ} (hx : |x| ≤ δ) (h : ε ≤ |x|) :
    detour G j ψ w₀ ε η x = G s (u₀ + x, 0) := by
  have hL : 0 < 2 * π - 2 * ε := by linarith [width_le_pi hψ hεδ, hψ.lt, Real.pi_gt_three]
  rw [detour, ← rect_zero hψ hx]
  rcases le_abs'.1 h with h' | h'
  · rw [detourShift_of_le hε h', detourPath, if_pos (by linarith),
      strand_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    congr 2
    field_simp
    ring
  · rw [detourShift_of_ge hε h', detourPath, if_neg (by linarith), if_neg (by linarith),
      strand_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    congr 2
    field_simp
    ring

include hψ hε hεδ hηδ in
/-- Over the inner foot the detour is in the detour space. -/
theorem detour_mem {x : ℝ} (hx : x ∈ Ioo (-ε) ε) :
    detour G j ψ w₀ ε η x ∈ detourSpace G j ψ δ η := by
  have hη1 := height_lt_one hψ hηδ
  have hm := strictMono_detourShift (width_le_pi hψ hεδ) hε
  have h1 := hm hx.1
  have h2 := hm hx.2
  rw [detourShift_of_le hε le_rfl] at h1
  rw [detourShift_of_ge hε le_rfl] at h2
  rw [detour, detourPath]
  split_ifs with ha hb
  · have hp := left_mem (η := η) hψ hε hεδ hηδ ⟨by linarith, ha⟩
    exact Or.inl ⟨_, ⟨hp.1, strand_snd_pos (ε := ε) hη1 (div_pos (by linarith) hε), hp.2.2⟩, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · have hp := right_mem (η := η) hψ hε hεδ hηδ
      ⟨(not_le.1 hb).le, show detourShift ε x < 2 * π - 2 * ε + δ by linarith⟩
    exact Or.inl ⟨_, ⟨hp.1, strand_snd_pos (ε := ε) hη1 (div_pos (by linarith) hε), hp.2.2⟩, rfl⟩

include hG hψ hε hεδ hη hηδ in
/-- **The points of the detour.** -/
theorem image_detour {g : ℝ → ℝ}
    (hg : ∀ X Y : ℝ, (Y ∈ Icc 0 (1 - η) ∧ X = g Y) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, strand ε η t = (X, Y)) :
    detour G j ψ w₀ ε η '' Icc (-ε) ε =
      (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
        ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)) := by
  set L := 2 * π - 2 * ε with hL
  have hL0 : 0 < L := by rw [hL]; linarith [width_le_pi hψ hεδ, hψ.lt, Real.pi_gt_three]
  rw [show detour G j ψ w₀ ε η = detourPath G j ψ w₀ ε η ∘ detourShift ε from rfl, image_comp,
    image_detourShift (width_le_pi hψ hεδ) hε]
  have htop : strand ε η 1 = (ε, 1 - η) := by rw [strand_of_one_le le_rfl, mul_one]
  apply Subset.antisymm
  · rintro _ ⟨τ, hτ, rfl⟩
    rw [detourPath]
    split_ifs with h0 h1
    · obtain ⟨hy, hx⟩ := (hg (strand ε η ((τ + ε) / ε)).1 (strand ε η ((τ + ε) / ε)).2).2
        ⟨_, ⟨div_nonneg (by linarith [hτ.1]) hε.le, (div_le_one hε).2 (by linarith)⟩, rfl⟩
      exact Or.inr (Or.inr ⟨_, hy, by simp only [← hx]⟩)
    · exact Or.inl ⟨_, ⟨by linarith [not_le.1 h0], by linarith⟩, rfl⟩
    · obtain ⟨hy, hx⟩ := (hg (strand ε η ((2 * π - ε - τ) / ε)).1
        (strand ε η ((2 * π - ε - τ) / ε)).2).2 ⟨_, ⟨div_nonneg (by linarith [hτ.2]) hε.le,
          (div_le_one hε).2 (by linarith [not_le.1 h1])⟩, rfl⟩
      exact Or.inr (Or.inl ⟨_, hy, by simp only [← hx]⟩)
  · rintro _ (⟨u, hu, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · rcases hu.1.eq_or_lt with rfl | hu'
      · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
        rw [detourPath, if_pos le_rfl, zero_add, div_self hε.ne', htop,
          rect_top hψ hη hηδ (by rw [abs_neg, abs_of_pos hε]; exact hεδ.le)]
        congr 2
        ring
      · refine ⟨u - w₀ - ε, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
        rw [detourPath, if_neg (by linarith), if_pos (by linarith [hu.2])]
        congr 2
        ring
    · obtain ⟨t, ht, he⟩ := (hg (g y) y).1 ⟨hy, rfl⟩
      refine ⟨2 * π - ε - ε * t, ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, ?_⟩
      have hte : (2 * π - ε - (2 * π - ε - ε * t)) / ε = t := by field_simp; ring
      rcases ht.2.eq_or_lt with rfl | ht'
      · rw [detourPath, if_neg (by linarith), if_pos (by linarith)]
        show _ = ψ (g y, y)
        rw [← he, htop, rect_top hψ hη hηδ (by rw [abs_of_pos hε]; exact hεδ.le),
          ← (hG.isBand j).periodic (w₀ - ε) η]
        congr 2
        ring
      · rw [detourPath, if_neg (by nlinarith), if_neg (by nlinarith), hte, he]
    · obtain ⟨t, ht, he⟩ := (hg (g y) y).1 ⟨hy, rfl⟩
      refine ⟨ε * t - ε, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩
      rw [detourPath, if_pos (by nlinarith [ht.2]),
        show (ε * t - ε + ε) / ε = t by field_simp; ring, he]

include hG hψ in
/-- The coordinate along the foot is injective. -/
theorem injOn_footCoord : InjOn (fun x => G s (u₀ + x, 0)) (Icc (-δ) δ) := by
  intro x hx y hy he
  have h := congrArg Prod.fst ((hG.isBand s).eq_of_abs_lt (p := (u₀ + x, 0)) (q := (u₀ + y, 0))
    (by norm_num) (by norm_num) he (abs_lt.2
      ⟨by linarith [hx.1, hy.2, hψ.lt, Real.pi_gt_three],
        by linarith [hx.2, hy.1, hψ.lt, Real.pi_gt_three]⟩))
  simpa using h

include hG hψ in
/-- The map on the foot. -/
theorem detourMap_foot {x : ℝ} (hx : x ∈ Ioo (-δ) δ) :
    detourMap G s j ψ u₀ w₀ δ ε η (G s (u₀ + x, 0)) = detour G j ψ w₀ ε η x := by
  rw [detourMap, if_pos ⟨x, hx, rfl⟩]
  exact congrArg _ (((injOn_footCoord hG hψ).mono Ioo_subset_Icc_self).leftInvOn_invFunOn hx)

include hG hψ hε hεδ in
/-- The map fixes the points outside the inner foot. -/
theorem detourMap_of_notMem {p : S} (hp : p ∉ (fun x => G s (u₀ + x, 0)) '' Ioo (-ε) ε) :
    detourMap G s j ψ u₀ w₀ δ ε η p = p := by
  by_cases hf : p ∈ footSet G s u₀ δ
  swap
  · rw [detourMap, if_neg hf]
  obtain ⟨x, hx, rfl⟩ := hf
  rw [detourMap_foot hG hψ hx, detour_eq_foot hψ hε hεδ (abs_le.2 ⟨hx.1.le, hx.2.le⟩)]
  by_contra h
  exact hp ⟨x, abs_lt.1 (not_le.1 h), rfl⟩

include hG hψ hε hεδ hη hηδ in
/-- The map is injective on a set that misses the detour space. -/
theorem injOn_detourMap {C : Set S} (hC : Disjoint C (detourSpace G j ψ δ η)) :
    InjOn (detourMap G s j ψ u₀ w₀ δ ε η) C := by
  have hcase : ∀ p ∈ C, (detourMap G s j ψ u₀ w₀ δ ε η p = p) ∨
      ∃ x ∈ Ioo (-ε) ε, p = G s (u₀ + x, 0) ∧
        detourMap G s j ψ u₀ w₀ δ ε η p = detour G j ψ w₀ ε η x := by
    intro p _
    by_cases h : p ∈ (fun x => G s (u₀ + x, 0)) '' Ioo (-ε) ε
    · obtain ⟨x, hx, rfl⟩ := h
      exact Or.inr ⟨x, hx, rfl, detourMap_foot hG hψ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    · exact Or.inl (detourMap_of_notMem hG hψ hε hεδ h)
  intro p hp q hq he
  rcases hcase p hp with h | ⟨x, hx, rfl, h⟩ <;> rcases hcase q hq with h' | ⟨y, hy, rfl, h'⟩ <;>
    rw [h, h'] at he
  · exact he
  · exact absurd (detour_mem hψ hε hεδ hηδ hy) (he ▸ disjoint_left.1 hC hp)
  · exact absurd (detour_mem hψ hε hεδ hηδ hx) (he ▸ disjoint_left.1 hC hq)
  · have hx' : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y ∈ Ioo (-δ) δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [(strictMono_detourShift (width_le_pi hψ hεδ) hε).injective
      (injOn_detourPath hG hψ hε hεδ hη hηδ (detourShift_mem hψ hε hεδ hx')
        (detourShift_mem hψ hε hεδ hy') he)]

include hG hψ hε hεδ hη hηδ in
/-- **Regular curves stay regular** under the map, when near the inner foot they run on the
circle `s`. -/
theorem regular_detourMap [T2Space S] {γ : ℝ → S} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ t) (hv : curveVelocity γ t ≠ 0)
    (hcore : γ t ∈ (fun x => G s (u₀ + x, 0)) '' Icc (-ε) ε →
      ∀ᶠ u in 𝓝 t, γ u ∈ range fun w => G s (w, 0)) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (detourMap G s j ψ u₀ w₀ δ ε η ∘ γ) t ∧
      curveVelocity (detourMap G s j ψ u₀ w₀ δ ε η ∘ γ) t ≠ 0 := by
  by_cases hin : γ t ∈ (fun x => G s (u₀ + x, 0)) '' Icc (-ε) ε
  swap
  · have hclosed : IsClosed ((fun x => G s (u₀ + x, 0)) '' Icc (-ε) ε) :=
      (isCompact_Icc.image ((hG.isBand s).contMDiff.continuous.comp
        ((continuous_const.add continuous_id).prodMk continuous_const))).isClosed
    have he : detourMap G s j ψ u₀ w₀ δ ε η ∘ γ =ᶠ[𝓝 t] γ := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hin)]
        with u hu
      exact detourMap_of_notMem hG hψ hε hεδ fun h => hu (image_mono Ioo_subset_Icc_self h)
    refine ⟨hγ.congr_of_eventuallyEq he, ?_⟩
    rw [curveVelocity, he.mfderiv_eq]
    exact hv
  obtain ⟨x, hx, hxt⟩ := id hin
  have hx' : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : |((u₀ + x, 0) : ℝ × ℝ).2| < 1 := by norm_num
  have hloc := (hG.isBand s).isLocalDiffeomorphAt (u₀ + x, 0) h1
  have hsrc : γ t ∈ hloc.localInverse.source := hxt ▸ hloc.localInverse_mem_source
  set Q : ℝ → ℝ × ℝ := hloc.localInverse ∘ γ with hQdef
  have hQ : ContDiffAt ℝ ∞ Q t := contMDiffAt_iff_contDiffAt.1
    ((hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp t hγ)
  have hQt : Q t = (u₀ + x, 0) := by
    show hloc.localInverse (γ t) = _
    rw [← hxt]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hev : γ =ᶠ[𝓝 t] G s ∘ Q := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with u hu
    exact (hloc.localInverse_right_inv hu).symm
  have hflat : ∀ᶠ u in 𝓝 t, (Q u).1 - u₀ ∈ Ioo (-δ) δ ∧ γ u = G s (u₀ + ((Q u).1 - u₀), 0) := by
    have hc : ContinuousAt Q t := hQ.continuousAt
    filter_upwards [hev, hcore hin,
      (continuous_fst.sub continuous_const).continuousAt.comp hc |>.preimage_mem_nhds
        (Ioo_mem_nhds (show -δ < (Q t).1 - u₀ by rw [hQt]; simp; exact hx'.1)
          (show (Q t).1 - u₀ < δ by rw [hQt]; simp; exact hx'.2)),
      (continuous_abs.comp continuous_snd).continuousAt.comp hc |>.preimage_mem_nhds
        (Iio_mem_nhds (show |(Q t).2| < 1 by rw [hQt]; norm_num))] with u h2 ⟨w, hw⟩ h3 h4
    refine ⟨h3, ?_⟩
    have h := ((hG.isBand s).injective (w, 0) (Q u) (by norm_num) h4 (hw.trans h2)).1
    rw [h2, add_sub_cancel]
    show G s (Q u) = G s ((Q u).1, 0)
    exact congrArg (G s) (Prod.ext rfl h.symm)
  set ξ : ℝ → ℝ := fun u => (Q u).1 - u₀ with hξ
  have hξs : ContDiffAt ℝ ∞ ξ t := hQ.fst.sub contDiffAt_const
  have hξt : ξ t = x := by simp [hξ, hQt]
  have hξd := (hξs.differentiableAt (by simp)).hasDerivAt
  have hξv : deriv ξ t ≠ 0 := by
    intro h0
    rw [h0] at hξd
    refine hv ?_
    rw [(hG.isBand s).curveVelocity_eq (q := fun u => (u₀ + ξ u, 0))
      ((hξd.const_add u₀).prodMk (hasDerivAt_const t (0 : ℝ))) (hflat.mono fun u hu => hu.2)]
    exact map_zero _
  have he : detourMap G s j ψ u₀ w₀ δ ε η ∘ γ =ᶠ[𝓝 t]
      fun u => detour G j ψ w₀ ε η (ξ u) := hflat.mono fun u hu => by
    show detourMap G s j ψ u₀ w₀ δ ε η (γ u) = _
    rw [hu.2]
    exact detourMap_foot hG hψ hu.1
  obtain ⟨hs', hv'⟩ := regular_detourPath hG hψ hε hεδ hη hηδ
    (detourShift_mem hψ hε hεδ hx')
  obtain ⟨v, hv1, hd⟩ := hasDerivAt_detourShift hε (width_le_pi hψ hεδ) x
  have hq : HasDerivAt (detourShift ε ∘ ξ) (v * deriv ξ t) t := (hξt ▸ hd).comp t hξd
  have hqt : (detourShift ε ∘ ξ) t = detourShift ε x := by rw [comp_apply, hξt]
  have hcs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (detourShift ε ∘ ξ) t :=
    contMDiffAt_iff_contDiffAt.2 ((contDiff_detourShift ε).contDiffAt.comp t hξs)
  refine ⟨((hqt ▸ hs').comp t hcs).congr_of_eventuallyEq he, ?_⟩
  rw [curveVelocity, he.mfderiv_eq]
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℂ)) t
    ((hqt ▸ hs').mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp)) (1 : ℝ)
  intro h0
  have h' := h.symm.trans h0
  rw [hq.hasFDerivAt.hasMFDerivAt.mfderiv, hqt] at h'
  have hlin : ∀ (T : ℝ →L[ℝ] ℂ) (a : ℝ), T (ContinuousLinearMap.toSpanSingleton ℝ a (1 : ℝ)) = 0 →
      a • T 1 = 0 := fun T a h => by
    rw [← map_smul]
    simpa using h
  exact hv' ((smul_eq_zero.1 (hlin _ _ h')).resolve_left (mul_ne_zero (by linarith) hξv))

end FloerTheory.BorderedUniqueness.Lower

end
