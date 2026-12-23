/-
The cap, the cup and the saddle from the time `0` to the time `1`.
-/
import Canon.Lemmas.Knot.Cobordism.SaddleConnected
import Canon.Lemmas.Links3.Knot.HandleParts

/-!
# The whole cap, cup and saddle

From the time `0` to the time `1` the cap and the cup are discs.  So is the part of the saddle over
the closed disc of radius `√199 / 16` of the plane, outside which the saddle is at rest: this part
is the band that a saddle move adds.

On the cap the distance of a point from the axis, multiplied by the time, increases from `0` to `1`.

On the band write `p` for the first coordinate, divided by its value on the ellipse, and `r` for a
coordinate of `[-1, 1]` in the place of the second one, so that `p² = 1 - g t * (1 - |r|)`.  Then
`u = (2 - t) p` and `v = (1 + t) r` are coordinates on the band, which becomes the region
`|v| ≤ min ((1 + 15 u²) / 8) (3 - |u|)` of the strip `|u| ≤ 2`.

## Main results

* `Knot.nonempty_homeomorph_wholeCap`, `Knot.nonempty_homeomorph_wholeCup`,
  `Knot.nonempty_homeomorph_wholeSaddle`: the three parts are homeomorphic to the closed unit disc.
-/

open Diagram Set

noncomputable section

namespace Knot

/-- A continuous bijection of a compact set onto a set in a Hausdorff space is a homeomorphism. -/
theorem nonempty_homeomorph_of_bijOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K : Set X} {B : Set Y} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    (hb : BijOn f K B) : Nonempty (K ≃ₜ B) := by
  have := isCompact_iff_compactSpace.1 hK
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hb.equiv f) (hf.mapsToRestrict hb.mapsTo)⟩

/-! ### The cap and the cup -/

/-- The profile of the cap is increasing. -/
theorem monotone_capProfile : Monotone capProfile := by
  intro s t h
  rcases le_or_gt s (3 / 5) with hs | hs
  · have h1 := Real.smoothTransition.monotone (show 20 * s - 11 ≤ 20 * t - 11 by linarith)
    have h2 := Real.smoothTransition.le_one (20 * t - 11)
    unfold capProfile
    nlinarith
  · rw [capProfile_of_ge hs.le, capProfile_of_ge (by linarith)]

/-- From the time `0` to the time `1` the cap is a disc. -/
theorem nonempty_homeomorph_wholeCap :
    Nonempty ({p ∈ capCarrier | p.2 ∈ Icc (0 : ℝ) 1 ∧ vertProj p.1 ∈ Metric.closedBall 0 2} ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hle : ∀ t ≤ (1 : ℝ), capProfile t ≤ 1 := fun t ht =>
    (monotone_capProfile ht).trans_eq (capProfile_of_ge (by norm_num))
  have hnorm : ∀ p ∈ capCarrier, ‖vertProj p.1‖ ^ 2 = capProfile p.2 := fun p hp =>
    (norm_vertProj_sq p.1).trans hp.2
  have hhalf : ∀ p ∈ capCarrier, 1 / 2 ≤ p.2 := fun p hp => by
    by_contra! h
    have := capProfile_neg h
    nlinarith [hnorm p hp, norm_nonneg (vertProj p.1)]
  have hproj : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => vertProj p.1 :=
    vertProjL.continuous.comp continuous_fst
  refine nonempty_homeomorph_of_bijOn (f := fun p => p.2 • vertProj p.1) ?_
    (continuous_snd.smul hproj).continuousOn ⟨?_, ?_, ?_⟩
  · refine isCompact_capCarrier_inter.of_isClosed_subset (isClosed_capCarrier.inter
      ((isClosed_Icc.preimage continuous_snd).inter (Metric.isClosed_closedBall.preimage hproj)))
      fun p hp => ⟨hp.1, hp.2.1⟩
  · intro p hp
    have h1 := hnorm p hp.1
    have h2 := hle p.2 hp.2.1.2
    have h3 := norm_nonneg (vertProj p.1)
    have h4 : ‖vertProj p.1‖ ≤ 1 := by nlinarith
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hp.2.1.1]
    nlinarith [hp.2.1.1, hp.2.1.2]
  · intro p hp p' hp' h
    have key : ∀ a ∈ capCarrier, ∀ b ∈ capCarrier, a.2 < b.2 → b.2 ≤ 1 →
        a.2 • vertProj a.1 ≠ b.2 • vertProj b.1 := fun a ha b hb hab hb1 h => by
      have h1 := congrArg (fun v => ‖v‖ ^ 2) h
      have ha2 := hhalf a ha
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm a ha, hnorm b hb] at h1
      have h2 := monotone_capProfile hab.le
      have h3 := capProfile_pos (ha2.trans_lt hab)
      have h4 : a.2 ^ 2 < b.2 ^ 2 := by nlinarith
      nlinarith [sq_nonneg a.2]
    have ht : p.2 = p'.2 := by
      rcases lt_trichotomy p.2 p'.2 with h1 | h1 | h1
      · exact absurd h (key p hp.1 p' hp'.1 h1 hp'.2.1.2)
      · exact h1
      · exact absurd h.symm (key p' hp'.1 p hp.1 h1 hp.2.1.2)
    have h0 := hhalf p hp.1
    have hv : vertProj p.1 = vertProj p'.1 := by
      simp only [← ht] at h
      exact smul_right_injective _ (show p.2 ≠ 0 by linarith) h
    refine Prod.ext (PiLp.ext fun i => ?_) ht
    fin_cases i
    · exact congrFun (congrArg WithLp.ofLp hv) 0
    · exact congrFun (congrArg WithLp.ofLp hv) 1
    · exact hp.1.1.trans hp'.1.1.symm
  · intro y hy
    have hy1 : ‖y‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 hy
      nlinarith [norm_nonneg y]
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      (f := fun t => t ^ 2 * capProfile t)
      ((continuous_id.pow 2).mul contDiff_capProfile.continuous).continuousOn
      (show ‖y‖ ^ 2 ∈ _ by
        rw [capProfile_of_le (by norm_num), capProfile_of_ge (by norm_num)]
        exact ⟨by norm_num [sq_nonneg], by linarith⟩)
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hx : vertProj !₂[t⁻¹ * y 0, t⁻¹ * y 1, 0] = t⁻¹ • y := by
      ext i
      fin_cases i <;> simp [vertProj]
    have hn : ‖t⁻¹ • y‖ ^ 2 = capProfile t := by
      rw [norm_smul, mul_pow, ← h, Real.norm_eq_abs, sq_abs, inv_pow,
        inv_mul_cancel_left₀ (pow_ne_zero 2 ht0)]
    refine ⟨(!₂[t⁻¹ * y 0, t⁻¹ * y 1, 0], t), ⟨⟨rfl, ?_⟩, ⟨by linarith [ht.1], ht.2⟩, ?_⟩, ?_⟩
    · rw [← norm_vertProj_sq, hx, hn]
    · rw [hx, mem_closedBall_zero_iff]
      nlinarith [hle t ht.2, norm_nonneg (t⁻¹ • y)]
    · show t • vertProj _ = y
      rw [hx, smul_inv_smul₀ ht0]

/-- From the time `0` to the time `1` the cup is a disc. -/
theorem nonempty_homeomorph_wholeCup :
    Nonempty ({p ∈ cupCobordism.carrier | p.2 ∈ Icc (0 : ℝ) 1 ∧
      vertProj p.1 ∈ Metric.closedBall 0 2} ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_wholeCap
  have h : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ, (p ∈ cupCobordism.carrier ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      vertProj p.1 ∈ Metric.closedBall 0 2) ↔ ((p.1, 1 - p.2) ∈ capCarrier ∧
        1 - p.2 ∈ Icc (0 : ℝ) 1 ∧ vertProj p.1 ∈ Metric.closedBall 0 2) := fun p => by
    refine and_congr (mem_image_capFlip_iff p.1 p.2) (and_congr_left' ?_)
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact ⟨(((Homeomorph.refl _).prodCongr (Homeomorph.subLeft (1 : ℝ))).subtype h).trans e⟩

/-! ### The saddle -/

/-- On the saddle the disc of radius `√199 / 16` is the part with `|x₁| ≤ 3 / 4`. -/
theorem vertProj_mem_closedBall_saddle_iff {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : (x, t) ∈ saddleCarrier) :
    vertProj x ∈ Metric.closedBall 0 (√199 / 16) ↔ |x 1| ≤ 3 / 4 := by
  have h2 := norm_vertProj_saddle h
  have h3 : vertProj x ∈ Metric.closedBall 0 (√199 / 16) ↔ ‖vertProj x‖ ^ 2 ≤ 199 / 256 := by
    rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg (vertProj x)),
      ← abs_of_nonneg (show 0 ≤ √199 / 16 by positivity), ← sq_le_sq, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h4 : |x 1| ≤ 3 / 4 ↔ x 1 ^ 2 ≤ 9 / 16 := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num), ← sq_le_sq]
    norm_num
  rw [h3, h4]
  rcases lt_or_ge (x 1 ^ 2) (9 / 16) with h5 | h5
  · exact iff_of_true (h2.1 h5).le h5.le
  · rw [h2.2 h5]
    constructor <;> intro h6 <;> linarith

/-- The half-height of the region of the plane that the band of the saddle becomes. -/
def saddleBandHeight (u : ℝ) : ℝ := min ((1 + 15 * u ^ 2) / 8) (3 - |u|)

/-- The half-height is positive over `[-2, 2]`. -/
theorem saddleBandHeight_pos {u : ℝ} (hu : |u| ≤ 2) : 0 < saddleBandHeight u :=
  lt_min (by positivity) (by linarith)

/-- On the band the second coordinate is at most the half-height over the first one. -/
theorem le_saddleBandHeight {t g p r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hg0 : 0 ≤ g) (hg : g ≤ 16 / 15)
    (hr0 : 0 ≤ r) (hr : r ≤ 1) (h : p ^ 2 = 1 - g * (1 - r)) :
    |(2 - t) * p| ≤ 2 ∧ (1 + t) * r ≤ saddleBandHeight ((2 - t) * p) := by
  have hgr : 0 ≤ g * (1 - r) := mul_nonneg hg0 (by linarith)
  have hp : |p| ≤ 1 := (sq_le_one_iff_abs_le_one p).1 (by linarith)
  have h2 : |(2 - t) * p| = (2 - t) * |p| := by
    rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
  refine ⟨?_, le_min ?_ ?_⟩
  · rw [h2]
    nlinarith [ht.1, ht.2, abs_nonneg p]
  · have h3 : p ^ 2 ≤ ((2 - t) * p) ^ 2 := by
      rw [mul_pow]
      nlinarith [ht.1, ht.2, sq_nonneg p, mul_nonneg (sq_nonneg p) (sq_nonneg (1 - t)),
        mul_nonneg (sq_nonneg p) (sub_nonneg.2 ht.2)]
    have h4 : g * (1 - r) ≤ 16 / 15 * (1 - r) := mul_le_mul_of_nonneg_right hg (by linarith)
    have h5 : (1 + t) * r ≤ 2 * r := mul_le_mul_of_nonneg_right (by linarith [ht.2]) hr0
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [h2]
    nlinarith [ht.1, ht.2, abs_nonneg p]

/-- Of two points of the band with the same coordinates the second one is not later. -/
theorem not_lt_of_saddleBand {t t' p p' r r' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ 1) (hr' : |r'| ≤ 1)
    (h : p ^ 2 = 1 - 16 / 15 * saddleTime t * (1 - |r|))
    (h' : p' ^ 2 = 1 - 16 / 15 * saddleTime t' * (1 - |r'|))
    (hu : (2 - t) * p = (2 - t') * p') (hv : (1 + t) * r = (1 + t') * r') : ¬ t < t' := by
  intro hlt
  have hσ := monotone_saddleTime hlt.le
  have hσ0 := saddleTime_nonneg t
  have hp : ((2 - t) * p) ^ 2 = ((2 - t') * p') ^ 2 := by rw [hu]
  have hr2 : (1 + t) * |r| = (1 + t') * |r'| := by
    have := congrArg abs hv
    rwa [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 + t by linarith [ht.1]),
      abs_of_nonneg (show 0 ≤ 1 + t' by linarith [ht'.1])] at this
  have hr3 : |r'| ≤ |r| := by nlinarith [abs_nonneg r', abs_nonneg r, ht.1]
  -- the first coordinates vanish
  have h1 : p' ^ 2 ≤ p ^ 2 := by
    rw [h, h']
    have : saddleTime t * (1 - |r|) ≤ saddleTime t' * (1 - |r'|) :=
      mul_le_mul hσ (by linarith) (by linarith) (hσ0.trans hσ)
    linarith
  have h2 : p ^ 2 = 0 := by
    have h3 : (2 - t') ^ 2 < (2 - t) ^ 2 := by nlinarith [ht'.2]
    rw [mul_pow, mul_pow] at hp
    by_contra hne
    have h4 : 0 < p ^ 2 := lt_of_le_of_ne (sq_nonneg p) (Ne.symm hne)
    nlinarith [sq_nonneg (2 - t')]
  have h3 : p' ^ 2 = 0 := le_antisymm (h1.trans_eq h2) (sq_nonneg p')
  -- so do the second ones, and both times are the critical one
  rw [h2] at h
  rw [h3] at h'
  have hσ1 : 0 < saddleTime t := by
    refine lt_of_le_of_ne hσ0 fun h4 => ?_
    rw [← h4] at h
    linarith
  have h4 : |r| = |r'| := by
    refine le_antisymm ?_ hr3
    by_contra! h5
    nlinarith
  have h5 : |r| = 0 := by
    rw [← h4] at hr2
    nlinarith [abs_nonneg r]
  rw [h5] at h
  rw [← h4, h5] at h'
  have h6 := saddleTime_eq_iff.1 (show saddleTime t = 15 / 16 by linarith)
  have h7 := saddleTime_eq_iff.1 (show saddleTime t' = 15 / 16 by linarith)
  linarith

/-- Every point of the region comes from a point of the band. -/
theorem exists_saddleBand_time {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ saddleBandHeight u) :
    ∃ t ∈ Icc (0 : ℝ) 1, |v| ≤ 1 + t ∧
      (u / (2 - t)) ^ 2 = 1 - 16 / 15 * saddleTime t * (1 - |v| / (1 + t)) := by
  have hv1 := hv.trans (min_le_left _ _)
  have hv2 := hv.trans (min_le_right _ _)
  let H : ℝ → ℝ := fun t =>
    u ^ 2 - (2 - t) ^ 2 + (2 - t) ^ 2 * (16 / 15 * saddleTime t * max 0 (1 - |v| / (1 + t)))
  have hσ : Continuous saddleTime := contDiff_saddleTime.continuous
  have hH : ContinuousOn H (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => |v| / (1 + t)) (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun t ht => by linarith [ht.1]
    have h2 : ContinuousOn (fun t : ℝ => max 0 (1 - |v| / (1 + t))) (Icc 0 1) :=
      continuousOn_const.sup (continuousOn_const.sub h1)
    have h3 : ContinuousOn (fun t : ℝ => 16 / 15 * saddleTime t) (Icc 0 1) :=
      (continuous_const.mul hσ).continuousOn
    exact ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop) (h3.mul h2))
  have hH0 : H 0 ≤ 0 := by
    show u ^ 2 - (2 - 0) ^ 2 + (2 - 0) ^ 2 * (16 / 15 * saddleTime 0 * _) ≤ 0
    rw [saddleTime_of_le (by norm_num)]
    nlinarith [abs_nonneg u, sq_abs u]
  obtain ⟨t₁, ht₁, hH1⟩ : ∃ t ∈ Icc (0 : ℝ) 1, 0 ≤ H t := by
    rcases le_total |u| 1 with h | h
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      show 0 ≤ u ^ 2 - (2 - 1) ^ 2 + (2 - 1) ^ 2 * (16 / 15 * saddleTime 1 * _)
      rw [saddleTime_of_ge (by norm_num)]
      have := le_max_right 0 (1 - |v| / (1 + 1))
      linarith
    · refine ⟨2 - |u|, ⟨by linarith, by linarith⟩, ?_⟩
      show 0 ≤ u ^ 2 - (2 - (2 - |u|)) ^ 2 + _
      have h1 : u ^ 2 - (2 - (2 - |u|)) ^ 2 = 0 := by rw [sub_sub_cancel, sq_abs, sub_self]
      rw [h1, zero_add]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (saddleTime_nonneg _))
        (le_max_left _ _))
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc ht₁.1
    (hH.mono (Icc_subset_Icc le_rfl ht₁.2)) (show (0 : ℝ) ∈ _ from ⟨hH0, hH1⟩)
  have ht1 : t ≤ 1 := ht.2.trans ht₁.2
  have h2t : 0 < 2 - t := by linarith
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have h0 : u ^ 2 - (2 - t) ^ 2 +
      (2 - t) ^ 2 * (16 / 15 * saddleTime t * max 0 (1 - |v| / (1 + t))) = 0 := h0
  have hvt : |v| ≤ 1 + t := by
    by_contra! h
    have h1 : 1 < |v| / (1 + t) := (one_lt_div h1t).2 h
    rw [max_eq_left (by linarith), mul_zero, mul_zero, add_zero, sub_eq_zero] at h0
    have h2 : |u| = 2 - t := by rw [← abs_of_pos h2t]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h0
    linarith
  refine ⟨t, ⟨ht.1, ht1⟩, hvt, ?_⟩
  rw [max_eq_right (sub_nonneg.2 ((div_le_one h1t).2 hvt))] at h0
  rw [div_pow, div_eq_iff (pow_ne_zero 2 h2t.ne')]
  linarith

/-- From the time `0` to the time `1` the saddle is a disc over the closed disc of radius
`√199 / 16`. -/
theorem nonempty_homeomorph_wholeSaddle :
    Nonempty ({p ∈ saddleCarrier | p.2 ∈ Icc (0 : ℝ) 1 ∧
      vertProj p.1 ∈ Metric.closedBall 0 (√199 / 16)} ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨r, hr, hinj, hsurj, habs⟩ := exists_saddle_coordinate
  set K : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | p ∈ saddleCarrier ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
    vertProj p.1 ∈ Metric.closedBall 0 (√199 / 16)} with hK
  have hsq : ∀ q : ℝ, |q| ≤ 3 / 4 → q ^ 2 ≤ 9 / 16 := fun q hq => by
    rw [← sq_abs]
    nlinarith [abs_nonneg q]
  -- the two coordinates of the band
  let m : ℝ → ℝ := fun q => √((4 - q ^ 2) / 16)
  have hm : ∀ q, |q| ≤ 3 / 4 → 0 < m q := fun q hq => Real.sqrt_pos.2 (by linarith [hsq q hq])
  have hm2 : ∀ q, |q| ≤ 3 / 4 → m q ^ 2 = (4 - q ^ 2) / 16 := fun q hq =>
    Real.sq_sqrt (by linarith [hsq q hq])
  have hrle : ∀ q, |q| ≤ 3 / 4 → |r q| ≤ 1 := fun q hq => by
    rw [habs q (hsq q hq)]
    have := mul_nonneg (saddleBump_nonneg q) (show 0 ≤ 1 - q ^ 2 by linarith [hsq q hq])
    linarith
  have heq : ∀ a q t : ℝ, |q| ≤ 3 / 4 → (a ^ 2 = saddleProfile q t ↔
      (a / m q) ^ 2 = 1 - 16 / 15 * saddleTime t * (1 - |r q|)) := fun a q t hq => by
    have h1 : (4 - q ^ 2) / 16 ≠ 0 := (show 0 < (4 - q ^ 2) / 16 by linarith [hsq q hq]).ne'
    rw [div_pow, hm2 q hq, div_eq_iff h1, habs q (hsq q hq), saddleProfile]
    constructor <;> intro h <;> rw [h] <;> ring
  have hmem : ∀ p ∈ K, |p.1 1| ≤ 3 / 4 := fun p hp =>
    (vertProj_mem_closedBall_saddle_iff hp.1).1 hp.2.2
  have hp2 : ∀ p ∈ K, (p.1 0 / m (p.1 1)) ^ 2 =
      1 - 16 / 15 * saddleTime p.2 * (1 - |r (p.1 1)|) := fun p hp =>
    (heq _ _ _ (hmem p hp)).1 hp.1.2
  let u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p => (2 - p.2) * (p.1 0 / m (p.1 1))
  let v : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p => (1 + p.2) * r (p.1 1)
  have huv : ∀ p ∈ K, |u p| ≤ 2 ∧ |v p| ≤ saddleBandHeight (u p) := fun p hp => by
    have h1 := le_saddleBandHeight hp.2.1 (mul_nonneg (by norm_num) (saddleTime_nonneg p.2))
      (by linarith [saddleTime_le_one p.2]) (abs_nonneg _) (hrle _ (hmem p hp)) (hp2 p hp)
    refine ⟨h1.1, ?_⟩
    rw [abs_mul, abs_of_nonneg (by linarith [hp.2.1.1])]
    exact h1.2
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
  have hu : ContinuousOn u K := by
    have h1 : Continuous m := by fun_prop
    exact (continuous_const.sub continuous_snd).continuousOn.mul
      (hc0.continuousOn.div (h1.comp hc1).continuousOn fun p hp => (hm _ (hmem p hp)).ne')
  have hv : Continuous v := (continuous_const.add continuous_snd).mul (hr.comp hc1)
  have hB : Continuous saddleBandHeight := by
    unfold saddleBandHeight
    fun_prop
  have hbij : BijOn (fun p => (u p / 2, v p / saddleBandHeight (u p))) K
      (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) := by
    refine ⟨fun p hp => ?_, fun p hp p' hp' h => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := huv p hp
      refine ⟨abs_le.1 ?_, abs_le.1 ?_⟩
      · rw [abs_div, abs_two]
        linarith
      · rw [abs_div, abs_of_pos (saddleBandHeight_pos h1), div_le_one (saddleBandHeight_pos h1)]
        exact h2
    · have h1 : u p = u p' := by
        have := congrArg Prod.fst h
        simp only at this
        linarith
      have h2 : v p = v p' := by
        have := congrArg Prod.snd h
        simp only [h1] at this
        exact (div_left_inj' (saddleBandHeight_pos (huv p' hp').1).ne').1 this
      have h3 : p.2 = p'.2 := by
        rcases lt_trichotomy p.2 p'.2 with h3 | h3 | h3
        · exact absurd h3 (not_lt_of_saddleBand hp.2.1 hp'.2.1 (hrle _ (hmem p hp))
            (hrle _ (hmem p' hp')) (hp2 p hp) (hp2 p' hp') h1 h2)
        · exact h3
        · exact absurd h3 (not_lt_of_saddleBand hp'.2.1 hp.2.1 (hrle _ (hmem p' hp'))
            (hrle _ (hmem p hp)) (hp2 p' hp') (hp2 p hp) h1.symm h2.symm)
      have h4 : p.1 1 = p'.1 1 := by
        refine hinj (abs_le.1 (hmem p hp)) (abs_le.1 (hmem p' hp')) ?_
        have h5 : (1 + p.2) * r (p.1 1) = (1 + p'.2) * r (p'.1 1) := h2
        rw [← h3] at h5
        exact mul_left_cancel₀ (by linarith [hp.2.1.1]) h5
      have h5 : p.1 0 = p'.1 0 := by
        have h6 : (2 - p.2) * (p.1 0 / m (p.1 1)) = (2 - p'.2) * (p'.1 0 / m (p'.1 1)) := h1
        rw [← h3, ← h4] at h6
        exact (div_left_inj' (hm _ (hmem p hp)).ne').1
          (mul_left_cancel₀ (by linarith [hp.2.1.2]) h6)
      refine Prod.ext (PiLp.ext fun i => ?_) h3
      fin_cases i
      · exact h5
      · exact h4
      · exact hp.1.1.trans hp'.1.1.symm
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      have ha2 : |2 * a| ≤ 2 := by
        rw [abs_mul, abs_two]
        linarith [abs_le.2 ha]
      have hpos := saddleBandHeight_pos ha2
      obtain ⟨t, ht, hbt, h⟩ := exists_saddleBand_time (v := b * saddleBandHeight (2 * a)) ha2 (by
        rw [abs_mul, abs_of_pos hpos]
        exact mul_le_of_le_one_left hpos.le (abs_le.2 hb))
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have h2t : 0 < 2 - t := by linarith [ht.2]
      have hdiv : |b * saddleBandHeight (2 * a) / (1 + t)| =
          |b * saddleBandHeight (2 * a)| / (1 + t) := by
        rw [abs_div, abs_of_pos h1t]
      obtain ⟨q, hq, hqr⟩ := hsurj (abs_le.1 (hdiv.trans_le ((div_le_one h1t).2 hbt)))
      have hq1 : |q| ≤ 3 / 4 := abs_le.2 hq
      have hcan : 2 * a / (2 - t) * m q / m q = 2 * a / (2 - t) :=
        mul_div_cancel_right₀ _ (hm q hq1).ne'
      have hS : (!₂[2 * a / (2 - t) * m q, q, 0], t) ∈ saddleCarrier := by
        refine ⟨rfl, (heq _ q t hq1).2 ?_⟩
        show (2 * a / (2 - t) * m q / m q) ^ 2 = _
        rw [hcan, hqr, hdiv]
        exact h
      refine ⟨_, ⟨hS, ht, (vertProj_mem_closedBall_saddle_iff hS).2 hq1⟩, ?_⟩
      have hu1 : u (!₂[2 * a / (2 - t) * m q, q, 0], t) = 2 * a := by
        show (2 - t) * (2 * a / (2 - t) * m q / m q) = 2 * a
        rw [hcan, mul_div_cancel₀ _ h2t.ne']
      have hv1 : v (!₂[2 * a / (2 - t) * m q, q, 0], t) = b * saddleBandHeight (2 * a) := by
        show (1 + t) * r q = _
        rw [hqr, mul_div_cancel₀ _ h1t.ne']
      beta_reduce
      rw [hu1, hv1, mul_div_cancel_right₀ _ hpos.ne', mul_div_cancel_left₀ _ two_ne_zero]
  have hproj : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => vertProj p.1 :=
    vertProjL.continuous.comp continuous_fst
  obtain ⟨e⟩ := nonempty_homeomorph_of_bijOn (isCompact_saddleCarrier_inter.of_isClosed_subset
    (isClosed_saddleCarrier.inter ((isClosed_Icc.preimage continuous_snd).inter
      (Metric.isClosed_closedBall.preimage hproj))) fun p hp => ⟨hp.1, hp.2.1⟩)
    ((hu.div_const 2).prodMk (hv.continuousOn.div (hB.comp_continuousOn hu) fun p hp =>
      (saddleBandHeight_pos (huv p hp).1).ne')) hbij
  obtain ⟨f, -⟩ := Convex.exists_homeomorph_of_finrank_eq
    (show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)
    ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)) (isCompact_Icc.prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_Icc]
      exact (nonempty_Ioo.2 (by norm_num)).prod (nonempty_Ioo.2 (by norm_num)))
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (isCompact_closedBall _ _)
    (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, Metric.mem_ball_self one_pos⟩)
  exact ⟨e.trans f⟩

end Knot
