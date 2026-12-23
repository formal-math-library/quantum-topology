/-
The pushed arcs of the picture of the diagonal piece.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Charts
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Pushed arcs of the picture

In the coordinates along a curve the arc between two neighbouring points is an interval of the
axis.  Pushed to a small height, with its ends moved inwards in proportion to the height, it lies
in the corners of the two charts next to the interval and meets no curve.

## Main results

* `FloerTheory.BorderedUniqueness.exists_pictureArc`: the pushed arcs.
-/

open Set Metric BorderedFloer BorderedFloer.CurvePairing FloerTheory.DiagonalPiece HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

theorem negI_pow_add : ∀ j l : ZMod 4,
    (-Complex.I) ^ (j + l).val = (-Complex.I) ^ j.val * (-Complex.I) ^ l.val := by
  intro j l
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod]
  simp [pow_succ]

theorem mul_negI_pow_mul_I_pow (z : ℂ) (j : ZMod 4) :
    z * (-Complex.I) ^ j.val * Complex.I ^ j.val = z := by
  rw [mul_assoc, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, mul_one]

theorem norm_mul_negI_pow (z : ℂ) (j : ZMod 4) : ‖z * (-Complex.I) ^ j.val‖ = ‖z‖ := by
  simp

/-- A point of the chart on the forward half of a curve is on the ray of that end. -/
theorem exists_eq_mul_I_pow {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (j : ZMod 4)
    (hre : 0 < (z * (-Complex.I) ^ j.val).re) (him : (z * (-Complex.I) ^ j.val).im = 0) :
    ∃ r ∈ Ioo (0 : ℝ) 1, z = r * Complex.I ^ j.val := by
  refine ⟨(z * (-Complex.I) ^ j.val).re, ⟨hre, ?_⟩, ?_⟩
  · refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_mul_negI_pow]
    simpa using hz
  · rw [show (((z * (-Complex.I) ^ j.val).re : ℝ) : ℂ) = z * (-Complex.I) ^ j.val from
      Complex.ext rfl (by simp [him]), mul_negI_pow_mul_I_pow]

theorem mem_sector_add {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (j l : ZMod 4)
    (hre : 0 < (z * (-Complex.I) ^ j.val * (-Complex.I) ^ l.val).re)
    (him : 0 < (z * (-Complex.I) ^ j.val * (-Complex.I) ^ l.val).im) : z ∈ sector (j + l) := by
  refine ⟨by simpa using hz, ?_, ?_⟩ <;> rwa [negI_pow_add, ← mul_assoc]

/-- No curve runs through a corner. -/
theorem chartMap_notMem_pictureCurves {P : PicturePoint} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (j : ZMod 4) (hre : (z * (-Complex.I) ^ j.val).re ≠ 0)
    (him : (z * (-Complex.I) ^ j.val).im ≠ 0) : chartMap P z ∉ pictureCurves := by
  simp only [pictureCurves, mem_iUnion, not_exists]
  intro κ hκ
  obtain ⟨-, h⟩ | ⟨-, h⟩ := (chartMap_mem_curveLine_iff hz κ).1 hκ <;>
  · obtain ⟨n, hn⟩ := j
    interval_cases n <;> simp_all [ZMod.val, pow_succ]

theorem abs_curveSide (κ : Fin 4) : |curveSide κ| = 1 := by
  unfold curveSide
  split_ifs <;> simp

theorem curveSide_mul_self (κ : Fin 4) : curveSide κ * curveSide κ = 1 := by
  unfold curveSide
  split_ifs <;> simp

theorem pointEdge_forward : ∀ (P : PicturePoint) (b : Bool),
    let t := pointEdge P (forwardEnd P b)
    ∃ b', curveOf t.1 b' = curveOf P b ∧ t.2 = forwardEnd t.1 b' + 2 ∧
      0 < Int.fract (pointParam t.1 b' - pointParam P b) ∧
      ∀ Q b'', curveOf Q b'' = curveOf P b → pointParam Q b'' ≠ pointParam P b →
        Int.fract (pointParam t.1 b' - pointParam P b) ≤
          Int.fract (pointParam Q b'' - pointParam P b) := by
  decide +kernel

theorem exists_forwardEnd : ∀ (P : PicturePoint) (k : ZMod 4), ∃ b,
    k = forwardEnd P b ∨ (k = forwardEnd P b + 2 ∧
      ∃ b', (pointEdge P k).2 = forwardEnd (pointEdge P k).1 b' ∧
        pointEdge (pointEdge P k).1 (forwardEnd (pointEdge P k).1 b') = (P, k)) := by
  decide +kernel

/-- The parameter of a point of a curve is that of the point of the picture there. -/
theorem exists_param_of_isTranslate {κ : Fin 4} {t : ℝ} {Q : PicturePoint}
    (h : IsTranslate (curveCoord κ (t, 0)) (chartMap Q 0)) :
    ∃ b, curveOf Q b = κ ∧ ∃ n : ℤ, t = (pointParam Q b : ℝ) + n := by
  have hmem := (h.mem_curveLine_iff κ).1 (curveCoord_mem_curveLine κ t)
  obtain ⟨b, hb⟩ : ∃ b, curveOf Q b = κ := by
    rcases (chartMap_mem_curveLine_iff (by simp) κ).1 hmem with ⟨e, -⟩ | ⟨e, -⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  refine ⟨b, hb, ?_⟩
  obtain ⟨B, -, hB⟩ := exists_curveCoord_chartMap Q b
  obtain ⟨z, hz, hz', hre, him⟩ := hB 0 0 (by simp) (by simp)
  have hz0 : z = 0 := by
    rw [← mul_negI_pow_mul_I_pow z (forwardEnd Q b)]
    have : z * (-Complex.I) ^ (forwardEnd Q b).val = 0 :=
      Complex.ext (by simpa using hre) (by simpa using him)
    rw [this, zero_mul]
  rw [hz0, hb, add_zero] at hz'
  obtain ⟨i, j, e⟩ := (h.trans hz'.symm).curveCoord_symm κ
  simp only [Homeomorph.symm_apply_apply] at e
  exact ⟨i, congrArg Prod.fst e⟩

/-- The inner points of the interval from a point to the next on its curve are on no other
curve and are no points of the picture. -/
theorem interval_free {P : PicturePoint} {b : Bool} {D : ℚ}
    (hmin : ∀ Q b'', curveOf Q b'' = curveOf P b → pointParam Q b'' ≠ pointParam P b →
      D ≤ Int.fract (pointParam Q b'' - pointParam P b)) (hD : D ≤ 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) D) :
    (∀ Q, ¬IsTranslate (curveCoord (curveOf P b) ((pointParam P b : ℝ) + t, 0)) (chartMap Q 0)) ∧
      ∀ κ', κ' ≠ curveOf P b →
        curveCoord (curveOf P b) ((pointParam P b : ℝ) + t, 0) ∉ curveLine κ' := by
  have hfree : ∀ Q, ¬IsTranslate (curveCoord (curveOf P b) ((pointParam P b : ℝ) + t, 0))
      (chartMap Q 0) := fun Q h => by
    obtain ⟨b', hb', n, hn⟩ := exists_param_of_isTranslate h
    have ht' : Int.fract ((pointParam Q b' - pointParam P b : ℚ) : ℝ) = t := by
      rw [Int.fract_eq_iff]
      refine ⟨ht.1.le, ht.2.trans_le (by exact_mod_cast hD), -n, ?_⟩
      push_cast
      linarith
    rw [← Rat.cast_fract] at ht'
    rcases eq_or_ne (pointParam Q b') (pointParam P b) with e | e
    · rw [e, sub_self, Int.fract_zero, Rat.cast_zero] at ht'
      exact ht.1.ne ht'
    · have : (D : ℝ) ≤ (Int.fract (pointParam Q b' - pointParam P b) : ℚ) := by
        exact_mod_cast hmin Q b' hb' e
      linarith [ht.2]
  exact ⟨hfree, fun κ' hκ' h => by
    obtain ⟨Q, hQ, -⟩ := isTranslate_of_mem_two (curveCoord_mem_curveLine _ _) h hκ'.symm
    exact hfree Q hQ⟩

theorem isClosed_curveLine (κ : Fin 4) : IsClosed (curveLine κ) := by
  have h : IsClosed (range (fun n : ℤ => (n : ℝ))) :=
    Int.isClosedEmbedding_coe_real.isClosed_range
  convert h.preimage (continuous_snd.comp (curveCoord κ).symm.continuous) using 1
  ext x
  simp [curveLine, eq_comm]

theorem isTranslate_curveCoord_sub {κ : Fin 4} {t : ℝ} (u : ℝ) (n : ℤ) (h : t = u + n)
    (y : ℝ) : IsTranslate (curveCoord κ (t, y)) (curveCoord κ (u, y)) :=
  IsTranslate.curveCoord ⟨n, 0, by simp [h]⟩ κ

theorem pointScale_mem (P : PicturePoint) : pointScale P ∈ Ioc (0 : ℝ) 1 := by
  unfold pointScale
  split_ifs <;> norm_num

/-- Beside a point along a curve, outside a narrow double cone, the chart knows the side. -/
theorem exists_chart_beside (P : PicturePoint) (b : Bool) :
    ∃ B > (0 : ℝ), ∀ d y : ℝ, |d| ≤ 1 / 100000000 → |y| ≤ 1 / 100000000 →
      ∃ z ∈ ball (0 : ℂ) 1,
        IsTranslate (curveCoord (curveOf P b) ((pointParam P b : ℝ) + d, y)) (chartMap P z) ∧
          (d = 0 → y = 0 → z = 0) ∧
          (4000000 * |y| ≤ d → 0 < d → 0 < (z * (-Complex.I) ^ (forwardEnd P b).val).re) ∧
          (4000000 * |y| ≤ -d → d < 0 → (z * (-Complex.I) ^ (forwardEnd P b).val).re < 0) ∧
          (z * (-Complex.I) ^ (forwardEnd P b).val).im = curveSide (curveOf P b) * (B * y) := by
  obtain ⟨B, hB0, hB⟩ := exists_curveCoord_chartMap P b
  refine ⟨B, hB0, fun d y hd hy => ?_⟩
  obtain ⟨z, hz, hz', hre, him⟩ := hB d y hd hy
  obtain ⟨hs0, hs1⟩ := pointScale_mem P
  obtain ⟨h1, h2⟩ := abs_le.1 hre
  have hy0 := abs_nonneg y
  refine ⟨z, hz, hz', fun e e' => ?_, fun e e' => ?_, fun e e' => ?_, him⟩
  · rw [← mul_negI_pow_mul_I_pow z (forwardEnd P b),
      show z * (-Complex.I) ^ (forwardEnd P b).val = 0 from
        Complex.ext (by simpa [e, e'] using hre) (by simpa [e'] using him), zero_mul]
  · have h3 : d ≤ d / pointScale P := le_div_self e'.le hs0 hs1
    linarith
  · have h3 : -d ≤ -d / pointScale P := le_div_self (by linarith) hs0 hs1
    rw [neg_div] at h3
    linarith

/-- Beside a point, in the double cone along one of its curves, there is no curve. -/
theorem notMem_pictureCurves_beside (P : PicturePoint) (b : Bool) {d y : ℝ}
    (hd : |d| ≤ 1 / 100000000) (hdy : 4000000 * |y| ≤ |d|) (hy : y ≠ 0) :
    curveCoord (curveOf P b) ((pointParam P b : ℝ) + d, y) ∉ pictureCurves := by
  obtain ⟨B, hB0, hB⟩ := exists_chart_beside P b
  have hy0 := abs_pos.2 hy
  obtain ⟨z, hz, hz', -, hpos, hneg, him⟩ := hB d y hd (by linarith)
  have him0 : (z * (-Complex.I) ^ (forwardEnd P b).val).im ≠ 0 := by
    rw [him]
    exact mul_ne_zero (abs_pos.1 (by rw [abs_curveSide]; norm_num)) (mul_ne_zero hB0.ne' hy)
  have hre0 : (z * (-Complex.I) ^ (forwardEnd P b).val).re ≠ 0 := by
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h] at hdy
      exact (hpos hdy (by linarith)).ne'
    · rw [abs_of_nonpos h] at hdy
      exact (hneg hdy (by linarith)).ne
  intro hmem
  obtain ⟨κ, hκ⟩ := mem_iUnion.1 hmem
  exact chartMap_notMem_pictureCurves hz _ hre0 him0
    (mem_iUnion.2 ⟨κ, (hz'.mem_curveLine_iff κ).1 hκ⟩)

/-- A thin strip along the middle of an interval between neighbours meets no curve off the axis. -/
theorem exists_strip {P : PicturePoint} {b : Bool} {D : ℚ}
    (hmin : ∀ Q b'', curveOf Q b'' = curveOf P b → pointParam Q b'' ≠ pointParam P b →
      D ≤ Int.fract (pointParam Q b'' - pointParam P b)) (hD : D ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ d ∈ Icc ρ (D - ρ), ∀ y : ℝ, y ≠ 0 → |y| < η →
      curveCoord (curveOf P b) ((pointParam P b : ℝ) + d, y) ∉ pictureCurves := by
  set κ := curveOf P b with hκ
  set a : ℝ := (pointParam P b : ℝ)
  let U : Set (ℝ × ℝ) := {x | ∀ κ', κ' ≠ κ → curveCoord κ x ∉ curveLine κ'}
  have hU : IsOpen U := by
    have : U = ⋂ κ' ∈ {κ' : Fin 4 | κ' ≠ κ}, (curveCoord κ) ⁻¹' (curveLine κ')ᶜ := by
      ext x
      simp [U]
    rw [this]
    exact (Set.toFinite _).isOpen_biInter fun κ' _ =>
      (isClosed_curveLine κ').isOpen_compl.preimage (curveCoord κ).continuous
  obtain ⟨η, hη, hsub⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hU
    (show Icc (a + ρ) (a + D - ρ) ×ˢ {(0 : ℝ)} ⊆ U by
      rintro ⟨x, y⟩ ⟨hx, hy : y = 0⟩ κ' hκ'
      subst hy
      have hi := (interval_free hmin hD (t := x - a)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩).2 κ' hκ'
      rwa [← hκ, add_sub_cancel] at hi)
  refine ⟨min η 1, lt_min hη one_pos, fun d hd y hy hy' hmem => ?_⟩
  obtain ⟨κ', hκ'⟩ := mem_iUnion.1 hmem
  rcases eq_or_ne κ' κ with rfl | hne
  · obtain ⟨n, hn⟩ := hκ'
    rw [Homeomorph.symm_apply_apply] at hn
    have hn' : y = n := hn
    have hlt : |(n : ℝ)| < 1 := by
      rw [← hn']
      exact hy'.trans_le (min_le_right _ _)
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hlt : |n| < 1), Int.cast_zero] at hn'
    exact hy hn'
  · refine hsub (mem_thickening_iff.2
      ⟨(a + d, 0), ⟨⟨by linarith [hd.1], by linarith [hd.2]⟩, rfl⟩, ?_⟩) κ' hne hκ'
    simpa [Prod.dist_eq, Real.dist_eq] using hy'.trans_le (min_le_left _ _)

/-- The corner at the start of a pushed arc. -/
theorem mem_sector_start {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (j : ZMod 4) {ε c : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hre : 0 < (z * (-Complex.I) ^ j.val).re)
    (him : (z * (-Complex.I) ^ j.val).im = ε * c) (hc : 0 < c) :
    z ∈ sector (j + if ε = 1 then 0 else -1) := by
  refine mem_sector_add hz _ _ ?_ ?_
  all_goals
    generalize z * (-Complex.I) ^ j.val = w at hre him ⊢
    rcases hε with rfl | rfl
    · simp [him, hre, hc]
    · rw [if_neg (by norm_num), show (-1 : ZMod 4).val = 3 from rfl]
      simp [pow_succ, him, hre, hc]

/-- The corner at the end of a pushed arc. -/
theorem mem_sector_stop {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (j : ZMod 4) {ε c : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hre : (z * (-Complex.I) ^ j.val).re < 0)
    (him : (z * (-Complex.I) ^ j.val).im = ε * c) (hc : 0 < c) :
    z ∈ sector (j + if ε = 1 then 1 else 2) := by
  refine mem_sector_add hz _ _ ?_ ?_
  all_goals
    generalize z * (-Complex.I) ^ j.val = w at hre him ⊢
    rcases hε with rfl | rfl
    · rw [if_pos rfl, show (1 : ZMod 4).val = 1 from rfl]
      simp [him, hre, hc]
    · rw [if_neg (by norm_num), show (2 : ZMod 4).val = 2 from rfl]
      simp [him, hre, hc]

/-- **The arc from a point forwards along a curve, pushed to either side.** -/
theorem exists_forwardArc (P : PicturePoint) (b : Bool) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ (b' : Bool) (h : ℝ → ℝ → ℝ × ℝ),
      let Q := (pointEdge P (forwardEnd P b)).1
      (pointEdge P (forwardEnd P b)).2 = forwardEnd Q b' + 2 ∧
      Continuous (Function.uncurry h) ∧
      IsTranslate (h 0 0) (chartMap P 0) ∧ IsTranslate (h 1 0) (chartMap Q 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        h t 0 ∈ pictureCurves ∧ ∀ R, ¬IsTranslate (h t 0) (chartMap R 0)) ∧
      (∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ∃ r ∈ Ioo (0 : ℝ) 1,
        IsTranslate (h t 0) (chartMap P (r * Complex.I ^ (forwardEnd P b).val))) ∧
      (∃ δ > 0, ∀ t ∈ Ioo (1 - δ) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        IsTranslate (h t 0) (chartMap Q (r * Complex.I ^ (forwardEnd Q b' + 2).val))) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1,
        (∃ z ∈ sector (forwardEnd P b + if ε = 1 then 0 else -1),
          IsTranslate (h 0 s) (chartMap P z)) ∧
        (∃ z ∈ sector (forwardEnd Q b' + if ε = 1 then 1 else 2),
          IsTranslate (h 1 s) (chartMap Q z)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∉ pictureCurves := by
  obtain ⟨b', hcurve, hend, hD0, hmin⟩ := pointEdge_forward P b
  set Q := (pointEdge P (forwardEnd P b)).1
  set q : ℚ := pointParam Q b' - pointParam P b with hq
  set κ := curveOf P b with hκ
  set a : ℝ := (pointParam P b : ℝ) with ha
  have hD1 : Int.fract q ≤ 1 := (Int.fract_lt_one q).le
  have hfree := fun t ht => (interval_free hmin hD1 (t := t) ht).1
  have hQa : (pointParam Q b' : ℝ) = a + ((Int.fract q : ℚ) : ℝ) + ⌊q⌋ := by
    have : pointParam Q b' = pointParam P b + Int.fract q + ⌊q⌋ := by
      rw [add_assoc, Int.fract_add_floor, hq]
      ring
    rw [ha]
    exact_mod_cast this
  set D : ℝ := ((Int.fract q : ℚ) : ℝ) with hD
  have hDpos : 0 < D := by rw [hD]; exact Rat.cast_pos.2 hD0
  obtain ⟨B, hB0, hB⟩ := exists_chart_beside P b
  obtain ⟨B', hB'0, hB'⟩ := exists_chart_beside Q b'
  set ρ : ℝ := min (1 / 100000000) (D / 3) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ1 : ρ ≤ 1 / 100000000 := min_le_left _ _
  have hρD : ρ ≤ D / 3 := min_le_right _ _
  obtain ⟨η₀, hη₀, hstrip⟩ := exists_strip hmin hD1 hρ0
  set η : ℝ := min (η₀ / 2) (ρ / 8000000) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hηρ : 4000000 * η ≤ ρ / 2 := by
    have := min_le_right (η₀ / 2) (ρ / 8000000)
    rw [← hη] at this
    linarith
  have hη' : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
  have hsign : |ε * curveSide κ| = 1 := by
    rw [abs_mul, abs_curveSide, mul_one]
    rcases hε with rfl | rfl <;> simp
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, |ε * curveSide κ * (η * s)| = η * s ∧ η * s ≤ η := fun s hs => by
    rw [abs_mul, hsign, one_mul, abs_of_nonneg (mul_nonneg hη0.le hs.1)]
    exact ⟨rfl, mul_le_of_le_one_right hη0.le hs.2⟩
  have him : ∀ (C s : ℝ), curveSide κ * (C * (ε * curveSide κ * (η * s))) = ε * (C * (η * s)) :=
    fun C s => by
    rw [show curveSide κ * (C * (ε * curveSide κ * (η * s))) =
      curveSide κ * curveSide κ * (ε * (C * (η * s))) by ring, curveSide_mul_self, one_mul]
  have hQ : ∀ d y, IsTranslate (curveCoord κ (a + D + d, y))
      (curveCoord (curveOf Q b') ((pointParam Q b' : ℝ) + d, y)) := fun d y => by
    rw [hcurve]
    exact isTranslate_curveCoord_sub _ (-⌊q⌋) (by rw [hQa]; push_cast; ring) _
  let h : ℝ → ℝ → ℝ × ℝ := fun t s =>
    curveCoord κ (a + (4000000 * η * s + (D - 2 * (4000000 * η * s)) * t),
      ε * curveSide κ * (η * s))
  have h0 : ∀ t, h t 0 = curveCoord κ (a + D * t, 0) := fun t => by simp [h]
  refine ⟨b', h, hend, (curveCoord κ).continuous.comp (by fun_prop), ?_, ?_, fun t ht => ?_,
    ⟨ρ / D, div_pos hρ0 hDpos, fun t ht => ?_⟩, ⟨ρ / D, div_pos hρ0 hDpos, fun t ht => ?_⟩,
    fun s hs => ?_⟩
  · obtain ⟨z, -, hz', hz0, -⟩ := hB 0 0 (by norm_num) (by norm_num)
    rw [hz0 rfl rfl] at hz'
    rwa [h0, mul_zero]
  · obtain ⟨z, -, hz', hz0, -⟩ := hB' 0 0 (by norm_num) (by norm_num)
    rw [hz0 rfl rfl] at hz'
    simpa [h0] using (hQ 0 0).trans hz'
  · rw [h0]
    exact ⟨mem_iUnion.2 ⟨κ, curveCoord_mem_curveLine _ _⟩,
      hfree (D * t) ⟨mul_pos hDpos ht.1, mul_lt_of_lt_one_right hDpos ht.2⟩⟩
  · have htd : D * t ≤ ρ := by linarith [(lt_div_iff₀ hDpos).1 ht.2]
    have hpos : 0 < D * t := mul_pos hDpos ht.1
    obtain ⟨z, hz, hz', -, hre, -, hzim⟩ :=
      hB (D * t) 0 (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
    obtain ⟨r, hr, rfl⟩ := exists_eq_mul_I_pow hz _ (hre (by simpa using hpos.le) hpos)
      (by simpa using hzim)
    exact ⟨r, hr, by rwa [h0]⟩
  · have h1t : 1 - t < ρ / D := by linarith [ht.1]
    have htd : D * (1 - t) ≤ ρ := by linarith [(lt_div_iff₀ hDpos).1 h1t]
    have hpos : 0 < D * (1 - t) := mul_pos hDpos (by linarith [ht.2])
    obtain ⟨z, hz, hz', -, -, hre, hzim⟩ :=
      hB' (-(D * (1 - t))) 0 (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
    have hpow : z * (-Complex.I) ^ (forwardEnd Q b' + 2).val =
        -(z * (-Complex.I) ^ (forwardEnd Q b').val) := by
      rw [negI_pow_add, show (2 : ZMod 4).val = 2 from rfl]
      simp
    obtain ⟨r, hr, rfl⟩ := exists_eq_mul_I_pow hz (forwardEnd Q b' + 2)
      (by rw [hpow, Complex.neg_re]; linarith [hre (by simpa using hpos.le) (by linarith)])
      (by rw [hpow, Complex.neg_im, hzim]; simp)
    refine ⟨r, hr, ?_⟩
    rw [h0, show a + D * t = a + D + -(D * (1 - t)) by ring]
    exact (hQ _ _).trans hz'
  obtain ⟨hys, hys'⟩ := hy s ⟨hs.1.le, hs.2⟩
  have hsη : 0 < η * s := mul_pos hη0 hs.1
  set y := ε * curveSide κ * (η * s) with hydef
  have hy0 : y ≠ 0 := abs_pos.1 (hys.symm ▸ hsη)
  have hK : 4000000 * η * s = 4000000 * |y| := by rw [hys]; ring
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · obtain ⟨z, hz, hz', -, hre, -, hzim⟩ := hB (4000000 * η * s) y
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    refine ⟨z, mem_sector_start hz _ hε (hre hK.ge (by linarith))
      (by rw [hzim, ← hκ, hydef, him]) (mul_pos hB0 hsη), ?_⟩
    simpa [h, ← hydef] using hz'
  · obtain ⟨z, hz, hz', -, -, hre, hzim⟩ := hB' (-(4000000 * η * s)) y
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    refine ⟨z, mem_sector_stop hz _ hε (hre (by linarith) (by linarith))
      (by rw [hzim, hcurve, hydef, him]) (mul_pos hB'0 hsη), ?_⟩
    rw [show h 1 s = curveCoord κ (a + D + -(4000000 * η * s), y) by simp only [h, y]; ring_nf]
    exact (hQ _ _).trans hz'
  set d := 4000000 * η * s + (D - 2 * (4000000 * η * s)) * t with hd
  have hd1 : 4000000 * |y| ≤ d := by
    have := mul_nonneg (show 0 ≤ D - 2 * (4000000 * η * s) by linarith) ht.1
    linarith
  have hd2 : d ≤ D - 4000000 * |y| := by
    have := mul_le_of_le_one_right (show 0 ≤ D - 2 * (4000000 * η * s) by linarith) ht.2
    linarith
  change curveCoord κ (a + d, y) ∉ pictureCurves
  rcases le_or_gt d ρ with hdρ | hdρ
  · exact notMem_pictureCurves_beside P b (abs_le.2 ⟨by linarith, by linarith⟩)
      (hd1.trans (le_abs_self d)) hy0
  rcases le_or_gt (D - ρ) d with hdρ' | hdρ'
  · have hno := notMem_pictureCurves_beside Q b' (d := d - D)
      (abs_le.2 ⟨by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩)
      ((show 4000000 * |y| ≤ -(d - D) by linarith).trans (neg_le_abs _)) hy0
    intro hmem
    obtain ⟨κ', hκ'⟩ := mem_iUnion.1 hmem
    refine hno (mem_iUnion.2 ⟨κ', ((hQ (d - D) y).mem_curveLine_iff κ').1 ?_⟩)
    rwa [show a + D + (d - D) = a + d by ring]
  exact hstrip d ⟨hdρ.le, hdρ'.le⟩ y hy0 (by linarith)

/-- **The pushed arcs of the picture.** -/
theorem exists_pictureArc (P : PicturePoint) (k : ZMod 4) :
    ∃ h : ℝ → ℝ → ℝ × ℝ, ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
      IsTranslate (h 0 0) (chartMap P 0) ∧
      IsTranslate (h 1 0) (chartMap (pointEdge P k).1 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        h t 0 ∈ pictureCurves ∧ ∀ Q, ¬IsTranslate (h t 0) (chartMap Q 0)) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
        IsTranslate (h t 0) (chartMap P (r * Complex.I ^ k.val))) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        IsTranslate (h t 0)
          (chartMap (pointEdge P k).1 (r * Complex.I ^ (pointEdge P k).2.val))) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1,
        (∃ z ∈ sector k, IsTranslate (h 0 s) (chartMap P z)) ∧
        (∃ z ∈ sector ((pointEdge P k).2 - 1),
          IsTranslate (h 1 s) (chartMap (pointEdge P k).1 z)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∉ pictureCurves := by
  obtain ⟨b, rfl | ⟨-, b₁, hk', hback⟩⟩ := exists_forwardEnd P k
  · obtain ⟨b', h, hend, hc, h00, h10, hin, hδ, hδ', hs⟩ := exists_forwardArc P b 1 (Or.inl rfl)
    refine ⟨h, hc.continuousOn, h00, h10, hin, hδ, by rwa [hend], fun s hss => ?_⟩
    obtain ⟨hz, hz', hno⟩ := hs s hss
    rw [if_pos rfl, add_zero] at hz
    rw [if_pos rfl] at hz'
    exact ⟨hz, by rwa [hend, add_sub_assoc, show (2 : ZMod 4) - 1 = 1 from rfl], hno⟩
  set Q := (pointEdge P k).1
  obtain ⟨b', h, hend, hc, h00, h10, hin, ⟨δ, hδ0, hδ⟩, ⟨δ', hδ'0, hδ'⟩, hs⟩ :=
    exists_forwardArc Q b₁ (-1) (Or.inr rfl)
  simp only [hback] at hend h10 hδ' hs
  refine ⟨fun t s => h (1 - t) s,
    Continuous.continuousOn (by fun_prop),
    by simpa using h10, by simpa using h00,
    fun t ht => hin (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    ⟨δ', hδ'0, fun t ht => ?_⟩, ⟨δ, hδ0, fun t ht => ?_⟩, fun s hss => ?_⟩
  · rw [hend]
    exact hδ' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [hk']
    exact hδ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · obtain ⟨hz, hz', hno⟩ := hs s hss
    rw [if_neg (by norm_num)] at hz hz'
    refine ⟨by simpa [hend] using hz', ?_,
      fun t ht => hno (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    rw [hk', sub_eq_add_neg]
    simpa using hz

end FloerTheory.BorderedUniqueness
