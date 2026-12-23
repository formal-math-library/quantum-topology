/-
Vertical bars carried to arches.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.TunnelBody

/-!
# Vertical bars carried to arches

The square solid torus is mapped onto the ring under the arches of `archBody` so that the top and
the bottom of each tunnel go to the two feet of an arch: a shear separates the two ends along the
ring and a turn of the cross-section, depending on the place in the ring, brings both to the outer
wall.  The bar over a hole is mapped onto its arch by a turn that grows along the bar.

## Main definitions and results

* `HandleCalculus.DiagramModels.ringMap`, `archMap`, equal at the ends of the bars.
* `image_ringMap`, `injOn_ringMap`, `image_archMap`, `injOn_archMap`: the two homeomorphisms.
* `ringMap_mem_archInterior_iff`, `archMap_mem_archInterior_iff`: the points that go inside.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The nearest number in `[-1, 1]`. -/
def clampUnit (r : ℝ) : ℝ := max (-1) (min 1 r)

@[fun_prop]
theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampUnit_of_one_le {r : ℝ} (h : 1 ≤ r) : clampUnit r = 1 := by
  rw [clampUnit, min_eq_left h, max_eq_right (by norm_num)]

theorem clampUnit_neg (r : ℝ) : clampUnit (-r) = -clampUnit r := by
  unfold clampUnit
  rcases le_total r 1 with h | h <;> rcases le_total r (-1) with h' | h' <;>
    simp [min_def, max_def] <;> grind

theorem abs_clampUnit_le (r : ℝ) : |clampUnit r| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The factor of the shear along the real axis: one near `2`, minus one near `-2`, zero off the
inside of the ring. -/
def roomFactor (x : ℝ) : ℝ := clampUnit x * max 0 (min 1 (2 - 2 * |(|x| - 2)|))

/-- The factor of the shear across the real axis. -/
def lineFactor (q : ℂ) : ℝ := max 0 (min |q.re| (3 / 2 * (19 / 24 * |q.re| - |q.im|)))

theorem abs_roomFactor_le (x : ℝ) : |roomFactor x| ≤ 1 := by
  rw [roomFactor, abs_mul]
  refine mul_le_one₀ (abs_clampUnit_le x) (abs_nonneg _) ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem roomFactor_neg (x : ℝ) : roomFactor (-x) = -roomFactor x := by
  rw [roomFactor, roomFactor, clampUnit_neg, abs_neg, neg_mul]

/-- The factor across the axis changes at most half as fast again as the imaginary part. -/
theorem abs_lineFactor_sub_le {a b : ℂ} (h : a.re = b.re) :
    |lineFactor a - lineFactor b| ≤ 3 / 2 * |a.im - b.im| := by
  unfold lineFactor
  rw [h]
  calc |max 0 (min |b.re| (3 / 2 * (19 / 24 * |b.re| - |a.im|))) -
        max 0 (min |b.re| (3 / 2 * (19 / 24 * |b.re| - |b.im|)))|
      ≤ |min |b.re| (3 / 2 * (19 / 24 * |b.re| - |a.im|)) -
        min |b.re| (3 / 2 * (19 / 24 * |b.re| - |b.im|))| := by
        simpa using abs_max_sub_max_le_max (0 : ℝ) _ 0 _
    _ ≤ |3 / 2 * (19 / 24 * |b.re| - |a.im|) - 3 / 2 * (19 / 24 * |b.re| - |b.im|)| := by
        simpa using abs_min_sub_min_le_max |b.re| (3 / 2 * (19 / 24 * |b.re| - |a.im|)) |b.re|
          (3 / 2 * (19 / 24 * |b.re| - |b.im|))
    _ = 3 / 2 * |(|b.im| - |a.im|)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        ring_nf
    _ ≤ 3 / 2 * |a.im - b.im| := by
        have := abs_abs_sub_abs_le_abs_sub b.im a.im
        rw [abs_sub_comm b.im] at this
        linarith

/-- The shear that separates the two ends of a tunnel along the ring. -/
def shift (z : ℝ) (q : ℂ) : ℂ :=
  ⟨q.re, q.im + z / 2 * roomFactor q.re * lineFactor q⟩

theorem abs_coeff_le {z : ℝ} (hz : |z| ≤ 1) (x : ℝ) : |z / 2 * roomFactor x| ≤ 1 / 2 := by
  rw [abs_mul, abs_div, abs_two]
  nlinarith [abs_roomFactor_le x, abs_nonneg (roomFactor x), abs_nonneg z]

theorem squareNorm_shift {z : ℝ} (hz : |z| ≤ 1) (q : ℂ) :
    squareNorm (shift z q) = squareNorm q := by
  by_cases h : roomFactor q.re = 0 ∨ lineFactor q = 0
  · have : shift z q = q := by
      rcases h with h | h <;> simp [shift, h]
    rw [this]
  push Not at h
  obtain ⟨hr, hl⟩ := h
  have hl' : 0 < 3 / 2 * (19 / 24 * |q.re| - |q.im|) := by
    by_contra hn
    exact hl (max_eq_left ((min_le_right _ _).trans (not_lt.1 hn)))
  have hL : |lineFactor q| ≤ 3 / 2 * (19 / 24 * |q.re| - |q.im|) := by
    rw [lineFactor, abs_of_nonneg (le_max_left _ _)]
    exact max_le hl'.le (min_le_right _ _)
  have h1 : |(shift z q).im| ≤ |q.re| :=
    calc |q.im + z / 2 * roomFactor q.re * lineFactor q|
        ≤ |q.im| + |z / 2 * roomFactor q.re * lineFactor q| := abs_add_le _ _
      _ ≤ |q.re| := by
        rw [abs_mul]
        nlinarith [abs_coeff_le hz q.re, abs_nonneg (lineFactor q), abs_nonneg q.im,
          abs_nonneg q.re]
  rw [squareNorm_eq_abs_re h1,
    squareNorm_eq_abs_re (by linarith [abs_nonneg q.re] : |q.im| ≤ |q.re|)]
  rfl

theorem shift_neg (z : ℝ) (q : ℂ) : shift z (-q) = -shift z q := by
  apply Complex.ext <;> simp [shift, lineFactor, roomFactor_neg]
  ring

theorem shift_injective {z : ℝ} (hz : |z| ≤ 1) : Function.Injective (shift z) := fun a b h => by
  have hre : a.re = b.re := by simpa [shift] using congrArg Complex.re h
  have him : a.im - b.im = -(z / 2 * roomFactor b.re * (lineFactor a - lineFactor b)) := by
    have := congrArg Complex.im h
    simp only [shift, hre] at this
    linear_combination this
  have h1 : |a.im - b.im| ≤ 1 / 2 * (3 / 2 * |a.im - b.im|) := by
    conv_lhs => rw [him, abs_neg, abs_mul]
    exact mul_le_mul (abs_coeff_le hz _) (abs_lineFactor_sub_le hre) (abs_nonneg _) (by norm_num)
  exact Complex.ext hre (sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith [abs_nonneg (a.im - b.im)])))

theorem shift_surjective {z : ℝ} (hz : |z| ≤ 1) : Function.Surjective (shift z) := fun v => by
  set f : ℝ → ℝ := fun t => t + z / 2 * roomFactor v.re * lineFactor ⟨v.re, t⟩ with hf
  have hcont : Continuous f := by
    simp only [hf, lineFactor]
    fun_prop
  have hb : ∀ t, |z / 2 * roomFactor v.re * lineFactor ⟨v.re, t⟩| ≤ |v.re| := fun t => by
    have h1 : |lineFactor ⟨v.re, t⟩| ≤ |v.re| := by
      rw [lineFactor, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (min_le_left _ _)
    rw [abs_mul]
    nlinarith [abs_coeff_le hz v.re, abs_nonneg (lineFactor ⟨v.re, t⟩), abs_nonneg v.re]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
    (show v.im - |v.re| ≤ v.im + |v.re| by linarith [abs_nonneg v.re]) hcont.continuousOn
    (show v.im ∈ Icc (f (v.im - |v.re|)) (f (v.im + |v.re|)) from
      ⟨by simp only [hf]; linarith [(abs_le.1 (hb (v.im - |v.re|))).2],
        by simp only [hf]; linarith [(abs_le.1 (hb (v.im + |v.re|))).1]⟩)
  exact ⟨⟨v.re, t⟩, Complex.ext rfl ht⟩

/-- The angle of the turn over a point of the ring: a quarter turn down where the imaginary part
has the sign of the real one, a quarter turn up where it has the other. -/
def turnAngle (q : ℂ) : ℝ := -(π / 2) * clampUnit (8 * (q.re * q.im) / squareNorm q ^ 2)

theorem turnAngle_smul {r : ℝ} (hr : 0 < r) (q : ℂ) : turnAngle (r • q) = turnAngle q := by
  rw [turnAngle, turnAngle, squareNorm_smul_of_nonneg hr.le]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [show 8 * (r * q.re * (r * q.im)) = r ^ 2 * (8 * (q.re * q.im)) by ring, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]

theorem turnAngle_neg (q : ℂ) : turnAngle (-q) = turnAngle q := by
  simp [turnAngle]

/-- A ring is flattened in the imaginary direction. -/
def rimScale (q : ℂ) : ℂ := (squareNorm q / rimNorm q) • q

theorem rimNorm_pos {q : ℂ} (h : q ≠ 0) : 0 < rimNorm q := by
  by_contra hn
  obtain ⟨h1, h2⟩ := rimNorm_le_iff.1 (not_lt.1 hn)
  exact h (Complex.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 (by linarith)))

theorem rimNorm_rimScale (q : ℂ) : rimNorm (rimScale q) = squareNorm q := by
  by_cases h : q = 0
  · simp [h, rimScale, rimNorm, squareNorm]
  · rw [rimScale, rimNorm_smul (div_nonneg (squareNorm_nonneg q) (rimNorm_pos h).le),
      div_mul_cancel₀ _ (rimNorm_pos h).ne']

/-- The turned cross-section, with the middle of its outer wall spread out. -/
def sectionMap (q : ℂ) (p : ℂ) : ℂ := stretch 2 (turn (turnAngle q) p)

theorem squareNorm_sectionMap (q p : ℂ) : squareNorm (sectionMap q p) = squareNorm p := by
  rw [sectionMap, squareNorm_stretch two_ne_zero, squareNorm_turn]

theorem sectionMap_injective (q : ℂ) : Function.Injective (sectionMap q) := fun a b h => by
  have h' := congrArg (fun p => turn (-turnAngle q) (stretch (1 / 2) p)) h
  simpa [sectionMap, stretch_stretch, turn_turn, turn_zero, stretch_one] using h'

/-- **The square solid torus over the ring under the arches.** -/
def ringMap (y : ℂ × ℝ) : ℂ × ℝ :=
  (rimScale (((2 + (sectionMap (shift y.2 y.1) (cross y)).re) / squareNorm y.1) • shift y.2 y.1),
    (sectionMap (shift y.2 y.1) (cross y)).im)

/-- A bar over a hole is turned into the arch. -/
def barTurn (y : ℂ × ℝ) : ℂ :=
  turn ((1 - y.2) * (π / 2)) ⟨8 * (y.1.im / y.1.re), -2 * (|y.1.re| - 2)⟩

/-- **The bars over the holes onto the arches.** -/
def archMap (y : ℂ × ℝ) : ℂ × ℝ :=
  (clampUnit y.1.re • (⟨3 + 3 * (1 / 2 + (barTurn y).re / 8) * (1 - |y.2|),
      3 * (1 / 2 + (barTurn y).re / 8) * y.2⟩ : ℂ), (barTurn y).im)

/-- The ring under the arches, times the interval. -/
def rimBody : Set (ℂ × ℝ) := {y | (1 ≤ rimNorm y.1 ∧ rimNorm y.1 ≤ 3) ∧ |y.2| ≤ 1}

/-- The bars over the holes. -/
def barBody : Set (ℂ × ℝ) := closedHoles ×ˢ Icc (-1) 1

/-- The arches. -/
def arches : Set (ℂ × ℝ) :=
  {y | 3 ≤ |y.1.re| ∧ (33 / 8 ≤ |y.1.re| + |y.1.im| ∧ |y.1.re| + |y.1.im| ≤ 39 / 8) ∧ |y.2| ≤ 1}

/-- The inside of the solid torus with arches. -/
def archInterior : Set (ℂ × ℝ) :=
  {q : ℂ | 1 < rimNorm q ∧ |q.im| < 15 / 8 ∧ |q.re| + |q.im| < 39 / 8 ∧
    ¬ (3 ≤ |q.re| ∧ |q.re| + |q.im| ≤ 33 / 8)} ×ˢ Ioo (-1) 1

theorem rimBody_union_arches : rimBody ∪ arches = archBody := by
  ext ⟨q, z⟩
  simp only [archBody, archBase, rimBody, arches, mem_union, mem_prod, mem_ofPred_eq, mem_Icc,
    ← abs_le]
  have := abs_nonneg q.im
  constructor
  · rintro (⟨⟨h1, h2⟩, hz⟩ | ⟨h1, ⟨h2, h3⟩, hz⟩)
    · obtain ⟨ha, hb⟩ := rimNorm_le_iff.1 h2
      exact ⟨⟨h1, by linarith, by linarith, fun h => by linarith [h.1]⟩, hz⟩
    · exact ⟨⟨le_max_of_le_left (by linarith), by linarith, h3, fun h => by linarith [h.2]⟩, hz⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hz⟩
    by_cases h : |q.re| ≤ 3
    · exact Or.inl ⟨⟨h1, rimNorm_le_iff.2 ⟨h, by linarith⟩⟩, hz⟩
    · exact Or.inr ⟨by linarith, ⟨not_lt.1 fun h' => h4 ⟨not_le.1 h, h'⟩, h3⟩, hz⟩

theorem squareNorm_of_mem_closedHoles {q : ℂ} (h : q ∈ closedHoles) :
    squareNorm q = |q.re| ∧ 3 / 2 ≤ |q.re| ∧ |q.re| ≤ 5 / 2 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨ha, hb⟩ := abs_le.1 h1
  exact ⟨squareNorm_eq_abs_re (by linarith [abs_nonneg q.re]), by linarith, by linarith⟩

theorem neg_mem_closedHoles {q : ℂ} (h : q ∈ closedHoles) : -q ∈ closedHoles := by
  simpa [closedHoles] using h

theorem barBody_subset_ringBody : barBody ⊆ ringBody := fun y ⟨hq, hz⟩ => by
  obtain ⟨e, h1, h2⟩ := squareNorm_of_mem_closedHoles hq
  exact mem_ringBody_iff.2 ⟨⟨by linarith, by linarith⟩, abs_le.2 hz⟩

theorem squareNorm_cross_lt_of_mem_barBody {y : ℂ × ℝ} (h : y ∈ barBody) (hz : |y.2| ≠ 1) :
    squareNorm (cross y) < 1 := by
  obtain ⟨hq, hz'⟩ := h
  obtain ⟨e, h1, h2⟩ := squareNorm_of_mem_closedHoles hq
  exact squareNorm_lt_iff.2 ⟨show |squareNorm y.1 - 2| < 1 from
    abs_lt.2 ⟨by linarith, by linarith⟩, lt_of_le_of_ne (abs_le.2 hz') hz⟩

theorem squareNorm_pos_of_mem_ringBody {y : ℂ × ℝ} (h : y ∈ ringBody) : 0 < squareNorm y.1 := by
  linarith [(mem_ringBody_iff.1 h).1.1]

theorem continuousOn_ringMap : ContinuousOn ringMap ringBody := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hN : ∀ y : ringBody, squareNorm (y : ℂ × ℝ).1 ≠ 0 := fun y =>
    (squareNorm_pos_of_mem_ringBody y.2).ne'
  have hNs : ∀ y : ringBody, squareNorm (shift (y : ℂ × ℝ).2 (y : ℂ × ℝ).1) ≠ 0 := fun y => by
    rw [squareNorm_shift (mem_ringBody_iff.1 y.2).2]
    exact hN y
  have hs : Continuous fun y : ringBody => shift (y : ℂ × ℝ).2 (y : ℂ × ℝ).1 := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · fun_prop
    · simp only [roomFactor, lineFactor]
      fun_prop
  have ha : Continuous fun y : ringBody => turnAngle (shift (y : ℂ × ℝ).2 (y : ℂ × ℝ).1) := by
    refine continuous_const.mul (continuous_clampUnit.comp (Continuous.div ?_ ?_ fun y =>
      pow_ne_zero 2 (hNs y)))
    · exact continuous_const.mul
        ((Complex.continuous_re.comp hs).mul (Complex.continuous_im.comp hs))
    · exact (continuous_squareNorm.comp hs).pow 2
  have hp : Continuous fun y : ringBody =>
      sectionMap (shift (y : ℂ × ℝ).2 (y : ℂ × ℝ).1) (cross y) :=
    (continuous_stretch two_ne_zero).comp (continuous_turn.comp
      (ha.prodMk (continuous_cross.comp continuous_subtype_val)))
  have hv : Continuous fun y : ringBody =>
      ((2 + (sectionMap (shift (y : ℂ × ℝ).2 (y : ℂ × ℝ).1) (cross y)).re) /
        squareNorm (y : ℂ × ℝ).1) • shift (y : ℂ × ℝ).2 (y : ℂ × ℝ).1 :=
    ((continuous_const.add (Complex.continuous_re.comp hp)).div (by fun_prop) hN).smul hs
  refine Continuous.prodMk ?_ (Complex.continuous_im.comp hp)
  refine ((continuous_squareNorm.comp hv).div (continuous_rimNorm.comp hv) fun y => ?_).smul hv
  refine (rimNorm_pos (smul_ne_zero (div_ne_zero ?_ (hN y)) (squareNorm_pos_iff.1
    ((squareNorm_nonneg _).lt_of_ne (hNs y).symm)))).ne'
  have := squareNorm_sectionMap (shift (y : ℂ × ℝ).2 (y : ℂ × ℝ).1) (cross y)
  have h1 := (squareNorm_le_iff.1 (this.le.trans y.2)).1
  linarith [neg_abs_le (sectionMap (shift (y : ℂ × ℝ).2 (y : ℂ × ℝ).1) (cross y)).re]

/-- The coordinates of an image point. -/
theorem rimNorm_ringMap {y : ℂ × ℝ} (h : y ∈ ringBody) :
    rimNorm (ringMap y).1 = 2 + (sectionMap (shift y.2 y.1) (cross y)).re ∧
      squareNorm (⟨rimNorm (ringMap y).1 - 2, (ringMap y).2⟩ : ℂ) = squareNorm (cross y) := by
  set p := sectionMap (shift y.2 y.1) (cross y) with hp
  have hpN : squareNorm p = squareNorm (cross y) := squareNorm_sectionMap _ _
  have h1 : |p.re| ≤ 1 := (squareNorm_le_iff.1 (hpN.le.trans h)).1
  have h2 : rimNorm (ringMap y).1 = 2 + p.re := by
    show rimNorm (rimScale _) = _
    rw [rimNorm_rimScale, squareNorm_smul_of_nonneg
      (div_nonneg (by linarith [neg_abs_le p.re]) (squareNorm_nonneg _)),
      squareNorm_shift (mem_ringBody_iff.1 h).2,
      div_mul_cancel₀ _ (squareNorm_pos_of_mem_ringBody h).ne']
  refine ⟨h2, ?_⟩
  rw [← hpN, h2, add_sub_cancel_left]
  rfl

theorem injOn_ringMap : InjOn ringMap ringBody := fun a ha b hb h => by
  have hza := (mem_ringBody_iff.1 ha).2
  have hzb := (mem_ringBody_iff.1 hb).2
  have hNa := squareNorm_pos_of_mem_ringBody ha
  have hNb := squareNorm_pos_of_mem_ringBody hb
  set qa := shift a.2 a.1 with hqa
  set qb := shift b.2 b.1 with hqb
  have hp : sectionMap qa (cross a) = sectionMap qb (cross b) := Complex.ext
    (by linarith [(rimNorm_ringMap ha).1, (rimNorm_ringMap hb).1,
      congrArg rimNorm (congrArg Prod.fst h)])
    (congrArg Prod.snd h)
  have hqa0 : qa ≠ 0 := squareNorm_pos_iff.1 (squareNorm_shift hza a.1 ▸ hNa)
  have hqb0 : qb ≠ 0 := squareNorm_pos_iff.1 (squareNorm_shift hzb b.1 ▸ hNb)
  obtain ⟨r, hr, hab⟩ : ∃ r : ℝ, 0 < r ∧ qb = r • qa := by
    have pos : ∀ {y : ℂ × ℝ}, y ∈ ringBody → shift y.2 y.1 ≠ 0 →
        ∃ t : ℝ, 0 < t ∧ (ringMap y).1 = t • shift y.2 y.1 := fun {y} hy h0 => by
      have hN := squareNorm_pos_of_mem_ringBody hy
      have h1 := (squareNorm_le_iff.1 ((squareNorm_sectionMap (shift y.2 y.1) (cross y)).le.trans
        hy)).1
      have hc : 0 < (2 + (sectionMap (shift y.2 y.1) (cross y)).re) / squareNorm y.1 :=
        div_pos (by linarith [neg_abs_le (sectionMap (shift y.2 y.1) (cross y)).re]) hN
      refine ⟨_, ?_, by rw [ringMap, rimScale, smul_smul]⟩
      exact mul_pos (div_pos (squareNorm_pos_iff.2 (smul_ne_zero hc.ne' h0))
        (rimNorm_pos (smul_ne_zero hc.ne' h0))) hc
    obtain ⟨s, hs, es⟩ := pos ha hqa0
    obtain ⟨t, ht, et⟩ := pos hb hqb0
    exact ⟨s / t, div_pos hs ht, by
      rw [div_eq_inv_mul, ← smul_smul, ← es, congrArg Prod.fst h, et, smul_smul,
        inv_mul_cancel₀ ht.ne', one_smul]⟩
  have hang : turnAngle qb = turnAngle qa := hab ▸ turnAngle_smul hr qa
  have hp' : cross a = cross b := sectionMap_injective qa (hp.trans (by
    simp only [sectionMap, hang]))
  have hz : a.2 = b.2 := congrArg Complex.im hp'
  have hN : squareNorm a.1 = squareNorm b.1 := by
    have := congrArg Complex.re hp'
    simp only [cross] at this
    linarith
  have hr1 : r = 1 := by
    have := squareNorm_smul_of_nonneg hr.le qa
    rw [← hab, hqa, hqb, squareNorm_shift hzb, squareNorm_shift hza, ← hN] at this
    exact (mul_eq_right₀ hNa.ne').1 this.symm
  refine Prod.ext (shift_injective hza ?_) hz
  rw [hr1, one_smul] at hab
  rw [← hqa, ← hab, hqb, hz]

theorem image_ringMap : ringMap '' ringBody = rimBody := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := squareNorm_le_iff.1 ((rimNorm_ringMap hy).2.le.trans hy)
    obtain ⟨ha, hb⟩ := abs_le.1 h1
    exact ⟨⟨by simp at ha; linarith, by simp at hb; linarith⟩, h2⟩
  obtain ⟨⟨h1, h3⟩, hz⟩ := hw
  have hw0 : w.1 ≠ 0 := fun h => by simp [h, rimNorm] at h1; linarith
  set p : ℂ := ⟨rimNorm w.1 - 2, w.2⟩ with hp
  set a := turnAngle w.1 with ha
  set c := turn (-a) (stretch (1 / 2) p) with hc
  have hcN : squareNorm c = squareNorm p := by
    rw [hc, squareNorm_turn, squareNorm_stretch (by norm_num)]
  have hp1 : squareNorm p ≤ 1 :=
    squareNorm_le_iff.2 ⟨show |rimNorm w.1 - 2| ≤ 1 from abs_le.2 ⟨by linarith, by linarith⟩, hz⟩
  obtain ⟨hc1, hc2⟩ := squareNorm_le_iff.1 (hcN.le.trans hp1)
  have hr : 0 < (2 + c.re) / squareNorm w.1 :=
    div_pos (by linarith [neg_abs_le c.re]) (squareNorm_pos_iff.2 hw0)
  obtain ⟨q, hq⟩ := shift_surjective hc2 (((2 + c.re) / squareNorm w.1) • w.1)
  have hqN : squareNorm q = 2 + c.re := by
    rw [← squareNorm_shift hc2, hq, squareNorm_smul_of_nonneg hr.le,
      div_mul_cancel₀ _ (squareNorm_pos_iff.2 hw0).ne']
  have hcr : cross (q, c.im) = c := Complex.ext (by simp [cross, hqN]) rfl
  have hy : (q, c.im) ∈ ringBody :=
    show squareNorm (cross (q, c.im)) ≤ 1 by rw [hcr, hcN]; exact hp1
  have hsec : sectionMap (shift c.im q) (cross (q, c.im)) = p := by
    rw [hcr, sectionMap, hq, turnAngle_smul hr, ← ha, hc, turn_turn, add_neg_cancel, turn_zero,
      stretch_stretch (by norm_num), mul_one_div_cancel two_ne_zero, stretch_one]
  refine ⟨(q, c.im), hy, Prod.ext ?_ ?_⟩
  · show rimScale (((2 + (sectionMap (shift c.im q) (cross (q, c.im))).re) / squareNorm q) •
      shift c.im q) = w.1
    rw [hsec, hq, hqN, smul_smul, show 2 + p.re = rimNorm w.1 by simp [hp],
      div_mul_div_cancel₀ (by linarith [neg_abs_le c.re] : 2 + c.re ≠ 0), rimScale,
      rimNorm_smul (div_nonneg (by linarith) (squareNorm_nonneg _)),
      squareNorm_smul_of_nonneg (div_nonneg (by linarith) (squareNorm_nonneg _)), smul_smul,
      div_mul_cancel₀ _ (squareNorm_pos_iff.2 hw0).ne']
    have hN := (squareNorm_pos_iff.2 hw0).ne'
    have hM := (rimNorm_pos hw0).ne'
    convert one_smul ℝ w.1 using 2
    field_simp
  · show (sectionMap (shift c.im q) (cross (q, c.im))).im = w.2
    rw [hsec]

theorem squareNorm_barArg_le {y : ℂ × ℝ} (h : y.1 ∈ closedHoles) :
    squareNorm (⟨8 * (y.1.im / y.1.re), -2 * (|y.1.re| - 2)⟩ : ℂ) ≤ 1 := by
  obtain ⟨-, h1, h2⟩ := squareNorm_of_mem_closedHoles h
  refine squareNorm_le_iff.2 ⟨?_, abs_le.2 ⟨by simp; linarith, by simp; linarith⟩⟩
  simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  rw [← le_div_iff₀' (by norm_num), div_le_iff₀ (by linarith)]
  linarith [h.2]

/-- An image point of the bars, by the length parameter. -/
theorem abs_archMap {y : ℂ × ℝ} (h : y ∈ barBody) :
    (3 / 8 ≤ 1 / 2 + (barTurn y).re / 8 ∧ 1 / 2 + (barTurn y).re / 8 ≤ 5 / 8) ∧
      |(archMap y).1.re| = 3 + 3 * (1 / 2 + (barTurn y).re / 8) * (1 - |y.2|) ∧
      |(archMap y).1.im| = 3 * (1 / 2 + (barTurn y).re / 8) * |y.2| := by
  have hw : squareNorm (barTurn y) ≤ 1 := by
    rw [barTurn, squareNorm_turn]
    exact squareNorm_barArg_le h.1
  obtain ⟨ha, hb⟩ := abs_le.1 (squareNorm_le_iff.1 hw).1
  have hs : |clampUnit y.1.re| = 1 := by
    obtain ⟨-, h1, -⟩ := squareNorm_of_mem_closedHoles h.1
    rcases abs_choice y.1.re with e | e <;> rw [e] at h1
    · rw [clampUnit_of_one_le (by linarith), abs_one]
    · rw [show y.1.re = -(-y.1.re) by ring, clampUnit_neg, clampUnit_of_one_le (by linarith),
        abs_neg, abs_one]
  have hz : |y.2| ≤ 1 := abs_le.2 h.2
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · simp only [archMap, Complex.smul_re, smul_eq_mul, abs_mul, hs, one_mul]
    exact abs_of_nonneg (by nlinarith [abs_nonneg y.2])
  · simp only [archMap, Complex.smul_im, smul_eq_mul, abs_mul, hs, one_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by linarith)]

theorem continuousOn_archMap : ContinuousOn archMap barBody := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hw : Continuous fun y : barBody => barTurn y := by
    refine continuous_turn.comp (Continuous.prodMk (by fun_prop) ?_)
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk
      (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun y => ?_)) (by fun_prop))
    obtain ⟨-, h1, -⟩ := squareNorm_of_mem_closedHoles y.2.1
    exact abs_pos.1 (by linarith)
  refine Continuous.prodMk ((continuous_clampUnit.comp (by fun_prop)).smul
    (Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)))
    (Complex.continuous_im.comp hw) <;>
  · have := Complex.continuous_re.comp hw
    fun_prop

theorem injOn_archMap : InjOn archMap barBody := fun a ha b hb h => by
  obtain ⟨⟨hLa, -⟩, ra, ia⟩ := abs_archMap ha
  obtain ⟨-, rb, ib⟩ := abs_archMap hb
  obtain ⟨-, h1a, -⟩ := squareNorm_of_mem_closedHoles ha.1
  obtain ⟨-, h1b, -⟩ := squareNorm_of_mem_closedHoles hb.1
  rw [h] at ra ia
  set La := 1 / 2 + (barTurn a).re / 8 with hLa'
  set Lb := 1 / 2 + (barTurn b).re / 8 with hLb'
  have hL : La = Lb := by linarith
  have hw : barTurn a = barTurn b := Complex.ext (by linarith) (congrArg Prod.snd h)
  -- the sign of the real part
  have hs : clampUnit a.1.re = clampUnit b.1.re := by
    have e := congrArg (fun p : ℂ × ℝ => p.1.re) h
    simp only [archMap, Complex.smul_re, smul_eq_mul, ← hLa', ← hLb', ← hL] at e
    have hza : |a.2| = |b.2| := by
      rw [ia, ← hL] at ib
      exact (mul_left_cancel₀ (by positivity : (3 : ℝ) * La ≠ 0) ib)
    rw [hza] at e
    exact mul_right_cancel₀ (by nlinarith [abs_le.2 hb.2, abs_nonneg b.2] :
      3 + 3 * La * (1 - |b.2|) ≠ 0) e
  have hsne : clampUnit b.1.re ≠ 0 := by
    rcases abs_choice b.1.re with e | e <;> rw [e] at h1b
    · rw [clampUnit_of_one_le (by linarith)]; exact one_ne_zero
    · rw [show b.1.re = -(-b.1.re) by ring, clampUnit_neg, clampUnit_of_one_le (by linarith)]
      norm_num
  have hz : a.2 = b.2 := by
    have e := congrArg (fun p : ℂ × ℝ => p.1.im) h
    simp only [archMap, Complex.smul_im, smul_eq_mul, ← hLa', ← hLb', ← hL, hs] at e
    exact mul_left_cancel₀ (by positivity : (3 : ℝ) * La ≠ 0) (mul_left_cancel₀ hsne e)
  have harg := congrArg (turn (-((1 - a.2) * (π / 2)))) hw
  simp only [barTurn, ← hz, turn_turn, neg_add_cancel, turn_zero] at harg
  have hre : |a.1.re| = |b.1.re| := by
    have := congrArg Complex.im harg
    simp only at this
    linarith
  have hre' : a.1.re = b.1.re := by
    rcases abs_eq_abs.1 hre with e | e
    · exact e
    · rw [e, clampUnit_neg] at hs
      exact absurd (by linarith : clampUnit b.1.re = 0) hsne
  refine Prod.ext (Complex.ext hre' ?_) hz
  have := congrArg Complex.re harg
  simp only [hre'] at this
  exact (div_left_inj' (abs_pos.1 (by linarith) : b.1.re ≠ 0)).1 (by linarith)

theorem image_archMap : archMap '' barBody = arches := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨hL, hL'⟩, hr, hi⟩ := abs_archMap hy
    have hz : |y.2| ≤ 1 := abs_le.2 hy.2
    refine ⟨by rw [hr]; nlinarith, ⟨by rw [hr, hi]; linarith, by rw [hr, hi]; linarith⟩, ?_⟩
    have : squareNorm (barTurn y) ≤ 1 := by
      rw [barTurn, squareNorm_turn]
      exact squareNorm_barArg_le hy.1
    exact (squareNorm_le_iff.1 this).2
  obtain ⟨h3, ⟨hlo, hhi⟩, hz⟩ := hw
  obtain ⟨s, hs, hsre⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ w.1.re = s * |w.1.re| := by
    rcases le_total 0 w.1.re with h | h
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h]; ring⟩
  set L := (|w.1.re| + |w.1.im| - 3) / 3 with hLdef
  have hL : 3 / 8 ≤ L ∧ L ≤ 5 / 8 := ⟨by linarith, by linarith⟩
  set z := s * w.1.im / (3 * L) with hzdef
  have hzL : 3 * L * |z| = |w.1.im| := by
    rw [hzdef, abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 3 * L)]
    have hL0 : (3 : ℝ) * L ≠ 0 := by linarith
    rcases hs with rfl | rfl <;> simp only [abs_one, abs_neg, one_mul, mul_div_cancel₀ _ hL0]
  have hz1 : |z| ≤ 1 := by nlinarith
  set v := turn (-((1 - z) * (π / 2))) (⟨8 * (L - 1 / 2), w.2⟩ : ℂ) with hv
  have hvN : squareNorm v ≤ 1 := by
    rw [hv, squareNorm_turn]
    exact squareNorm_le_iff.2
      ⟨show |8 * (L - 1 / 2)| ≤ 1 from abs_le.2 ⟨by linarith, by linarith⟩, hz⟩
  obtain ⟨hv1, hv2⟩ := squareNorm_le_iff.1 hvN
  obtain ⟨hv2a, hv2b⟩ := abs_le.1 hv2
  set ρ := 2 - v.im / 2 with hρdef
  set q : ℂ := s • (⟨ρ, v.re / 8 * ρ⟩ : ℂ) with hq
  have hρ : 3 / 2 ≤ ρ ∧ ρ ≤ 5 / 2 := ⟨by linarith, by linarith⟩
  have hqre : |q.re| = ρ := by
    rcases hs with rfl | rfl <;> simp [hq, abs_of_pos (by linarith : 0 < ρ)]
  have hqd : q.im / q.re = v.re / 8 := by
    have hρ0 : ρ ≠ 0 := by linarith
    rcases hs with rfl | rfl <;> simp [hq, hρ0]
  have hqh : q ∈ closedHoles := by
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [hqre]
    rcases hs with rfl | rfl <;> simp [hq, abs_mul, abs_div, abs_of_pos (by linarith : 0 < ρ)] <;>
      nlinarith
  refine ⟨(q, z), ⟨hqh, abs_le.1 hz1⟩, ?_⟩
  have hbt : barTurn (q, z) = ⟨8 * (L - 1 / 2), w.2⟩ := by
    have : (⟨8 * (q.im / q.re), -2 * (|q.re| - 2)⟩ : ℂ) = v := by
      rw [hqd, hqre]
      apply Complex.ext <;> simp [hρdef] <;> ring
    rw [barTurn, this, hv, turn_turn, add_neg_cancel, turn_zero]
  have hclamp : clampUnit q.re = s := by
    rcases hs with rfl | rfl
    · exact clampUnit_of_one_le (by simp [hq]; linarith)
    · rw [show q.re = -ρ by simp [hq], clampUnit_neg, clampUnit_of_one_le (by linarith)]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [archMap, hbt, hclamp, Complex.smul_re, smul_eq_mul]
    rw [show 1 / 2 + 8 * (L - 1 / 2) / 8 = L by ring, mul_sub, mul_one, hzL, hsre]
    congr 1
    linarith
  · simp only [archMap, hbt, hclamp, Complex.smul_im, smul_eq_mul]
    have hL0 : (3 : ℝ) * L ≠ 0 := by linarith
    rw [show 1 / 2 + 8 * (L - 1 / 2) / 8 = L by ring, hzdef, mul_div_cancel₀ _ hL0]
    rcases hs with rfl | rfl <;> ring
  · simp [archMap, hbt]

/-- An arch meets the ring only at its feet. -/
theorem abs_eq_one_of_archMap_mem_rimBody {y : ℂ × ℝ} (h : y ∈ barBody)
    (h' : archMap y ∈ rimBody) : |y.2| = 1 := by
  obtain ⟨⟨hL, -⟩, hr, -⟩ := abs_archMap h
  have h3 := (rimNorm_le_iff.1 h'.1.2).1
  rw [hr] at h3
  exact le_antisymm (abs_le.2 h.2) (by nlinarith)

theorem ringMap_neg (q : ℂ) (z : ℝ) :
    ringMap (-q, z) = (-(ringMap (q, z)).1, (ringMap (q, z)).2) := by
  have hc : cross (-q, z) = cross (q, z) := by simp [cross]
  simp only [ringMap, shift_neg, hc, sectionMap, turnAngle_neg, squareNorm_neg, rimScale, smul_neg]
  simp [rimNorm]

theorem archMap_neg (q : ℂ) (z : ℝ) :
    archMap (-q, z) = (-(archMap (q, z)).1, (archMap (q, z)).2) := by
  simp [archMap, barTurn, clampUnit_neg, neg_div_neg_eq]

/-- **The ends of the bars go to the feet of the arches.** -/
theorem ringMap_eq_archMap {q : ℂ} {z : ℝ} (hq : q ∈ closedHoles) (hz : z = 1 ∨ z = -1) :
    ringMap (q, z) = archMap (q, z) := by
  wlog hre : 0 ≤ q.re generalizing q
  · have := this (neg_mem_closedHoles hq) (by simp; linarith)
    rw [ringMap_neg, archMap_neg, Prod.mk.injEq, neg_inj] at this
    exact Prod.ext this.1 this.2
  obtain ⟨hN, h1, h2⟩ := squareNorm_of_mem_closedHoles hq
  rw [abs_of_nonneg hre] at hN h1 h2
  have hre0 : q.re ≠ 0 := by linarith
  set t := q.im / q.re with ht
  have him : q.im = t * q.re := by rw [ht, div_mul_cancel₀ _ hre0]
  have ht' : |t| ≤ 1 / 8 := by
    rw [ht, abs_div, abs_of_nonneg hre, div_le_iff₀ (by linarith)]
    have := hq.2
    rw [abs_of_nonneg hre] at this
    linarith
  obtain ⟨hta, htb⟩ := abs_le.1 ht'
  have hroom : roomFactor q.re = 1 := by
    have := hq.1
    rw [abs_of_nonneg hre] at this
    rw [roomFactor, clampUnit_of_one_le (by linarith), abs_of_nonneg hre, one_mul,
      min_eq_left (by linarith), max_eq_right zero_le_one]
  have hline : lineFactor q = q.re := by
    have := hq.2
    rw [abs_of_nonneg hre] at this
    rw [lineFactor, abs_of_nonneg hre, min_eq_left (by linarith), max_eq_right hre]
  set q1 : ℂ := ⟨q.re, q.re * (t + z / 2)⟩ with hq1
  have hs : shift z q = q1 := by
    apply Complex.ext <;> simp [shift, hq1, hroom, hline, him]
    ring
  have habs : 3 / 8 ≤ |t + z / 2| ∧ |t + z / 2| ≤ 5 / 8 := by
    rcases hz with rfl | rfl
    · rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hq1N : squareNorm q1 = q.re := by
    rw [squareNorm_eq_abs_re (by
      show |q.re * (t + z / 2)| ≤ |q.re|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith))]
    exact abs_of_nonneg hre
  have hang : turnAngle q1 = -(π / 2) * z := by
    rw [turnAngle, hq1N, show 8 * (q1.re * q1.im) / q.re ^ 2 = 8 * (t + z / 2) by
      simp [hq1]; field_simp]
    rcases hz with rfl | rfl
    · rw [clampUnit_of_one_le (by linarith)]
    · rw [show 8 * (t + -1 / 2) = -(-(8 * (t + -1 / 2))) by ring, clampUnit_neg,
        clampUnit_of_one_le (by linarith)]
  have hx : |q.re - 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hsec : sectionMap q1 (cross (q, z)) = ⟨1, -2 * z * (q.re - 2)⟩ := by
    rw [sectionMap, hang]
    have hc : cross (q, z) = ⟨q.re - 2, z⟩ := by simp [cross, hN]
    rw [hc]
    rcases hz with rfl | rfl
    · rw [mul_one, turn_neg_pi_div_two, show -(Complex.I * (⟨q.re - 2, 1⟩ : ℂ)) =
        ⟨1, -(q.re - 2)⟩ by apply Complex.ext <;> simp, stretch_two_right (by rwa [abs_neg])]
      apply Complex.ext <;> simp
      ring
    · rw [mul_neg_one, neg_neg, turn_pi_div_two, show Complex.I * (⟨q.re - 2, -1⟩ : ℂ) =
        ⟨1, q.re - 2⟩ by apply Complex.ext <;> simp, stretch_two_right hx]
      apply Complex.ext <;> simp
  have hbar : barTurn (q, z) = ⟨z * (8 * t), -2 * z * (q.re - 2)⟩ := by
    rw [barTurn, abs_of_nonneg hre, ← ht]
    rcases hz with rfl | rfl
    · rw [sub_self, zero_mul, turn_zero]
      apply Complex.ext <;> simp
    · rw [show (1 - (-1 : ℝ)) * (π / 2) = π by ring, turn_pi]
      apply Complex.ext <;> simp
  have hscale : rimScale ((3 / q.re) • q1) = (⟨3, 3 * (t + z / 2)⟩ : ℂ) := by
    have e : (3 / q.re) • q1 = (⟨3, 3 * (t + z / 2)⟩ : ℂ) := by
      apply Complex.ext <;> simp [hq1] <;> field_simp
    rw [e, rimScale]
    have h3 : |3 * (t + z / 2)| ≤ 15 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    rw [squareNorm_eq_abs_re (q := (⟨3, 3 * (t + z / 2)⟩ : ℂ)) (by simp; linarith), rimNorm,
      max_eq_left (by simp; linarith), div_self (by simp), one_smul]
  refine Prod.ext ?_ ?_
  · show rimScale (((2 + (sectionMap (shift z q) (cross (q, z))).re) / squareNorm q) •
      shift z q) = _
    rw [hs, hsec, hN, show ((2 : ℝ) + 1) = 3 by norm_num, hscale]
    simp only [archMap, hbar, clampUnit_of_one_le (by linarith : 1 ≤ q.re), one_smul]
    apply Complex.ext <;> rcases hz with rfl | rfl <;> simp <;> ring
  · show (sectionMap (shift z q) (cross (q, z))).im = (barTurn (q, z)).im
    rw [hs, hsec, hbar]

theorem squareNorm_barArg_lt_iff {y : ℂ × ℝ} (h : y.1 ∈ closedHoles) :
    squareNorm (⟨8 * (y.1.im / y.1.re), -2 * (|y.1.re| - 2)⟩ : ℂ) < 1 ↔ y.1 ∈ openHoles := by
  obtain ⟨-, h1, -⟩ := squareNorm_of_mem_closedHoles h
  have hpos : 0 < |y.1.re| := by linarith
  rw [squareNorm_lt_iff]
  simp only [abs_mul, abs_div, abs_neg, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  rw [← lt_div_iff₀' (by norm_num : (0 : ℝ) < 8), div_lt_iff₀ hpos,
    ← lt_div_iff₀' two_pos, and_comm]
  exact and_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

/-- The points of the bars that go inside are those over the open holes. -/
theorem archMap_mem_archInterior_iff {y : ℂ × ℝ} (h : y ∈ barBody) :
    archMap y ∈ archInterior ↔ y.1 ∈ openHoles := by
  obtain ⟨⟨hL, hL'⟩, hr, hi⟩ := abs_archMap h
  have hz : |y.2| ≤ 1 := abs_le.2 h.2
  have h3 : 3 ≤ |(archMap y).1.re| := by rw [hr]; nlinarith
  have hs : |(archMap y).1.re| + |(archMap y).1.im| = 3 + 3 * (1 / 2 + (barTurn y).re / 8) := by
    rw [hr, hi]; ring
  rw [← squareNorm_barArg_lt_iff h.1,
    ← squareNorm_turn ((1 - y.2) * (π / 2)) ⟨8 * (y.1.im / y.1.re), -2 * (|y.1.re| - 2)⟩,
    squareNorm_lt_iff]
  show (1 < _ ∧ _ < _ ∧ _ < _ ∧ ¬ _) ∧ (barTurn y).im ∈ Ioo (-1 : ℝ) 1 ↔
    |(barTurn y).re| < 1 ∧ |(barTurn y).im| < 1
  rw [mem_Ioo, ← abs_lt, hs]
  refine and_congr_left' ⟨fun ⟨_, _, hhi, hlo⟩ => ?_, fun hw => ?_⟩
  · have : 33 / 8 < 3 + 3 * (1 / 2 + (barTurn y).re / 8) := not_le.1 fun h' => hlo ⟨h3, h'⟩
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · obtain ⟨ha, hb⟩ := abs_lt.1 hw
    refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_, by linarith,
      fun hn => by linarith [hn.2]⟩
    rw [hi]
    nlinarith [abs_nonneg y.2]

/-- The points of the square solid torus that go inside are its inner points and the open ends
of the bars. -/
theorem ringMap_mem_archInterior_iff {y : ℂ × ℝ} (h : y ∈ ringBody) :
    ringMap y ∈ archInterior ↔
      squareNorm (cross y) < 1 ∨ |y.2| = 1 ∧ y.1 ∈ openHoles := by
  obtain ⟨hM, hN⟩ := rimNorm_ringMap h
  have hw : ringMap y ∈ rimBody := image_ringMap ▸ mem_image_of_mem _ h
  constructor
  · intro hi
    refine (lt_or_eq_of_le (show squareNorm (cross y) ≤ 1 from h)).imp_right fun he => ?_
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hi
    have h3' : rimNorm (ringMap y).1 = 3 := by
      refine le_antisymm hw.1.2 (not_lt.1 fun hlt => ?_)
      refine (squareNorm_lt_iff (q := (⟨rimNorm (ringMap y).1 - 2, (ringMap y).2⟩ : ℂ)).2
        ⟨?_, abs_lt.2 h5⟩).ne (hN.trans he)
      exact abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩
    have hre : |(ringMap y).1.re| = 3 := by
      refine le_antisymm (rimNorm_le_iff.1 hw.1.2).1 (not_lt.1 fun hlt => ?_)
      exact (rimNorm_lt_iff.2 ⟨hlt, by linarith⟩).ne h3'
    have harch : ringMap y ∈ archMap '' barBody := image_archMap.symm ▸
      ⟨hre.ge, ⟨(not_le.1 fun h' => h4 ⟨hre.ge, h'⟩).le, h3.le⟩, hw.2⟩
    obtain ⟨b, hb, hby⟩ := harch
    have hz := abs_eq_one_of_archMap_mem_rimBody hb (hby ▸ hw)
    have hby' : ringMap b = ringMap y := by
      rw [← hby]
      exact ringMap_eq_archMap hb.1 ((abs_eq zero_le_one).1 hz)
    obtain rfl := injOn_ringMap (barBody_subset_ringBody hb) h hby'
    exact ⟨hz, (archMap_mem_archInterior_iff hb).1 (hby ▸ ⟨⟨h1, h2, h3, h4⟩, h5⟩)⟩
  · rintro (he | ⟨hz, hq⟩)
    · obtain ⟨ha, hb⟩ := squareNorm_lt_iff.1 (hN.trans_lt he)
      obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
      simp at ha1 ha2
      obtain ⟨h1, h2⟩ := rimNorm_lt_iff.1 (by linarith : rimNorm (ringMap y).1 < 3)
      exact ⟨⟨by linarith, by linarith, by linarith, fun hn => by linarith [hn.1]⟩, abs_lt.1 hb⟩
    · have hb : y ∈ barBody :=
        ⟨openHoles_subset_closedHoles hq, abs_le.1 hz.le⟩
      rw [show y = (y.1, y.2) from rfl,
        ringMap_eq_archMap hb.1 ((abs_eq zero_le_one).1 hz), archMap_mem_archInterior_iff hb]
      exact hq

end HandleCalculus.DiagramModels

end
