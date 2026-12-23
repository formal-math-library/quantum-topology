/-
The regions about the circles in the middle of a slide.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.MiddleMap
import Canon.Lemmas.FloerAnalysis.HS.SlideBase

/-!
# Round regions and the inversion of a slide

Open pants and open annuli bounded by round circles with real centres are connected.  The
inversion that exchanges two circles with interlaced diameters carries the circles a little inside
the lens of the two to circles a little outside their union, and exchanges the sides of both.

## Main results

* `FloerAnalysis.HS.isPreconnected_roundAnnulus`, `PantsShape.isPreconnected_openPants`.
* `FloerTheory.AbsoluteGrading.exists_flipMargin`, `flip_circle_spec`: the circles near the lens.
-/

open scoped Topology
open Set Function Filter

noncomputable section

namespace FloerAnalysis.HS

/-- An open annulus between nested round circles is connected. -/
theorem isPreconnected_roundAnnulus {p a b q : ℝ} (hpa : p < a) (hab : a < b) (hbq : b < q) :
    IsPreconnected {z : ℂ | roundForm p q z < 0 ∧ 0 < roundForm a b z} := by
  have hm : ((a + b) / 2 - p) * ((a + b) / 2 - q) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hm' : ((a + b) / 2 - a) * ((a + b) / 2 - b) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h := (euler_two_discs_sdiff hm hm hm' hm' fun z hz =>
    ⟨roundForm_neg_of_nested hpa hab.le hbq (hz.elim id id),
      roundForm_neg_of_nested hpa hab.le hbq (hz.elim id id)⟩).1
  convert h using 1
  ext z
  simp only [mem_ofPred_eq]
  tauto

namespace PantsShape

variable (p : PantsShape)

/-- **The open pants are connected.** -/
theorem isPreconnected_openPants :
    IsPreconnected {z : ℂ | roundForm p.outLeft p.outRight z < 0 ∧
      0 < roundForm p.oldLeft p.oldRight z ∧ 0 < roundForm p.keptLeft p.keptRight z} := by
  have := p.outLeft_lt; have := p.old_lt; have := p.oldRight_lt
  have := p.kept_lt; have := p.keptRight_lt
  set x₀ : ℂ := (((p.oldRight + p.keptLeft) / 2 : ℝ) : ℂ)
  refine isPreconnected_of_forall x₀ fun z ⟨h1, h2, h3⟩ => ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (p.keptLeft - p.oldRight) / 2 ∧
      t < (p.oldLeft - p.outLeft) / 2 ∧ t < (p.outRight - p.keptRight) / 2 ∧
      roundForm (p.outLeft + t) (p.outRight - t) z < 0 ∧
      0 < roundForm (p.oldLeft - t) (p.oldRight + t) z ∧
      0 < roundForm (p.keptLeft - t) (p.keptRight + t) z := by
    refine nhdsWithin_le_nhds ?_
    have hc : ∀ a b σ : ℝ, Continuous fun t : ℝ => roundForm (a + σ * t) (b - σ * t) z :=
      fun a b σ => by simp only [roundForm_eq]; fun_prop
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < (p.keptLeft - p.oldRight) / 2 by linarith),
      eventually_lt_nhds (show (0 : ℝ) < (p.oldLeft - p.outLeft) / 2 by linarith),
      eventually_lt_nhds (show (0 : ℝ) < (p.outRight - p.keptRight) / 2 by linarith),
      ((hc p.outLeft p.outRight 1).tendsto 0).eventually (gt_mem_nhds (by simpa using h1)),
      ((hc p.oldLeft p.oldRight (-1)).tendsto 0).eventually (lt_mem_nhds (by simpa using h2)),
      ((hc p.keptLeft p.keptRight (-1)).tendsto 0).eventually (lt_mem_nhds (by simpa using h3))]
      with t e1 e2 e3 e4 e5 e6
    simp only [one_mul] at e4
    simp only [neg_mul, one_mul, ← sub_eq_add_neg, sub_neg_eq_add] at e5 e6
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  obtain ⟨t, ⟨g1, g2, g3, g4, g5, g6⟩, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  replace ht : 0 < t := ht
  let q : PantsShape :=
    { outLeft := p.outLeft + t
      oldLeft := p.oldLeft - t
      oldRight := p.oldRight + t
      keptLeft := p.keptLeft - t
      keptRight := p.keptRight + t
      outRight := p.outRight - t
      outLeft_lt := by linarith
      old_lt := by linarith
      oldRight_lt := by linarith
      kept_lt := by linarith
      keptRight_lt := by linarith }
  refine ⟨q.pants, fun u hu => ?_, ?_, ⟨g4.le, g5.le, g6.le⟩, isPreconnected_pants q⟩
  · obtain ⟨u1, u2, u3⟩ := hu
    simp only [q] at u1 u2 u3
    have e1 := roundForm_sub_add (p.outLeft + t) (p.outRight - t) t u
    have e2 := roundForm_sub_add p.oldLeft p.oldRight t u
    have e3 := roundForm_sub_add p.keptLeft p.keptRight t u
    rw [add_sub_cancel_right, sub_add_cancel] at e1
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · simp only [x₀, pants, roundPants, q, mem_ofPred_eq, roundForm_eq, Complex.ofReal_re,
      Complex.ofReal_im]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end PantsShape

end FloerAnalysis.HS

namespace FloerTheory.AbsoluteGrading

open FloerAnalysis.HS (roundForm roundForm_eq roundForm_neg_of_nested)

variable {a c b d : ℝ}

/-- The inversion of the axis is an involution off the pole, and keeps each side of it. -/
theorem flipReal_spec (hκ : 0 < flipScale a c b d) {x : ℝ} (hx : x ≠ flipPole a c b d) :
    flipReal a c b d (flipReal a c b d x) = x ∧
      (x < flipPole a c b d → flipReal a c b d x < flipPole a c b d) ∧
      (flipPole a c b d < x → flipPole a c b d < flipReal a c b d x) := by
  have hx' := sub_ne_zero.2 hx
  refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;> unfold flipReal
  · have := hκ.ne'
    rw [add_sub_cancel_left]
    field_simp
    ring
  · linarith [div_neg_of_pos_of_neg hκ (show x - flipPole a c b d < 0 by linarith)]
  · linarith [div_pos hκ (show 0 < x - flipPole a c b d by linarith)]

/-- On each side of the pole the inversion of the axis decreases. -/
theorem flipReal_lt (hκ : 0 < flipScale a c b d) {x y : ℝ} (hxy : x < y)
    (h : y < flipPole a c b d ∨ flipPole a c b d < x) :
    flipReal a c b d y < flipReal a c b d x := by
  set p := flipPole a c b d
  have hpos : 0 < (x - p) * (y - p) := by
    rcases h with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  have e : flipReal a c b d x - flipReal a c b d y =
      flipScale a c b d * (y - x) / ((x - p) * (y - p)) := by
    have h1 : x - p ≠ 0 := left_ne_zero_of_mul hpos.ne'
    have h2 : y - p ≠ 0 := right_ne_zero_of_mul hpos.ne'
    simp only [flipReal, show flipPole a c b d = p from rfl]
    field_simp
    ring
  have := div_pos (mul_pos hκ (sub_pos.2 hxy)) hpos
  linarith

/-- The inversion exchanges the sides of a circle about the pole and of its image. -/
theorem roundForm_flipMap_iff (hκ : 0 < flipScale a c b d) {x y : ℝ}
    (hx : x < flipPole a c b d) (hy : flipPole a c b d < y) {z : ℂ}
    (hz : z ≠ flipPole a c b d) :
    (roundForm (flipReal a c b d x) (flipReal a c b d y) (flipMap a c b d z) < 0 ↔
        0 < roundForm x y z) ∧
      (0 < roundForm (flipReal a c b d x) (flipReal a c b d y) (flipMap a c b d z) ↔
        roundForm x y z < 0) ∧
      (roundForm (flipReal a c b d x) (flipReal a c b d y) (flipMap a c b d z) = 0 ↔
        roundForm x y z = 0) := by
  obtain ⟨ex, hx', -⟩ := flipReal_spec hκ hx.ne
  obtain ⟨ey, -, hy'⟩ := flipReal_spec hκ hy.ne'
  have hn : 0 < Complex.normSq (z - flipPole a c b d) :=
    Complex.normSq_pos.2 (sub_ne_zero.2 hz)
  have e := roundForm_flipMap (a := a) (c := c) (b := b) (d := d) (hx' hx).ne (hy' hy).ne' hz
  rw [ex, ey] at e
  have hk : (flipReal a c b d x - flipPole a c b d) *
      (flipReal a c b d y - flipPole a c b d) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [hx' hx]) (by linarith [hy' hy])
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> nlinarith

/-- **The margin.**  Circles inside the lens near the ends of its diameter hold the pole, and
their images lie within given bounds. -/
theorem exists_flipMargin (hac : a < c) (hcb : c < b) (hbd : b < d) {L R : ℝ} (hL : L < a)
    (hR : d < R) :
    ∃ ε > 0, ∀ t ∈ Ioc 0 (2 * ε), c + t < flipPole a c b d ∧ flipPole a c b d < b - t ∧
      L < flipReal a c b d (c + t) ∧ flipReal a c b d (c + t) < a ∧
      d < flipReal a c b d (b - t) ∧ flipReal a c b d (b - t) < R := by
  obtain ⟨hp1, hp2, hκ, -⟩ := flipPole_spec hac hcb hbd
  obtain ⟨-, ec, eb, -⟩ := flipReal_ends hac hcb hbd
  have hcont : ∀ {x : ℝ}, x ≠ flipPole a c b d → ContinuousAt (flipReal a c b d) x := fun hx =>
    continuousAt_const.add
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hx))
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), c + t < flipPole a c b d ∧ L < flipReal a c b d (c + t) := by
    have h : ∀ᶠ x in 𝓝 c, x < flipPole a c b d ∧ L < flipReal a c b d x :=
      (eventually_lt_nhds hp1).and
        ((hcont hp1.ne).eventually (lt_mem_nhds (by rw [ec]; exact hL)))
    exact nhdsWithin_le_nhds (((continuous_const_add c).tendsto' 0 c (add_zero c)).eventually h)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), flipPole a c b d < b - t ∧ flipReal a c b d (b - t) < R := by
    have h : ∀ᶠ x in 𝓝 b, flipPole a c b d < x ∧ flipReal a c b d x < R :=
      (eventually_gt_nhds hp2).and
        ((hcont hp2.ne').eventually (gt_mem_nhds (by rw [eb]; exact hR)))
    exact nhdsWithin_le_nhds (((continuous_sub_left b).tendsto' 0 b (sub_zero b)).eventually h)
  obtain ⟨T, ⟨⟨t1, t2⟩, t3, t4⟩, hT⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  replace hT : 0 < T := hT
  refine ⟨T / 2, by linarith, fun t ⟨ht0, ht⟩ => ?_⟩
  rw [mul_div_cancel₀ T two_ne_zero] at ht
  have hc : flipReal a c b d (c + T) ≤ flipReal a c b d (c + t) := by
    rcases ht.lt_or_eq with h | rfl
    · exact (flipReal_lt hκ (by linarith) (Or.inl t1)).le
    · rfl
  have hb : flipReal a c b d (b - t) ≤ flipReal a c b d (b - T) := by
    rcases ht.lt_or_eq with h | rfl
    · exact (flipReal_lt hκ (by linarith) (Or.inr t3)).le
    · rfl
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, by linarith⟩
  · calc _ < flipReal a c b d c := flipReal_lt hκ (by linarith) (Or.inl (by linarith))
      _ = a := ec
  · calc d = flipReal a c b d b := eb.symm
      _ < _ := flipReal_lt hκ (by linarith) (Or.inr (by linarith))

/-- **A circle inside the lens.**  It is inside both circles, and its image is outside both. -/
theorem flip_circle_spec (hac : a < c) (hcb : c < b) (hbd : b < d) {t : ℝ} (ht : 0 < t)
    (htc : c + t < flipPole a c b d) (htb : flipPole a c b d < b - t) {z : ℂ}
    (hz : roundForm (c + t) (b - t) z = 0) :
    z ≠ flipPole a c b d ∧ roundForm a b z < 0 ∧ roundForm c d z < 0 ∧
      0 < roundForm a b (flipMap a c b d z) ∧ 0 < roundForm c d (flipMap a c b d z) ∧
      roundForm (flipReal a c b d (c + t)) (flipReal a c b d (b - t)) (flipMap a c b d z) = 0 := by
  obtain ⟨hp1, hp2, hκ, -⟩ := flipPole_spec hac hcb hbd
  obtain ⟨ea, ec, eb, ed⟩ := flipReal_ends hac hcb hbd
  have hne : z ≠ flipPole a c b d := fun h => by
    rw [h, roundForm_eq] at hz
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hz
    nlinarith
  have hO : roundForm a b z < 0 :=
    roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) hz.le
  have hC : roundForm c d z < 0 :=
    roundForm_neg_of_nested (by linarith) (by linarith) (by linarith) hz.le
  have h1 := (roundForm_flipMap_iff hκ hp1 (show flipPole a c b d < d by linarith) hne).2.1.2 hC
  have h2 := (roundForm_flipMap_iff hκ (show a < flipPole a c b d by linarith) hp2 hne).2.1.2 hO
  rw [ec, ed] at h1
  rw [ea, eb] at h2
  exact ⟨hne, hO, hC, h1, h2, (roundForm_flipMap_iff hκ htc htb hne).2.2.2 hz⟩

end FloerTheory.AbsoluteGrading
