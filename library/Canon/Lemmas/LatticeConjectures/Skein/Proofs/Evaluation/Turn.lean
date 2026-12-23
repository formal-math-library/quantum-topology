/-
The turns that the cut of a ring puts between a state and its probe.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Fold
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Turns between the two layers

After a ring is cut, a leg of the state turns round into the leg of its probe along the image of
an arc of the box of the edge. In the coordinates of the vertex, extended along the leg, the turn
bulges sideways. Straightening the bulge keeps it a framed embedded curve; afterwards it lies in
a plane and circles the axis `(y, z) = (1 / 2, 3 / 8)` through the body of the vertex.

## Main definitions

* `LatticeConjectures.Skein.turnPlace`, `LatticeConjectures.Skein.turnAngle`,
  `LatticeConjectures.Skein.turnProfile`: the second coordinate of the arc of a cut, the angle
  of a turn and its coordinates `y`, `z`.
* `LatticeConjectures.Skein.turnCurve`, `LatticeConjectures.Skein.turnFraming`: the stages.

## Main results

* `LatticeConjectures.Skein.turnProfile_injective`: the turn is embedded.
* `LatticeConjectures.Skein.linearIndependent_turn`: the stages are framed curves.
* `LatticeConjectures.Skein.turnProfile_moment_pos`: the turn circles the axis.
-/

open Set RibbonGraphB Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The second coordinate of the arc of a cut in the box of its edge. -/
def turnPlace (s : ℝ) : ℝ :=
  1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2

/-- The angle of a turn. -/
def turnAngle (s : ℝ) : ℝ :=
  foldAngle (turnPlace s)

/-- The coordinates `y`, `z` of a turn. -/
def turnProfile (s : ℝ) : ℝ × ℝ :=
  (5 / 2 + arcHeight s / 4, 3 / 8 + 3 / 8 * sin (turnAngle s))

/-- The turn at the leg at `L`, bulging to the side `σ`, straightened by the share `l`. -/
def turnCurve (σ L l s : ℝ) : ℝ × ℝ × ℝ :=
  (L + (1 - l) * σ * (3 / 32 * cos (turnAngle s)), turnProfile s)

/-- The framing of a stage of a turn: from inwards round the bulge to inwards round the axis. -/
def turnFraming (σ l s : ℝ) : ℝ × ℝ × ℝ :=
  (-((1 - l) * σ * cos (turnAngle s) / 4), -(l * (2 + arcHeight s / 4)),
    -((1 - 5 / 8 * l) * sin (turnAngle s)))

/-- The angle of a turn is smooth. -/
theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  contDiff_foldAngle.comp (contDiff_const.add ((contDiff_smoothStep _ _).div_const _))

/-- The stages are smooth in the share and the parameter. -/
theorem contDiff_turnCurve (σ L : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => turnCurve σ L p.1 p.2 := by
  have := contDiff_turnAngle
  have := contDiff_arcHeight
  unfold turnCurve turnProfile
  fun_prop

/-- The framings are smooth in the share and the parameter. -/
theorem contDiff_turnFraming (σ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => turnFraming σ p.1 p.2 := by
  have := contDiff_turnAngle
  have := contDiff_arcHeight
  unfold turnFraming
  fun_prop

/-- A turn runs between the angles of the two layers. -/
theorem turnAngle_mem (s : ℝ) : turnAngle s ∈ Icc (-(π / 2)) (π / 2) := by
  have h0 : (0 : ℝ) ≤ smoothStep (1 / 3) (2 / 3) s := smoothTransition.nonneg _
  have h1 : smoothStep (1 / 3) (2 / 3) s ≤ 1 := smoothTransition.le_one _
  rw [← foldAngle_quarter.1, ← foldAngle_quarter.2]
  exact ⟨foldAngle_strictMono.monotone (by rw [turnPlace]; linarith),
    foldAngle_strictMono.monotone (by rw [turnPlace]; linarith)⟩

/-- Up to the middle a turn is below the axis, after it above. -/
theorem turnAngle_sign (s : ℝ) :
    (s < 1 / 2 → turnAngle s < 0) ∧ (1 / 2 < s → 0 < turnAngle s) ∧ turnAngle (1 / 2) = 0 := by
  have hz : foldAngle (1 / 2) = 0 := by norm_num [foldAngle]
  have hstep : ∀ x : ℝ, x < 1 / 2 → smoothStep (1 / 3) (2 / 3) x < 1 / 2 := fun x hx =>
    Real.smoothTransition_lt_half (by rw [div_lt_iff₀ (by norm_num)]; linarith)
  have hsymm : ∀ x : ℝ, smoothStep (1 / 3) (2 / 3) (1 - x) = 1 - smoothStep (1 / 3) (2 / 3) x :=
    fun x => by
      rw [smoothStep, smoothStep, ← Real.smoothTransition_one_sub]
      ring_nf
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [← hz]
    exact foldAngle_strictMono (by rw [turnPlace]; linarith [hstep s h])
  · rw [← hz]
    refine foldAngle_strictMono ?_
    have := hstep (1 - s) (by linarith)
    rw [hsymm] at this
    rw [turnPlace]
    linarith
  · have := hsymm (1 / 2)
    norm_num at this
    rw [turnAngle, ← hz]
    exact congrArg foldAngle (by rw [turnPlace]; norm_num; linarith)

/-- The layer coordinate of a turn lies between the layers, with the sign of the angle. -/
theorem sin_turnAngle_sign (s : ℝ) :
    (s < 1 / 2 → sin (turnAngle s) < 0) ∧ (1 / 2 < s → 0 < sin (turnAngle s)) := by
  obtain ⟨h1, h2, -⟩ := turnAngle_sign s
  obtain ⟨h3, h4⟩ := turnAngle_mem s
  exact ⟨fun h => sin_neg_of_neg_of_neg_pi_lt (h1 h) (by linarith [pi_pos]),
    fun h => sin_pos_of_pos_of_lt_pi (h2 h) (by linarith [pi_pos])⟩

/-- Along a turn the cosine of the angle and the speed of the angle are not negative. -/
theorem deriv_turnAngle_nonneg (s : ℝ) : 0 ≤ deriv turnAngle s ∧ 0 ≤ cos (turnAngle s) :=
  ⟨(foldAngle_strictMono.monotone.comp fun a b h => by
      simp only [turnPlace]
      linarith [monotone_smoothStep (show (1 / 3 : ℝ) < 2 / 3 by norm_num) h]).deriv_nonneg,
    cos_nonneg_of_mem_Icc (turnAngle_mem s)⟩

/-- The speed of the layer coordinate at the middle is positive. -/
theorem deriv_turnAngle_half_pos : 0 < deriv turnAngle (1 / 2) := by
  have h := (hasDerivAt_foldAngle (turnPlace (1 / 2))).comp (1 / 2)
    ((((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp) (1 / 2)).hasDerivAt.div_const
      2).const_add (1 / 4))
  rw [show deriv turnAngle (1 / 2) = _ from h.deriv]
  have := deriv_smoothStep_midpoint_pos (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
  norm_num at this
  positivity

/-- The velocity of the profile of a turn. -/
theorem hasDerivAt_turnProfile (s : ℝ) :
    HasDerivAt turnProfile
      (deriv arcHeight s / 4, 3 / 8 * (cos (turnAngle s) * deriv turnAngle s)) s :=
  (((hasDerivAt_arcHeight s).differentiableAt.hasDerivAt.div_const 4).const_add (5 / 2)).prodMk
    ((((contDiff_turnAngle.differentiable (by simp)) s).hasDerivAt.sin.const_mul
      (3 / 8)).const_add (3 / 8))

/-- The profile is injective. -/
theorem turnProfile_injective : Function.Injective turnProfile := by
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h1' : arcHeight a = arcHeight b := by linarith
  have h2' : sin (turnAngle a) = sin (turnAngle b) := by linarith
  have hup : StrictMonoOn arcHeight (Iic (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_arcHeight.continuous.continuousOn
      fun x hx => deriv_arcHeight_pos (by simpa using hx)
  have hdown : StrictAntiOn arcHeight (Ici (1 / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Ici _) contDiff_arcHeight.continuous.continuousOn
      fun x hx => deriv_arcHeight_neg (by simpa using hx)
  have hzero : ∀ x : ℝ, x = 1 / 2 → sin (turnAngle x) = 0 := fun x hx => by
    rw [hx, (turnAngle_sign x).2.2, sin_zero]
  rcases le_or_gt a (1 / 2) with ha | ha <;> rcases le_or_gt b (1 / 2) with hb | hb
  · exact hup.injOn ha hb h1'
  · exfalso
    rcases ha.lt_or_eq with ha | ha
    · linarith [(sin_turnAngle_sign a).1 ha, (sin_turnAngle_sign b).2 hb]
    · linarith [hzero a ha, (sin_turnAngle_sign b).2 hb]
  · exfalso
    rcases hb.lt_or_eq with hb | hb
    · linarith [(sin_turnAngle_sign b).1 hb, (sin_turnAngle_sign a).2 ha]
    · linarith [hzero b hb, (sin_turnAngle_sign a).2 ha]
  · exact hdown.injOn ha.le hb.le h1'

/-- A turn circles the axis `(y, z) = (1 / 2, 3 / 8)` at positive speed. -/
theorem turnProfile_moment_pos (s : ℝ) :
    0 < (2 + arcHeight s / 4) * (3 / 8 * (cos (turnAngle s) * deriv turnAngle s)) -
      3 / 8 * sin (turnAngle s) * (deriv arcHeight s / 4) := by
  obtain ⟨hd, hc⟩ := deriv_turnAngle_nonneg s
  have hmid : deriv turnAngle s ≠ 0 → 0 < 2 + arcHeight s / 4 := fun hne => by
    have hsd : s ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
      by_contra hout
      apply hne
      have : smoothStep (1 / 3) (2 / 3) =ᶠ[nhds s] fun _ => smoothStep (1 / 3) (2 / 3) s := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hout
        rcases hout with h | h
        · filter_upwards [Iio_mem_nhds h] with x hx
          rw [smoothStep_of_le (by norm_num) hx.le, smoothStep_of_le (by norm_num) h.le]
        · filter_upwards [Ioi_mem_nhds h] with x hx
          rw [smoothStep_of_ge (by norm_num) hx.le, smoothStep_of_ge (by norm_num) h.le]
      have : turnAngle =ᶠ[nhds s] fun _ => turnAngle s :=
        this.mono fun x hx => by simp only [turnAngle, turnPlace, hx]
      rw [this.deriv_eq, deriv_const]
    have h0 : (0 : ℝ) ≤ smoothStep (1 / 3) (2 / 3) s := smoothTransition.nonneg _
    have h1 : smoothStep (1 / 3) (2 / 3) s ≤ 1 := smoothTransition.le_one _
    rw [arcHeight]
    nlinarith [hsd.1, hsd.2]
  have h1 : 0 ≤ (2 + arcHeight s / 4) * (3 / 8 * (cos (turnAngle s) * deriv turnAngle s)) := by
    by_cases hne : deriv turnAngle s = 0
    · simp [hne]
    · have := hmid hne
      positivity
  rcases lt_trichotomy s (1 / 2) with h | h | h
  · nlinarith [(sin_turnAngle_sign s).1 h, deriv_arcHeight_pos h]
  · subst h
    rw [(turnAngle_sign (1 / 2)).2.2, sin_zero, cos_zero]
    have := deriv_turnAngle_half_pos
    have := hmid deriv_turnAngle_half_pos.ne'
    simp only [mul_zero, zero_mul, sub_zero]
    positivity
  · nlinarith [(sin_turnAngle_sign s).2 h, deriv_arcHeight_neg h]

/-- Every stage is a framed curve. -/
theorem linearIndependent_turn {σ l : ℝ} (hσ : σ ≠ 0) (hl : l ∈ Icc (0 : ℝ) 1) (L : ℝ) (s : ℝ) :
    LinearIndependent ℝ ![deriv (turnCurve σ L l) s, turnFraming σ l s] := by
  have hx : HasDerivAt (fun s => L + (1 - l) * σ * (3 / 32 * cos (turnAngle s)))
      ((1 - l) * σ * (3 / 32 * (-sin (turnAngle s) * deriv turnAngle s))) s :=
    ((((contDiff_turnAngle.differentiable (by simp)) s).hasDerivAt.cos.const_mul (3 / 32)).const_mul
      ((1 - l) * σ)).const_add L
  have hd : HasDerivAt (turnCurve σ L l) _ s := hx.prodMk (hasDerivAt_turnProfile s)
  rw [hd.deriv, LinearIndependent.pair_iff]
  intro a b h
  obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := by
    simpa [turnFraming, Prod.ext_iff] using h
  obtain ⟨hD, hc⟩ := deriv_turnAngle_nonneg s
  have hm := turnProfile_moment_pos s
  have hk : 0 < 1 - 5 / 8 * l := by linarith [hl.2]
  -- the moment of the framing about the velocity, seen along the first coordinate
  set X := -(deriv arcHeight s / 4) * ((1 - 5 / 8 * l) * sin (turnAngle s)) +
    l * (2 + arcHeight s / 4) * (3 / 8 * (cos (turnAngle s) * deriv turnAngle s)) with hX
  have ha : a * X = 0 := by
    rw [hX]
    linear_combination
      -((1 - 5 / 8 * l) * sin (turnAngle s)) * e2 + l * (2 + arcHeight s / 4) * e3
  have hb : b * X = 0 := by
    rw [hX]
    linear_combination -(3 / 8 * (cos (turnAngle s) * deriv turnAngle s)) * e2 +
      (deriv arcHeight s / 4) * e3
  have hcase : X ≠ 0 ∨ s = 1 / 2 ∧ l = 0 := by
    have hsplit : X = l *
      ((2 + arcHeight s / 4) * (3 / 8 * (cos (turnAngle s) * deriv turnAngle s)) -
        3 / 8 * sin (turnAngle s) * (deriv arcHeight s / 4)) -
          (1 - l) * (sin (turnAngle s) * (deriv arcHeight s / 4)) := by rw [hX]; ring
    rcases lt_trichotomy s (1 / 2) with h' | h' | h'
    · refine Or.inl (ne_of_gt ?_)
      have := mul_neg_of_neg_of_pos ((sin_turnAngle_sign s).1 h')
        (show 0 < deriv arcHeight s / 4 by linarith [deriv_arcHeight_pos h'])
      rw [hsplit]
      rcases eq_or_lt_of_le hl.1 with rfl | hl0
      · linarith
      · nlinarith [mul_pos hl0 hm, mul_nonneg (sub_nonneg.2 hl.2) (neg_nonneg.2 this.le)]
    · by_cases hl0 : l = 0
      · exact Or.inr ⟨h', hl0⟩
      · refine Or.inl (ne_of_gt ?_)
        subst h'
        have hsin : sin (turnAngle (1 / 2)) = 0 := by rw [(turnAngle_sign (1/2)).2.2, sin_zero]
        rw [hsplit, hsin]
        simp only [zero_mul, mul_zero, sub_zero]
        rw [hsin] at hm
        simp only [mul_zero, zero_mul, sub_zero] at hm
        exact mul_pos (lt_of_le_of_ne hl.1 (Ne.symm hl0)) hm
    · refine Or.inl (ne_of_gt ?_)
      have := mul_neg_of_pos_of_neg ((sin_turnAngle_sign s).2 h')
        (show deriv arcHeight s / 4 < 0 by linarith [deriv_arcHeight_neg h'])
      rw [hsplit]
      rcases eq_or_lt_of_le hl.1 with rfl | hl0
      · linarith
      · nlinarith [mul_pos hl0 hm, mul_nonneg (sub_nonneg.2 hl.2) (neg_nonneg.2 this.le)]
  rcases hcase with hne | ⟨rfl, rfl⟩
  · exact ⟨(mul_eq_zero.1 ha).resolve_right hne, (mul_eq_zero.1 hb).resolve_right hne⟩
  · obtain ⟨-, -, hθ⟩ := turnAngle_sign (1 / 2)
    rw [hθ] at e1 e3
    simp only [sub_zero, one_mul, sin_zero, one_div, zero_mul, mul_zero, neg_zero, cos_zero,
      mul_one, zero_add, neg_eq_zero, mul_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false,
      add_zero, or_self, false_or] at e1 e3
    have ha0 : a = 0 := e3.resolve_right (by simpa using deriv_turnAngle_half_pos.ne')
    subst ha0
    exact ⟨rfl, by simpa [hσ] using e1⟩

end LatticeConjectures.Skein
