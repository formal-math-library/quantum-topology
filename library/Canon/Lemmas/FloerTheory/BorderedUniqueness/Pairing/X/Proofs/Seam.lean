/-
The seam between the picture of the diagonal piece and the punctured surface of a diagram.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Joined
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Push
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.SurfaceClosing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.PushOut

/-!
# The seam

In a represented manifold pushed off its boundary the punctured surface of the diagram and the
boundary torus without the origin, pushed out of the marked square, run out to one circle.  So
they sew to the surface of the diagram capped by the diagonal piece; the chart of the diagram at
its puncture is turned clockwise and puts the four ends on the axes.

## Main results

* `FloerTheory.BorderedUniqueness.exists_seam`: the seam and the sewn surface.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A map of the disc into a surface that is continuous and injective is a chart. -/
theorem exists_discChart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : ℂ → X}
    (hf : ContinuousOn f (ball 0 1)) (hi : InjOn f (ball 0 1)) :
    ∃ c : OpenPartialHomeomorph (univ : Set X) ℂ, c.target = ball 0 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ((c.symm z : (univ : Set X)) : X) = f z := by
  classical
  let G : ball (0 : ℂ) 1 → (univ : Set X) := fun z => ⟨f z, mem_univ _⟩
  have hG : IsOpenEmbedding G := by
    refine .of_continuous_injective_isOpenMap (hf.domRestrict.subtype_mk _)
      (fun z w e => Subtype.ext (hi z.2 w.2 (congrArg Subtype.val e))) fun O hO => ?_
    have hsub := Subtype.coe_image_subset (ball (0 : ℂ) 1) O
    have he : G '' O = Subtype.val ⁻¹' (f '' (Subtype.val '' O)) := by
      ext y
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [he]
    exact (Brouwer.isOpen_image_of_injOn_of_charts (rfl : Module.finrank ℝ ℂ = _)
      (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩)
      (fun y => ⟨chartAt ℂ y, mem_chart_source ℂ y⟩) (isOpen_ball.isOpenMap_subtype_val O hO)
      (hf.mono hsub) (hi.mono hsub)).preimage continuous_subtype_val
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  have : Nonempty (univ : Set X) := ⟨G ⟨0, mem_ball_self one_pos⟩⟩
  let j : OpenPartialHomeomorph (ball (0 : ℂ) 1) ℂ :=
    isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  refine ⟨(hG.toOpenPartialHomeomorph G).symm.trans j, ?_, fun z hz => ?_⟩
  · ext z
    simp [j]
  · have hj : j.symm z = ⟨z, hz⟩ := by
      rw [← j.left_inv (x := ⟨z, hz⟩) (mem_univ _)]
      rfl
    show f (j.symm z : ℂ) = f z
    rw [hj]

/-- The direction of the picture under a direction of the chart at the crossing of the axes. -/
def rimDir (u : Circle) : ℝ × ℝ :=
  (-(u : ℂ).im, -(u : ℂ).re)

/-- Its sup norm. -/
def rimSize (u : Circle) : ℝ :=
  max |(u : ℂ).im| |(u : ℂ).re|

/-- The point on the marked square in a direction. -/
def rimPoint (u : Circle) : ℝ × ℝ :=
  (1 / 4 / rimSize u) • rimDir u

theorem rimSize_spec (u : Circle) : 0 < rimSize u ∧ rimSize u ≤ 1 := by
  refine ⟨?_, max_le ((Complex.abs_im_le_norm _).trans u.norm_coe.le)
    ((Complex.abs_re_le_norm _).trans u.norm_coe.le)⟩
  by_contra h
  have h1 : |(u : ℂ).im| = 0 :=
    le_antisymm ((le_max_left _ _).trans (not_lt.1 h)) (abs_nonneg _)
  have h2 : |(u : ℂ).re| = 0 :=
    le_antisymm ((le_max_right _ _).trans (not_lt.1 h)) (abs_nonneg _)
  exact Circle.coe_ne_zero u (Complex.ext (abs_eq_zero.1 h2) (abs_eq_zero.1 h1))

theorem continuous_rimSize : Continuous rimSize :=
  ((Complex.continuous_im.comp continuous_subtype_val).abs).max
    (Complex.continuous_re.comp continuous_subtype_val).abs

theorem continuous_rimDir : Continuous rimDir :=
  ((Complex.continuous_im.comp continuous_subtype_val).neg).prodMk
    (Complex.continuous_re.comp continuous_subtype_val).neg

/-- The absolute distance to the nearest integer of a number in half a period. -/
theorem abs_sub_round_eq {a : ℝ} (ha : |a| ≤ 1 / 2) : |a - round a| = |a| := by
  rcases (abs_le.1 ha).2.eq_or_lt with h | h
  · subst h
    norm_num [round_eq]
  · rw [show round a = 0 by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> simp <;> linarith [(abs_le.1 ha).1], Int.cast_zero, sub_zero]

/-- A multiple of a direction inside half a period. -/
theorem dir_small {a : ℝ} (u : Circle) (ha : 0 ≤ a) (h : a * rimSize u < 1 / 2) :
    latticeDist (a • rimDir u) = a * rimSize u ∧ nearZero (a • rimDir u) = a • rimDir u := by
  have h1 : |a * -(u : ℂ).im| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg ha, abs_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) ha).trans_lt h
  have h2 : |a * -(u : ℂ).re| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg ha, abs_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) ha).trans_lt h
  have key : ∀ {c : ℝ}, |c| < 1 / 2 → round c = 0 := fun {c} hc => by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> simp <;> linarith [(abs_lt.1 hc).1, (abs_lt.1 hc).2]
  have e : nearZero (a • rimDir u) = a • rimDir u :=
    Prod.ext (show _ - (round (a * -(u : ℂ).im) : ℝ) = a * -(u : ℂ).im by
        rw [key h1, Int.cast_zero, sub_zero]; rfl)
      (show _ - (round (a * -(u : ℂ).re) : ℝ) = a * -(u : ℂ).re by
        rw [key h2, Int.cast_zero, sub_zero]; rfl)
  refine ⟨?_, e⟩
  rw [latticeDist_eq, e]
  show max |a * -(u : ℂ).im| |a * -(u : ℂ).re| = a * rimSize u
  rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg ha, rimSize, mul_max_of_nonneg _ _ ha]

/-- The points on the marked square. -/
theorem rimPoint_spec (u : Circle) :
    latticeDist (rimPoint u) = 1 / 4 ∧ nearZero (rimPoint u) = rimPoint u := by
  obtain ⟨hm, -⟩ := rimSize_spec u
  obtain ⟨h1, h2⟩ := dir_small u (a := 1 / 4 / rimSize u) (by positivity)
    (by rw [div_mul_cancel₀ _ hm.ne']; norm_num)
  exact ⟨h1.trans (div_mul_cancel₀ _ hm.ne'), h2⟩

/-- A direction is known from its point on the square, up to translations. -/
theorem rimPoint_injective {u v : Circle} (h : IsTranslate (rimPoint u) (rimPoint v)) : u = v := by
  have e := nearZero_eq h
  rw [(rimPoint_spec u).2, (rimPoint_spec v).2] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [rimPoint, rimDir, Prod.smul_mk, smul_eq_mul, mul_neg, neg_inj] at e1 e2
  have hu := u.normSq_coe
  have hv := v.normSq_coe
  rw [Complex.normSq_apply] at hu hv
  set a := 1 / 4 / rimSize u
  set b := 1 / 4 / rimSize v
  have ha : 0 < a := div_pos (by norm_num) (rimSize_spec u).1
  have hb : 0 < b := div_pos (by norm_num) (rimSize_spec v).1
  have hab : a = b := by
    refine (mul_self_inj_of_nonneg ha.le hb.le).1 ?_
    linear_combination -a * a * hu + b * b * hv + (a * (u : ℂ).im + b * (v : ℂ).im) * e1 +
      (a * (u : ℂ).re + b * (v : ℂ).re) * e2
  rw [hab] at e1 e2
  exact Circle.ext (Complex.ext (mul_left_cancel₀ hb.ne' e2) (mul_left_cancel₀ hb.ne' e1))

/-- The chart at the crossing of the axes. -/
theorem chartMap_axes (z : ℂ) : chartMap (Sum.inr 1) z = (-z.im / 4, -z.re / 4) := by
  simp [chartMap, pointScale, pointVector, curveOf, pointParam, curveCoord,
    show (Sum.inr 1 : PicturePoint) ≠ Sum.inr 0 by decide]
  constructor <;> ring

/-- A point of that chart at the radius `a` in the direction `u`. -/
theorem chartMap_axes_polar (a : ℝ) (u : Circle) :
    chartMap (Sum.inr 1) ((a : ℂ) * u) = (a / 4) • rimDir u := by
  rw [chartMap_axes]
  simp only [rimDir, Prod.smul_mk, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ext <;> ring

/-- Pushed out, the chart near its centre runs out to the marked square. -/
theorem pushOut_polar {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (u : Circle) :
    IsTranslate (pushOut ((a / 8) • rimDir u))
      (((1 / 4 + a * rimSize u / 208) / rimSize u) • rimDir u) := by
  obtain ⟨hm, hm1⟩ := rimSize_spec u
  have hle : a / 8 * rimSize u ≤ 1 / 8 := by nlinarith [ha.1, ha.2]
  obtain ⟨h1, h2⟩ := dir_small u (a := a / 8) (by linarith [ha.1]) (by linarith)
  have hp := pushOut_eq (x := (a / 8) • rimDir u) (by rw [h1]; nlinarith [ha.1])
    (by rw [h1]; linarith)
  rw [h1, h2, smul_smul] at hp
  have := ha.1.ne'
  convert hp using 2
  field_simp
  ring

/-- The direction of the chart at the puncture at a time of the boundary circle. -/
def timeDir (τ : ℝ) : Circle :=
  Circle.exp (2 * π * (τ + 1 / 8))

/-- The marked circle read in the picture. -/
theorem torusCoord_timeDir (τ : ℝ) :
    torusCoord (((1 / 2 : ℝ) : ℂ) * Complex.exp ((2 * π * τ : ℝ) * Complex.I)) =
      rimPoint (turnSide (timeDir τ)) := by
  set θ := 2 * π * τ
  have hr : (turnSide (timeDir τ) : ℂ).re = Real.sin (θ + π / 4) ∧
      (turnSide (timeDir τ) : ℂ).im = Real.cos (θ + π / 4) := by
    have he : (2 * π * (τ + 1 / 8)) = θ + π / 4 := by simp only [θ]; ring
    have hv : (timeDir τ : ℂ) = Complex.exp (((θ + π / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [timeDir, he, Circle.coe_exp]
    constructor <;>
      simp only [turnSide, hv, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] <;> ring
  have habs : ∀ a b : ℝ, |a + b| + |b - a| = 2 * max |a| |b| := fun a b => by
    rcases abs_cases (a + b) with h | h <;> rcases abs_cases (b - a) with h' | h' <;>
      rcases abs_cases a with h'' | h'' <;> rcases abs_cases b with h''' | h''' <;>
      rcases max_cases |a| |b| with h'''' | h'''' <;> linarith
  have hs := Real.sin_add θ (π / 4)
  have hc := Real.cos_add θ (π / 4)
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at hs hc
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  set c := Real.cos θ
  set s := Real.sin θ
  set C := Real.cos (θ + π / 4)
  set S := Real.sin (θ + π / 4)
  have hcs : |c| + |s| = √2 * max |C| |S| := by
    have e1 : c = √2 / 2 * (C + S) := by rw [hs, hc]; linear_combination (-c / 2) * h2
    have e2 : s = √2 / 2 * (S - C) := by rw [hs, hc]; linear_combination (-s / 2) * h2
    rw [e1, e2, abs_mul, abs_mul, ← mul_add, habs, abs_of_pos (by positivity : (0 : ℝ) < √2 / 2)]
    ring
  have hm := rimSize_spec (turnSide (timeDir τ))
  rw [rimSize, hr.1, hr.2] at hm
  simp only [torusCoord, TorusSurface.squareCoord, TorusSurface.toSquare, rimPoint, rimDir, rimSize,
    hr.1, hr.2, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Prod.smul_mk, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  rw [← mul_add, hcs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hne : max |C| |S| ≠ 0 := hm.1.ne'
  have hC : √2 * C = c - s := by rw [hc]; linear_combination ((c - s) / 2) * h2
  have hS : √2 * S = c + s := by rw [hs]; linear_combination ((c + s) / 2) * h2
  ext <;> (field_simp; linarith [hC, hS])

/-- The sup distance to the lattice of a point under the polygon. -/
theorem latticeDist_torusCoord {z : ℂ} (hz : ‖z‖ ≤ 1) : latticeDist (torusCoord z) = ‖z‖ / 2 := by
  have h := max_abs_torusCoord z
  rw [latticeDist, abs_sub_round_eq ((le_max_left _ _).trans (h.le.trans (by linarith))),
    abs_sub_round_eq ((le_max_right _ _).trans (h.le.trans (by linarith))), h]

/-- Two times of the boundary circle give one direction exactly when they are the same turn. -/
theorem timeDir_eq_iff {τ τ' : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) (h' : τ' ∈ Icc (0 : ℝ) 1) :
    timeDir τ = timeDir τ' ↔ SameTurn τ τ' := by
  rw [← exp_two_pi_eq_iff h h', ← Circle.coe_inj, timeDir, timeDir, Circle.coe_exp, Circle.coe_exp]
  have e : ∀ a : ℝ, Complex.exp (((2 * π * (a + 1 / 8) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * a : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) := fun a => by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, e]
  exact ⟨mul_right_cancel₀ (Complex.exp_ne_zero _), fun h => by rw [h]⟩

/-- Every direction has a time. -/
theorem exists_timeDir (u : Circle) : ∃ τ ∈ Icc (0 : ℝ) 1, timeDir τ = u := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  refine ⟨Int.fract (θ / (2 * π) - 1 / 8), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [timeDir, Int.fract, show 2 * π * (θ / (2 * π) - 1 / 8 - ⌊θ / (2 * π) - 1 / 8⌋ + 1 / 8) =
    θ - ⌊θ / (2 * π) - 1 / 8⌋ * (2 * π) by field_simp; ring, Circle.exp_sub,
    Circle.exp_int_mul_two_pi, div_one]

variable {H : AnalyticBorderedDiagram torusCircle} {turn : ℝ → ℝ}

/-- **The chart at the puncture turned clockwise onto the times of the boundary circle.** -/
theorem exists_endReflection (ht : AnalyticBorderedDiagram.IsTurn H.angle turn) :
    ∃ c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ, c.target = ball 0 1 ∧
      ∀ r ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
        ((c.symm ((r : ℂ) * timeDir τ) : (univ : Set H.Surface)) : H.Surface) =
          chartPolar H r (turn τ) := by
  classical
  obtain ⟨htc, hta, ht0, ht1, -⟩ := ht
  let R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 1
  have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let q : R → closedBall (0 : ℂ) 1 := fun x => ⟨(x.1.1 : ℂ) * timeDir x.1.2, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg x.2.1.1]
    exact x.2.1.2⟩
  let F : R → ℂ := fun x => (x.1.1 : ℂ) * Complex.exp ((turn x.1.2 : ℂ) * Complex.I)
  have hdir : Continuous timeDir := Circle.exp.continuous.comp (by fun_prop)
  have hq : Continuous q :=
    ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).mul
      (continuous_subtype_val.comp (hdir.comp (continuous_snd.comp continuous_subtype_val))))
      |>.subtype_mk _
  have hs : Surjective q := fun z => by
    rcases eq_or_ne (z : ℂ) 0 with h | h
    · exact ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, Subtype.ext (by simp [q, h])⟩
    obtain ⟨τ, hτ, he⟩ := exists_timeDir
      ⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.2 (by simp [h])⟩
    exact ⟨⟨(‖(z : ℂ)‖, τ), ⟨norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩, hτ⟩,
      Subtype.ext (by
        show (‖(z : ℂ)‖ : ℂ) * (timeDir τ : ℂ) = z
        rw [he]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)))⟩
  have hFc : Continuous F :=
    (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (htc.comp_continuous
        (continuous_snd.comp continuous_subtype_val) fun x : R => x.2.2)).mul continuous_const))
  have hfib : ∀ x y, q x = q y ↔ F x = F y := by
    rintro ⟨⟨r, t⟩, hr, hτ⟩ ⟨⟨r', t'⟩, hr', hτ'⟩
    have hn : ∀ (a : ℝ), 0 ≤ a → ∀ b : ℝ, ‖(a : ℂ) * timeDir b‖ = a ∧
        ‖(a : ℂ) * Complex.exp ((turn b : ℂ) * Complex.I)‖ = a := fun a ha b =>
      ⟨by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ha],
        norm_polar ha⟩
    simp only [q, F, Subtype.mk.injEq]
    constructor <;> intro he
    · obtain rfl : r = r' := by rw [← (hn r hr.1 t).1, ← (hn r' hr'.1 t').1, he]
      rcases eq_or_ne r 0 with h0 | h0
      · simp [h0]
      · rw [(exp_turn_eq_iff hta ht0 ht1 hτ hτ').2 ((timeDir_eq_iff hτ hτ').1
          (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) he)))]
    · obtain rfl : r = r' := by rw [← (hn r hr.1 t).2, ← (hn r' hr'.1 t').2, he]
      rcases eq_or_ne r 0 with h0 | h0
      · simp [h0]
      · rw [(timeDir_eq_iff hτ hτ').2 ((exp_turn_eq_iff hta ht0 ht1 hτ hτ').1
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) he))]
  obtain ⟨f, hf, -, hfq⟩ := exists_embedding_of_fibres hq hs hFc hfib
  let E : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else 0
  have hb : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hEc : ContinuousOn E (ball 0 1) := by
    refine ContinuousOn.mono ?_ hb
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.congr fun z => show f z = E z by simp [E, mem_closedBall_zero_iff.1 z.2]
  have hEn : ∀ z ∈ ball (0 : ℂ) 1, E z ∈ H.endChart.target := fun z hz => by
    obtain ⟨x, hx⟩ := hs ⟨z, hb hz⟩
    simp only [E, dif_pos (hb hz)]
    rw [← hx, hfq]
    refine mem_endChart_target H ?_
    have : ‖(q x : ℂ)‖ < 1 := by rw [hx]; exact mem_ball_zero_iff.1 hz
    simp only [q, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real] at this
    rw [norm_polar x.2.1.1]
    rwa [Real.norm_of_nonneg x.2.1.1] at this
  obtain ⟨c, hc, hcs⟩ := exists_discChart (f := fun z => H.endChart.symm (E z))
    (H.endChart.continuousOn_symm.comp hEc hEn) fun z hz w hw he => by
      have := H.endChart.symm.injOn (hEn z hz) (hEn w hw) he
      simp only [E, dif_pos (hb hz), dif_pos (hb hw)] at this
      exact congrArg Subtype.val (hf.injective this)
  refine ⟨c, hc, fun r hr τ hτ => ?_⟩
  have hz : (r : ℂ) * timeDir τ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1]
    exact hr.2
  rw [hcs _ hz]
  simp only [E, dif_pos (hb hz)]
  exact congrArg H.endChart.symm (hfq ⟨(r, τ), ⟨hr.1, hr.2.le⟩, hτ⟩)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {e : H.Surface → M} {Hα Hβ : Set M} {Κ : torusCircle.Surface × ℝ → M} {push : M → M}

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The marked complement in the plane. -/
theorem image_markedComplement (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    torusParametrisation φ '' Surface.markedComplement torusCircle =
      φ '' {x | 1 / 4 ≤ latticeDist x} := by
  ext y
  constructor
  · rintro ⟨_, ⟨r, t, hr, rfl⟩, rfl⟩
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hn : ‖(r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)‖ = r := norm_polar hr'.1
    rw [torusCircle.polar_eq_planePoint hr',
      torusParametrisation_planePoint hφ (hn.le.trans hr.2)]
    exact ⟨_, by
      show 1 / 4 ≤ latticeDist _
      rw [latticeDist_torusCoord (hn.le.trans hr.2), hn]
      linarith [hr.1], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := exists_torusCoord_eq x
    have hd : latticeDist x = ‖z‖ / 2 := by
      rw [latticeDist_eq, nearZero_eq hzx, ← latticeDist_eq, latticeDist_torusCoord hz]
    have hz2 : 1 / 2 ≤ ‖z‖ := by linarith [show 1 / 4 ≤ latticeDist x from hx]
    refine ⟨Surface.polar torusCircle ‖z‖ (Complex.arg z / (2 * π)),
      ⟨‖z‖, _, ⟨hz2, hz⟩, rfl⟩, ?_⟩
    have he : (‖z‖ : ℂ) * Complex.exp (((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) * Complex.I) =
        z := by
      rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
      exact Complex.norm_mul_exp_arg_mul_I z
    rw [torusCircle.polar_eq_planePoint ⟨norm_nonneg z, hz⟩, he,
      torusParametrisation_planePoint hφ hz]
    exact ((apply_eq_iff_isTranslate hφ _ _).2 hzx).symm

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The marked circle in the picture. -/
theorem torusParametrisation_markedCircle (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (τ : ℝ) : torusParametrisation φ (Surface.markedCircle torusCircle τ) =
      φ (rimPoint (turnSide (timeDir τ))) := by
  rw [Surface.markedCircle, torusCircle.polar_eq_planePoint ⟨by norm_num, by norm_num⟩,
    torusParametrisation_planePoint hφ ((norm_polar (by norm_num)).le.trans (by norm_num)),
    torusCoord_timeDir]

/-- **The seam.**  The sewn surface is that of the capped diagram. -/
theorem exists_seam (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hP : IsPiece H o (torusParametrisation φ) e Hα Hβ turn)
    (hp : IsPush (torusParametrisation φ) Κ push) :
    ∃ (cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ)
      (cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (N : Circle × ℝ → M),
      (∀ z ∈ ball (0 : ℂ) 1,
        ((cT.symm z : (𝓡∂ 3).boundary M) : M) = φ (chartMap (Sum.inr 1) z)) ∧
      (∀ r ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
        ((cH.symm ((r : ℂ) * timeDir τ) : (univ : Set H.Surface)) : H.Surface) =
          chartPolar H r (turn τ)) ∧
      centre cT = φ 0 ∧ centre cH = H.puncture ∧
      (∀ u, N (u, 0) = push (φ (rimPoint u))) ∧
      IsSeam ((𝓡∂ 3).boundary M) cT univ cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e)
        N ∧
      sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N =
        push '' (e '' {H.puncture}ᶜ ∪
          torusParametrisation φ '' Surface.markedComplement torusCircle) := by
  classical
  have heq := apply_eq_iff_isTranslate hφ
  obtain ⟨cT, hcT, hcTs⟩ := exists_torusChart hφ
    (f := chartMap (Sum.inr 1)) ((show Continuous fun z : ℂ => (-z.im / 4, -z.re / 4) by
      fun_prop).continuousOn.congr fun z _ => chartMap_axes z) fun z hz w hw ⟨i, j, h⟩ => by
      rw [chartMap_axes, chartMap_axes] at h
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
      have hz' := mem_ball_zero_iff.1 hz
      have hw' := mem_ball_zero_iff.1 hw
      have key : ∀ {a b : ℝ} {n : ℤ}, |a| < 1 → |b| < 1 → -a / 4 = -b / 4 + n → a = b := by
        intro a b n ha hb he
        have : |(n : ℝ)| < 1 := by
          rw [show (n : ℝ) = (b - a) / 4 by linarith, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
          linarith [abs_sub b a]
        obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        push_cast at he
        linarith
      exact Complex.ext
        (key ((Complex.abs_re_le_norm z).trans_lt hz') ((Complex.abs_re_le_norm w).trans_lt hw') h.2)
        (key ((Complex.abs_im_le_norm z).trans_lt hz') ((Complex.abs_im_le_norm w).trans_lt hw') h.1)
  obtain ⟨cH, hcH, hcHs⟩ := exists_endReflection hP.isTurn
  have h0T : centre cT = φ 0 :=
    (hcTs 0 (mem_ball_self one_pos)).trans (by rw [chartMap_axes]; simp; rfl)
  have h0H : centre cH = H.puncture := by
    have := hcHs 0 ⟨le_rfl, one_pos⟩ 0 ⟨le_rfl, zero_le_one⟩
    simp only [Complex.ofReal_zero, zero_mul] at this
    rw [centre, this, chartPolar, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
      H.endChart.left_inv H.endChart_spec.1]
  set σT : M → M := fun y => push (boundaryMap φ pushOut y)
  have hσT : ∀ x, σT (φ x) = push (φ (pushOut x)) := fun x => by
    show push _ = _
    rw [boundaryMap_apply hφ fun _ _ h => isTranslate_pushOut h]
  -- the two sides of the band
  have hTrad : ∀ (u : Circle), ∀ a ∈ Ioc (0 : ℝ) 1, σT (radial cT ((a : ℂ) * u)) =
      push (φ (((1 / 4 + a * rimSize u / 208) / rimSize u) • rimDir u)) := fun u a ha => by
    have hb : (a : ℂ) * u / 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_mul, Circle.norm_coe, Complex.norm_real,
        Real.norm_of_nonneg ha.1.le, RCLike.norm_ofNat]
      linarith [ha.2]
    rw [radial, hcTs _ hb, show (a : ℂ) * u / 2 = ((a / 2 : ℝ) : ℂ) * u by push_cast; ring,
      chartMap_axes_polar, show a / 2 / 4 = a / 8 by ring, hσT]
    exact congrArg push ((heq _ _).2 (pushOut_polar ha u))
  have hHrad : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Ioc (0 : ℝ) 1,
      push (e (radial cH ((a : ℂ) * timeDir τ))) = push (e (chartPolar H (a / 2) (turn τ))) :=
    fun τ hτ a ha => by
      rw [radial, show (a : ℂ) * timeDir τ / 2 = ((a / 2 : ℝ) : ℂ) * timeDir τ by push_cast; ring,
        hcHs _ ⟨by linarith [ha.1], by linarith [ha.2]⟩ τ hτ]
  let low : Circle × ℝ → M := fun p =>
    push (φ (((1 / 4 + -p.2 * rimSize p.1 / 208) / rimSize p.1) • rimDir p.1))
  let high : Circle × ℝ → M := fun p =>
    if p.2 = 0 then push (φ (rimPoint p.1))
    else push (e (radial cH ((p.2 : ℂ) * turnSide p.1)))
  let N : Circle × ℝ → M := fun p => if p.2 ≤ 0 then low p else high p
  have hlow0 : ∀ u, low (u, 0) = push (φ (rimPoint u)) := fun u => by simp [low, rimPoint]
  have hlowc : Continuous low := by
    have hc : Continuous fun p : Circle × ℝ =>
        ((1 / 4 + -p.2 * rimSize p.1 / 208) / rimSize p.1) • rimDir p.1 :=
      ((continuous_const.add ((continuous_snd.neg.mul
        (continuous_rimSize.comp continuous_fst)).div_const _)).div
          (continuous_rimSize.comp continuous_fst) fun p => (rimSize_spec p.1).1.ne').smul
        (continuous_rimDir.comp continuous_fst)
    exact hp.isEmbedding.continuous.comp (hφ.continuous.comp hc)
  have hhighc : ContinuousOn high (univ ×ˢ Icc 0 1) := by
    let R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 1
    have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    let q : R → Circle × Icc (0 : ℝ) 1 := fun x => (turnSide (timeDir x.1.1), ⟨x.1.2, x.2.2⟩)
    have hq : Continuous q :=
      (continuous_turnSide.comp ((Circle.exp.continuous.comp
        (continuous_const.mul (continuous_id.add continuous_const))).comp
          (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hs : Surjective q := fun ⟨u, t⟩ => by
      obtain ⟨τ, hτ, he⟩ := exists_timeDir (turnSide u)
      exact ⟨⟨(τ, t), hτ, t.2⟩, Prod.ext (by simp [q, he, turnSide_turnSide]) rfl⟩
    have hG : Continuous fun p : Circle × Icc (0 : ℝ) 1 => high (p.1, p.2) := by
      rw [(hq.isClosedMap.isQuotientMap hq hs).continuous_iff]
      refine Continuous.congr (hp.isEmbedding.continuous.comp (hP.continuousOn_end.comp_continuous
        (f := fun x : R => ((x.1.1, x.1.2 / 2) : ℝ × ℝ)) (by fun_prop) fun x =>
          ⟨x.2.1, by linarith [x.2.2.1], by linarith [x.2.2.2]⟩)) fun x => ?_
      obtain ⟨⟨τ, t⟩, hτ, ht⟩ := x
      show push (if t / 2 = 0 then torusParametrisation φ (Surface.markedCircle torusCircle τ)
          else e (chartPolar H (t / 2) (turn τ))) =
        if t = 0 then push (φ (rimPoint (turnSide (timeDir τ))))
          else push (e (radial cH ((t : ℂ) * turnSide (turnSide (timeDir τ)))))
      rcases eq_or_ne t 0 with rfl | h0
      · rw [if_pos rfl, if_pos (zero_div _), torusParametrisation_markedCircle hφ]
      · rw [if_neg h0, if_neg (by simpa using h0), turnSide_turnSide]
        exact (hHrad τ hτ t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), ht.2⟩).symm
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hG.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun x => x.2.2))).congr
        fun _ => rfl
  have hNhigh : EqOn N high (univ ×ˢ Icc 0 1) := fun ⟨u, t⟩ ht => by
    rcases ht.2.1.eq_or_lt with h | h
    · obtain rfl : (0 : ℝ) = t := h
      simp [N, hlow0, high]
    · simp [N, not_le.2 h]
  have hN0 : ∀ u, N (u, 0) = push (φ (rimPoint u)) := fun u => by simp [N, hlow0]
  have hTdom : (𝓡∂ 3).boundary M \ {centre cT} = φ '' {x | ¬IsTranslate x 0} := by
    rw [h0T, ← hφ.range_eq]
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hne⟩
      exact ⟨x, fun h => hne ((heq _ _).2 h), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, fun h => hx ((heq _ _).1 h)⟩
  have hopen : IsOpen {x : ℝ × ℝ | ¬IsTranslate x 0} := by
    convert isOpen_Ioi.preimage continuous_latticeDist using 1
    ext x
    exact (latticeDist_pos_iff x).symm
  have hbd : ∀ {x : H.Surface}, x ≠ H.puncture → ∀ y, push (e x) ≠ push (φ y) := fun {x} hx y h => by
    obtain ⟨w, hw⟩ := (range_torusParametrisation hφ).ge (hφ.range_eq.le (mem_range_self y))
    exact hP.ne_boundary hx w ((hp.isEmbedding.injective h).trans hw.symm)
  have hS : IsSeam ((𝓡∂ 3).boundary M) cT univ cH σT (push ∘ e) N := by
    refine ⟨?_, isCompact_univ, hcT, hcH, ?_, ?_, ?_, ?_, ?_, fun u v h => ?_, fun u t ht => ?_,
      fun u t ht => ?_, ?_, fun u => ?_⟩
    · have := hφ.compactSpace
      exact (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
    · rw [hTdom]
      exact hp.isEmbedding.continuous.comp_continuousOn
        (continuousOn_boundaryMap hφ (fun _ _ h => isTranslate_pushOut h) hopen continuousOn_pushOut)
    · rw [hTdom]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [hσT, hσT] at h
      exact (heq _ _).2 (isTranslate_of_pushOut hx hy ((heq _ _).1 (hp.isEmbedding.injective h)))
    · rw [h0H, show univ \ {H.puncture} = ({H.puncture}ᶜ : Set H.Surface) from
        (compl_eq_univ_sdiff _).symm]
      exact hp.isEmbedding.continuous.comp_continuousOn
        (continuousOn_iff_continuous_domRestrict.2 hP.isEmbedding.continuous)
    · rw [h0H]
      exact fun x hx y hy h => hP.injOn hx.2 hy.2 (hp.isEmbedding.injective h)
    · have e2 : (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 = univ ×ˢ Icc (-1) 0 ∪ univ ×ˢ Icc 0 1 := by
        rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) zero_le_one]
      rw [e2]
      refine (hlowc.continuousOn.congr fun p hp' => if_pos hp'.2.2).union_of_isClosed
        (hhighc.congr hNhigh) (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
    · simp only [hN0] at h
      exact rimPoint_injective ((heq _ _).1 (hp.isEmbedding.injective h))
    · rw [hTrad u (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      simp [N, low, ht.2.le]
    · simp [N, high, not_le.2 ht.1, ht.1.ne']
    · rw [disjoint_left, hTdom]
      rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩ ⟨y, ⟨-, hy⟩, h⟩
      rw [h0H] at hy
      rw [hσT] at h
      exact hbd hy _ h
    · rw [hN0, hTdom]
      rintro (⟨_, ⟨x, hx, rfl⟩, h⟩ | ⟨y, ⟨-, hy⟩, h⟩)
      · rw [hσT] at h
        have hd := latticeDist_pushOut hx
        rw [latticeDist_eq, nearZero_eq ((heq _ _).1 (hp.isEmbedding.injective h)),
          ← latticeDist_eq, (rimPoint_spec u).1] at hd
        exact lt_irrefl _ hd
      · rw [h0H] at hy
        exact hbd hy _ h
  refine ⟨cT, cH, N, hcTs, hcHs, h0T, h0H, hN0, hS, ?_⟩
  rw [sewn, hTdom, h0H, image_markedComplement hφ, image_union,
    show univ \ {H.puncture} = ({H.puncture}ᶜ : Set H.Surface) from (compl_eq_univ_sdiff _).symm]
  ext y
  constructor
  · rintro ((⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨u, rfl⟩)
    · rw [hσT]
      exact .inr ⟨_, mem_image_of_mem φ (latticeDist_pushOut hx).le, rfl⟩
    · exact .inl ⟨e x, mem_image_of_mem e hx, rfl⟩
    · exact .inr ⟨_, mem_image_of_mem φ (rimPoint_spec u).1.ge, (hN0 u).symm⟩
  · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · exact .inl (.inr ⟨x, hx, rfl⟩)
    rcases (show 1 / 4 ≤ latticeDist x from hx).lt_or_eq with h | h
    · obtain ⟨w, hw, hwx⟩ := exists_pushOut_eq h
      exact .inl (.inl ⟨φ w, mem_image_of_mem φ hw, by rw [hσT, (heq _ _).2 hwx]⟩)
    · obtain ⟨z, hz, hzx⟩ := exists_torusCoord_eq x
      have hn : ‖z‖ = 1 / 2 := by
        have := latticeDist_torusCoord hz
        rw [latticeDist_eq, ← nearZero_eq hzx, ← latticeDist_eq, ← h] at this
        linarith
      refine .inr ⟨turnSide (timeDir (Complex.arg z / (2 * π))), ?_⟩
      show N _ = _
      rw [hN0, ← torusCoord_timeDir, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), ← hn,
        Complex.norm_mul_exp_arg_mul_I, (heq _ _).2 hzx]

end FloerTheory.BorderedUniqueness
