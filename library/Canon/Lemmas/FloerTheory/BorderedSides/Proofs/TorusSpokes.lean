/-
The surface of a pointed matched circle of genus one along its four spokes.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonCharts
import Canon.Lemmas.BorderedFloer.Gluing.CorePath
import Canon.Lemmas.BorderedFloer.TorusSurface
import Mathlib.Analysis.Complex.Isometry

/-!
# The spokes of the torus

In the plane turned by an eighth of a turn the four spokes of a pointed matched circle of genus
one are the halves of the axes.  The pairs are the pairs of opposite spokes, the surface is the
product of two circles along the coordinates of the square, and homeomorphisms of the disc which
keep the rim descend to the surface.

## Main definitions

* `FloerTheory.BorderedSides.eighthTurn`: the turn.
* `FloerTheory.BorderedSides.squareScale`: the factor from the turned plane to the square.

## Main results

* `FloerTheory.BorderedSides.partner_eq_add_two`: the pairs are opposite.
* `FloerTheory.BorderedSides.exists_torusHomeomorph`, `exists_discHomeomorph`: the two maps of the
  surface.
* `FloerTheory.BorderedSides.handleCore_eq_axis`: the cores on the axes.
-/

open scoped Real
open Set Function BorderedFloer BorderedFloer.PointedMatchedCircle BorderedFloer.TorusSurface

noncomputable section

namespace FloerTheory.BorderedSides

variable {Z : PointedMatchedCircle 1}

/-- In genus one the pairs are opposite points. -/
theorem partner_eq_add_two (Z : PointedMatchedCircle 1) (p : Fin (4 * 1)) :
    Z.partner p = p + 2 := by
  have hrot : ∀ q : Fin (4 * 1), finRotate (4 * 1) q = q + 1 := by decide
  have hne : ∀ q : Fin (4 * 1), Z.partner (q + 1) ≠ q := fun q h => by
    have hfix : surgeryNext Z.matching q = q :=
      (congrArg (matchingPartner Z.matching) (hrot q)).trans h
    obtain ⟨j, hj⟩ := Z.connected q (q + 1)
    rw [Function.iterate_fixed hfix] at hj
    exact (show ∀ r : Fin (4 * 1), r ≠ r + 1 by decide) q hj
  have key : ∀ a p : Fin (4 * 1), a ≠ p → a + 1 ≠ p → a ≠ p + 1 → a = p + 2 := by decide
  refine key _ p (Z.partner_ne p) (fun h => ?_) fun h => ?_
  · have h1 := hne (Z.partner p)
    rw [h] at h1
    exact h1 rfl
  · have h1 := hne p
    rw [← h] at h1
    refine h1 ?_
    rcases Z.eq_or_eq_partner (p := p) (q := Z.partner (Z.partner p))
      (by rw [Z.matching_partner, Z.matching_partner]) with e | e
    · exact e
    · exact absurd e (Z.partner_ne _)

/-- The turn by an eighth of the full one. -/
def eighthTurn : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation (Circle.exp (π / 4))

theorem eighthTurn_apply (w : ℂ) :
    eighthTurn w = ⟨√2 / 2 * (w.re - w.im), √2 / 2 * (w.re + w.im)⟩ := by
  rw [eighthTurn, rotation_apply, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring

/-- The factor from the turned plane to the coordinates of the square. -/
def squareScale (w : ℂ) : ℝ :=
  ‖w‖ / (|w.re - w.im| + |w.re + w.im|)

theorem squareScale_pos {w : ℂ} (hw : w ≠ 0) : 0 < squareScale w := by
  refine div_pos (norm_pos_iff.2 hw) ?_
  by_contra h
  have h1 := abs_nonneg (w.re - w.im)
  have h2 := abs_nonneg (w.re + w.im)
  have e1 : w.re - w.im = 0 := abs_eq_zero.1 (by linarith)
  have e2 : w.re + w.im = 0 := abs_eq_zero.1 (by linarith)
  exact hw (Complex.ext (by simp; linarith) (by simp; linarith))

/-- The coordinates of the square in the turned plane. -/
theorem squareCoord_eighthTurn (w : ℂ) :
    squareCoord (eighthTurn w) = (squareScale w * w.re, -(squareScale w * w.im)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [squareCoord, toSquare]
  have h2 : (0 : ℝ) < √2 / 2 := by positivity
  have hn : ‖eighthTurn w‖ = ‖w‖ := LinearIsometryEquiv.norm_map _ w
  simp only [squareCoord, toSquare, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hn]
  rw [eighthTurn_apply]
  simp only [abs_mul, abs_of_pos h2, ← mul_add, squareScale]
  have hd : |w.re - w.im| + |w.re + w.im| ≠ 0 := fun h => by
    have := squareScale_pos hw
    simp [squareScale, h] at this
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

theorem abs_squareScale_mul_le (w : ℂ) :
    |squareScale w * w.re| ≤ ‖w‖ / 2 ∧ |squareScale w * w.im| ≤ ‖w‖ / 2 := by
  have h := abs_squareCoord (eighthTurn w)
  rw [squareCoord_eighthTurn, abs_neg, LinearIsometryEquiv.norm_map] at h
  exact ⟨(le_max_left _ _).trans h.le, (le_max_right _ _).trans h.le⟩

/-- The only integer multiples of a full turn in the open square are zero. -/
theorem exp_eq_one_iff_of_abs_lt {a : ℝ} (ha : |a| < 1) :
    Circle.exp (2 * π * a) = 1 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero, Circle.exp_zero]⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have han : a = n := mul_left_cancel₀ Real.two_pi_pos.ne' (hn.trans (mul_comm _ _))
  rw [han, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at ha
  simp [han, ha]

/-- A point of the closed turned disc is over the second axis of the torus only on the axis. -/
theorem exp_squareScale_re_eq_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Circle.exp (2 * π * (squareScale w * w.re)) = 1 ↔ w.re = 0 := by
  rw [exp_eq_one_iff_of_abs_lt (lt_of_le_of_lt ((abs_squareScale_mul_le w).1) (by linarith)),
    mul_eq_zero]
  refine ⟨fun h => h.elim (fun h' => ?_) id, .inr⟩
  by_contra hne
  exact (squareScale_pos (w := w) fun e => hne (by simp [e])).ne' h'

/-- A point of the closed turned disc is over the first axis of the torus only on the axis. -/
theorem exp_squareScale_im_eq_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Circle.exp (2 * π * -(squareScale w * w.im)) = 1 ↔ w.im = 0 := by
  rw [exp_eq_one_iff_of_abs_lt
    (((abs_neg _).trans_le (abs_squareScale_mul_le w).2).trans_lt (by linarith)), neg_eq_zero,
    mul_eq_zero]
  refine ⟨fun h => h.elim (fun h' => ?_) id, .inr⟩
  by_contra hne
  exact (squareScale_pos (w := w) fun e => hne (by simp [e])).ne' h'

/-- **The surface is the torus**, along the coordinates of the square. -/
theorem exists_torusHomeomorph (Z : PointedMatchedCircle 1) :
    ∃ T : Z.Surface ≃ₜ Circle × Circle, ∀ w : ℂ, ‖w‖ ≤ 1 →
      T (Z.planePoint (eighthTurn w)) =
        (Circle.exp (2 * π * (squareScale w * w.re)),
          Circle.exp (2 * π * -(squareScale w * w.im))) := by
  have hZ := partner_eq_add_two Z
  let g : Metric.closedBall (0 : ℂ) 1 → Circle × Circle := fun x =>
    (Circle.exp (2 * π * (squareCoord x).1), Circle.exp (2 * π * (squareCoord x).2))
  have hcoe : ∀ a b : ℝ, (a : UnitAddCircle) = b ↔
      Circle.exp (2 * π * a) = Circle.exp (2 * π * b) := fun a b => by
    rw [← (AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero).eq_iff,
      AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, div_one]
  have hg : ∀ x y, g x = g y ↔ torusMap x = torusMap y := fun x y => by
    simp only [g, torusMap, Prod.ext_iff, hcoe]
  let T : Z.Surface → Circle × Circle :=
    Quot.lift g fun x y h => (hg x y).2 (torusMap_glued hZ x y h)
  have hc : Continuous squareCoord :=
    (((Complex.continuous_re.comp continuous_toSquare).add
      (Complex.continuous_im.comp continuous_toSquare)).div_const 2).prodMk
      (((Complex.continuous_re.comp continuous_toSquare).sub
        (Complex.continuous_im.comp continuous_toSquare)).div_const 2)
  have hgc : Continuous g :=
    ((Circle.exp.continuous.comp (continuous_const.mul hc.fst)).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul hc.snd))).comp continuous_subtype_val
  have hinj : Injective T := by
    intro a b h
    induction a using Quot.ind with
    | mk x =>
      induction b using Quot.ind with
      | mk y => exact mk_eq_of_torusMap hZ ((hg x y).1 h)
  have : CompactSpace Z.Surface := Quot.compactSpace
  have hsurj : Surjective T := by
    intro p
    set a : ℝ := (p.1 : ℂ).arg / (2 * π)
    set b : ℝ := (p.2 : ℂ).arg / (2 * π)
    have hab : ∀ c : Circle, |(c : ℂ).arg / (2 * π)| ≤ 1 / 2 := fun c => by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith [Complex.abs_arg_le_pi (c : ℂ)]
    obtain ⟨z, hz⟩ := toSquare_surjective ⟨a + b, a - b⟩
    have hsq : squareCoord z = (a, b) := by
      simp only [squareCoord, hz]
      exact Prod.ext (by ring) (by ring)
    have hnorm : ‖z‖ ≤ 1 := by
      have := abs_squareCoord z
      rw [hsq] at this
      linarith [max_le (hab p.1) (hab p.2)]
    refine ⟨Surface.mk ⟨z, mem_closedBall_zero_iff.2 hnorm⟩, ?_⟩
    show g _ = p
    simp only [g, hsq, a, b, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  refine ⟨(continuous_quot_lift _ hgc).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective T ⟨hinj, hsurj⟩), fun w hw => ?_⟩
  show T _ = _
  rw [Z.planePoint_of_le (by rwa [LinearIsometryEquiv.norm_map])]
  show g _ = _
  simp only [g, squareCoord_eighthTurn]

/-- **A homeomorphism of the plane fixing what is off the open disc descends** to the surface. -/
theorem exists_discHomeomorph {k : ℕ} (Z : PointedMatchedCircle k) (Φ : ℂ ≃ₜ ℂ)
    (hΦ : ∀ z, 1 ≤ ‖z‖ → Φ z = z) :
    ∃ D : Z.Surface ≃ₜ Z.Surface,
      ∀ z : ℂ, ‖z‖ ≤ 1 → D (Z.planePoint z) = Z.planePoint (Φ z) := by
  have hmem : ∀ Ψ : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → Ψ z = z) → ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Ψ z‖ ≤ 1 :=
    fun Ψ hΨ z hz => by
      by_contra h
      exact h ((congrArg norm (Ψ.injective (hΨ _ (not_le.1 h).le))).trans_le hz)
  have hsymm : ∀ z, 1 ≤ ‖z‖ → Φ.symm z = z := fun z hz =>
    Φ.injective (by rw [Φ.apply_symm_apply, hΦ z hz])
  let map : ∀ Ψ : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → Ψ z = z) → Z.Surface → Z.Surface := fun Ψ hΨ =>
    Quot.lift (fun x => Quot.mk Z.IsGlued ⟨Ψ x,
      mem_closedBall_zero_iff.2 (hmem Ψ hΨ x (mem_closedBall_zero_iff.1 x.2))⟩) fun x y h => by
      obtain ⟨hx, hy⟩ := norm_eq_one_of_isGlued h
      refine Quot.sound ?_
      have hfix : ∀ (u : Metric.closedBall (0 : ℂ) 1) (hu : Ψ u ∈ Metric.closedBall (0 : ℂ) 1),
          ‖(u : ℂ)‖ = 1 → (⟨Ψ u, hu⟩ : Metric.closedBall (0 : ℂ) 1) = u :=
        fun u _ h1 => Subtype.ext (hΨ _ h1.ge)
      rwa [hfix x _ hx, hfix y _ hy]
  have hcont : ∀ Ψ hΨ, Continuous (map Ψ hΨ) := fun Ψ hΨ =>
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((Ψ.continuous.comp continuous_subtype_val).subtype_mk _))
  refine ⟨⟨⟨map Φ hΦ, map Φ.symm hsymm, fun a => ?_, fun a => ?_⟩, hcont Φ hΦ,
    hcont Φ.symm hsymm⟩,
    fun z hz => ?_⟩
  · induction a using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (Subtype.ext (Φ.symm_apply_apply x))
  · induction a using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (Subtype.ext (Φ.apply_symm_apply x))
  · show map Φ hΦ (Z.planePoint z) = _
    rw [Z.planePoint_of_le hz, Z.planePoint_of_le (hmem Φ hΦ z hz)]
    rfl

/-- The direction of the middle of a side in the turned plane. -/
theorem eighthTurn_I_pow (q : Fin (4 * 1)) (r : ℝ) :
    eighthTurn ((r : ℂ) * Complex.I ^ (q : ℕ)) = (r : ℂ) * sidePoint q (1 / 2) := by
  rw [square_side, eighthTurn, rotation_apply, Circle.coe_exp,
    show π * (1 / 2) / 2 = π / 4 by ring]
  ring

/-- Where the powers of `I` lie, by the pair. -/
theorem I_pow_axis (p q : Fin (4 * 1)) :
    (q = p ∨ q = p + 2) → ((p : ℕ) % 2 = 0 → (Complex.I ^ (q : ℕ)).im = 0) ∧
      ((p : ℕ) % 2 = 1 → (Complex.I ^ (q : ℕ)).re = 0) := by
  fin_cases p <;> fin_cases q <;> intro h <;> simp [pow_succ] at h ⊢

/-- A number on an axis is its absolute value times a power of `I` with the parity of the axis. -/
theorem exists_I_pow {w : ℂ} :
    (w.im = 0 → ∃ q : Fin (4 * 1), (q : ℕ) % 2 = 0 ∧ w = (‖w‖ : ℂ) * Complex.I ^ (q : ℕ)) ∧
      (w.re = 0 → ∃ q : Fin (4 * 1), (q : ℕ) % 2 = 1 ∧ w = (‖w‖ : ℂ) * Complex.I ^ (q : ℕ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hn : ‖w‖ = |w.re| := (Complex.abs_re_eq_norm.2 h).symm
    rcases le_total 0 w.re with h0 | h0
    · exact ⟨0, rfl, Complex.ext (by simp [hn, abs_of_nonneg h0]) (by simp [h])⟩
    · exact ⟨2, rfl, Complex.ext (by simp [pow_two, hn, abs_of_nonpos h0])
        (by simp [pow_two, h])⟩
  · have hn : ‖w‖ = |w.im| := (Complex.abs_im_eq_norm.2 h).symm
    rcases le_total 0 w.im with h0 | h0
    · exact ⟨1, rfl, Complex.ext (by simp [h]) (by simp [hn, abs_of_nonneg h0])⟩
    · exact ⟨3, rfl, Complex.ext (by simp [pow_succ, h])
        (by simp [pow_succ, hn, abs_of_nonpos h0])⟩

/-- The pair of a spoke is the parity of its number. -/
theorem matching_eq_iff (Z : PointedMatchedCircle 1) (p q : Fin (4 * 1)) :
    Z.matching q = Z.matching p ↔ (q : ℕ) % 2 = (p : ℕ) % 2 := by
  have hpar : ∀ a b : Fin (4 * 1), (b = a ∨ b = a + 2) ↔ (b : ℕ) % 2 = (a : ℕ) % 2 := by decide
  refine Iff.trans ⟨fun h => ?_, ?_⟩ (hpar p q)
  · exact (Z.eq_or_eq_partner h).imp id fun e => e.trans (partner_eq_add_two Z p)
  · rintro (rfl | rfl)
    · rfl
    · rw [← partner_eq_add_two Z p, Z.matching_partner]

/-- **The cores on the axes** of the turned plane. -/
theorem handleCore_eq_axis (Z : PointedMatchedCircle 1) (p : Fin (4 * 1)) :
    Surface.handleCore Z (Z.matching p) = (fun w => Z.planePoint (eighthTurn w)) ''
      {w : ℂ | (if (p : ℕ) % 2 = 0 then w.im else w.re) = 0 ∧ ‖w‖ ∈ Icc (1 / 2 : ℝ) 1} := by
  have hpolar : ∀ (q : Fin (4 * 1)) {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * (1 : ℕ))) =
        Z.planePoint (eighthTurn ((r : ℂ) * Complex.I ^ (q : ℕ))) := fun q r hr => by
    rw [Z.polar_eq_side hr q (1 / 2), eighthTurn_I_pow]
  have hnorm : ∀ (q : Fin (4 * 1)) {r : ℝ}, 0 ≤ r → ‖(r : ℂ) * Complex.I ^ (q : ℕ)‖ = r :=
    fun q r hr => by simp [abs_of_nonneg hr]
  ext x
  constructor
  · rintro ⟨q, r, hq, hr, rfl⟩
    have hpar := (matching_eq_iff Z p q).1 hq
    refine ⟨(r : ℂ) * Complex.I ^ (q : ℕ),
      ⟨?_, by rw [hnorm q (le_trans (by norm_num) hr.1)]; exact hr⟩,
      (hpolar q ⟨le_trans (by norm_num) hr.1, hr.2⟩).symm⟩
    obtain ⟨h0, h1⟩ := I_pow_axis q q (.inl rfl)
    rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with hp | hp
    · simp [hp, h0 (hpar.trans hp)]
    · simp [hp, h1 (hpar.trans hp)]
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    obtain ⟨q, hpar, hq⟩ : ∃ q : Fin (4 * 1), (q : ℕ) % 2 = (p : ℕ) % 2 ∧
        w = (‖w‖ : ℂ) * Complex.I ^ (q : ℕ) := by
      rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with hp | hp
      · rw [if_pos hp] at hw
        rw [hp]
        exact exists_I_pow.1 hw
      · rw [if_neg (by omega)] at hw
        rw [hp]
        exact exists_I_pow.2 hw
    exact ⟨q, ‖w‖, (matching_eq_iff Z p q).2 hpar, hn,
      (congrArg (fun v => Z.planePoint (eighthTurn v)) hq).trans
        (hpolar q ⟨norm_nonneg _, hn.2⟩).symm⟩

end FloerTheory.BorderedSides

end
