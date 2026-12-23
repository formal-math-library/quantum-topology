/-
The parity of the number of crossings of polygons in the plane.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Crossings and turning of polygons

Let a finite family of polygons be permuted by `σ`, the polygon of `σ a` being similar to that of
`a` shifted by one step, as for the periods of a quasi-periodic polygon.  For `2 ≤ d ≤ K` the
segments from `P 0` and from `P d` give a cell, the quadrilateral of the differences of their
ends; its winding number about `0` is odd exactly when the segments cross.  Adding up the cells,
the number of crossing pairs has the parity of the whole number of turns of the polygons.

## Main results

* `PlanarPolygon.cell`: the winding of one cell.
* `PlanarPolygon.exists_turns_eq`: the turning of the polygons is the sum of the far angles and
  `2 π m`, with `m` of the parity of the number of crossings.
-/

open Complex Finset
open scoped Real ComplexConjugate

namespace PlanarPolygon

/-- The area form of the plane. -/
def wedge (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The angle from one vector to another, in `(-π, π]`. -/
noncomputable def angle (u v : ℂ) : ℝ := arg (v / u)

/-- Two vectors are not opposite: neither is `0`, and the segment joining them avoids `0`. -/
def NotOpposite (u v : ℂ) : Prop := u ≠ 0 ∧ v ≠ 0 ∧ angle u v ≠ π

/-- The four areas of a quadrilateral about `0` have one strict sign. -/
def CellCross (a b c d : ℂ) : Prop :=
  (0 < wedge a b ∧ 0 < wedge b c ∧ 0 < wedge c d ∧ 0 < wedge d a) ∨
    (wedge a b < 0 ∧ wedge b c < 0 ∧ wedge c d < 0 ∧ wedge d a < 0)

/-- The imaginary part of `v / u` is the wedge of `u` and `v` over the squared norm of `u`. -/
theorem im_div (u v : ℂ) : (v / u).im = wedge u v / normSq u := by
  rw [Complex.div_im, wedge]; ring

/-- The real part of `v / u` is the inner product of `u` and `v` over the squared norm of `u`. -/
theorem re_div (u v : ℂ) : (v / u).re = (u.re * v.re + u.im * v.im) / normSq u := by
  rw [Complex.div_re]; ring

/-- A nonzero complex number has positive squared norm. -/
theorem normSq_pos' {u : ℂ} (hu : u ≠ 0) : 0 < normSq u := normSq_pos.mpr hu

/-- The angle between two vectors is positive exactly when the area is, or they are opposite. -/
theorem angle_mem_Ioo_of_pos {u v : ℂ} (hu : u ≠ 0) (h : 0 < wedge u v) :
    angle u v ∈ Set.Ioo 0 π := by
  have him : 0 < (v / u).im := by rw [im_div]; exact div_pos h (normSq_pos' hu)
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.mpr him.le) fun e => ?_,
    lt_of_le_of_ne (arg_le_pi _) fun e => ?_⟩
  · have := (arg_eq_zero_iff.mp e.symm).2
    linarith
  · have := (arg_eq_pi_iff.mp e).2
    linarith

/-- The angle between two vectors is negative when the area is. -/
theorem angle_mem_Ioo_of_neg {u v : ℂ} (hu : u ≠ 0) (h : wedge u v < 0) :
    angle u v ∈ Set.Ioo (-π) 0 := by
  have him : (v / u).im < 0 := by rw [im_div]; exact div_neg_of_neg_of_pos h (normSq_pos' hu)
  exact ⟨neg_pi_lt_arg _, arg_neg_iff.mpr him⟩

/-- A vector of the half-plane on the side `η` of the line through `e`, or on the ray of `e`. -/
def InHalf (e : ℂ) (η : ℝ) (w : ℂ) : Prop :=
  0 < η * wedge e w ∨ (wedge e w = 0 ∧ 0 < e.re * w.re + e.im * w.im)

/-- Inside a half-plane the angle is the difference of the arguments. -/
theorem angle_eq_sub {e u v : ℂ} {η : ℝ} (he : e ≠ 0) (hu : InHalf e η u) (hv : InHalf e η v) :
    u ≠ 0 ∧ angle u v = angle e v - angle e u := by
  have hne : ∀ {w : ℂ}, InHalf e η w → w ≠ 0 := by
    rintro w (h | h) rfl <;> simp [wedge] at h
  have hpi : ∀ {w : ℂ}, InHalf e η w → angle e w ∈ Set.Ioo (-π) π ∧
      (0 < η → 0 ≤ angle e w) ∧ (η < 0 → angle e w ≤ 0) ∧ (η = 0 → angle e w = 0) := by
    rintro w (h | ⟨h, h'⟩)
    · rcases lt_trichotomy η 0 with hη | hη | hη
      · have hw : wedge e w < 0 := by nlinarith
        obtain ⟨k1, k2⟩ := angle_mem_Ioo_of_neg he hw
        exact ⟨⟨k1, k2.trans Real.pi_pos⟩, fun k => absurd k (by linarith), fun _ => k2.le,
          fun k => absurd k (by linarith)⟩
      · simp [hη] at h
      · have hw : 0 < wedge e w := by nlinarith
        obtain ⟨k1, k2⟩ := angle_mem_Ioo_of_pos he hw
        exact ⟨⟨by linarith [Real.pi_pos], k2⟩, fun _ => k1.le, fun k => absurd k (by linarith),
          fun k => absurd k (by linarith)⟩
    · have e0 : angle e w = 0 := arg_eq_zero_iff.mpr
        ⟨by rw [re_div]; exact (div_pos h' (normSq_pos' he)).le, by rw [im_div, h, zero_div]⟩
      exact ⟨by rw [e0]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, fun _ => e0.ge,
        fun _ => e0.le, fun _ => e0⟩
  refine ⟨hne hu, ?_⟩
  obtain ⟨⟨u1, u2⟩, u3, u4, u5⟩ := hpi hu
  obtain ⟨⟨v1, v2⟩, v3, v4, v5⟩ := hpi hv
  have hco : ((angle u v : ℝ) : Real.Angle) = ((angle e v - angle e u : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, angle, angle, angle,
      ← arg_div_coe_angle (div_ne_zero (hne hv) he) (div_ne_zero (hne hu) he),
      div_div_div_cancel_right₀ he]
  have hr : -π < angle e v - angle e u ∧ angle e v - angle e u ≤ π := by
    rcases lt_trichotomy η 0 with hη | hη | hη
    · have := u4 hη; have := v4 hη; constructor <;> linarith
    · have := u5 hη; have := v5 hη; constructor <;> linarith [Real.pi_pos]
    · have := u3 hη; have := v3 hη; constructor <;> linarith
  have := congrArg Real.Angle.toReal hco
  rw [angle, arg_coe_angle_toReal_eq_arg, Real.Angle.toReal_coe_eq_self_iff.mpr hr] at this
  exact this

/-- Vectors that are not opposite and span no area lie on one ray. -/
theorem dot_pos {u v : ℂ} (h : NotOpposite u v) (h0 : wedge u v = 0) :
    0 < u.re * v.re + u.im * v.im := by
  obtain ⟨hu, hv, hπ⟩ := h
  have him : (v / u).im = 0 := by rw [im_div, h0, zero_div]
  rcases lt_trichotomy (u.re * v.re + u.im * v.im) 0 with hd | hd | hd
  · refine absurd (arg_eq_pi_iff.mpr ⟨?_, him⟩) hπ
    rw [re_div]
    exact div_neg_of_neg_of_pos hd (normSq_pos' hu)
  · exfalso
    have hre : (v / u).re = 0 := by rw [re_div, hd, zero_div]
    exact div_ne_zero hv hu (Complex.ext hre him)
  · exact hd

/-- A cell with a pair of opposite sides that separates, or with a side through the origin line,
lies in a half-plane. -/
theorem exists_inHalf {a b c d : ℂ} (hp : a + c = b + d) (hab : NotOpposite a b)
    (hbc : NotOpposite b c) (hcd : NotOpposite c d) (hda : NotOpposite d a)
    (h : wedge a b * wedge c d < 0 ∨ wedge a b = 0) :
    ∃ e η, e ≠ 0 ∧ InHalf e η a ∧ InHalf e η b ∧ InHalf e η c ∧ InHalf e η d := by
  have hd : d = a + c - b := by linear_combination (norm := ring_nf) -hp
  rcases h with h | h
  · have k1 : wedge (b - a) a = -wedge a b := by simp [wedge]; ring
    have k2 : wedge (b - a) b = -wedge a b := by simp [wedge]; ring
    have k3 : wedge (b - a) c = wedge c d := by subst hd; simp [wedge]; ring
    have k4 : wedge (b - a) d = wedge c d := by subst hd; simp [wedge]; ring
    have hne : b - a ≠ 0 := by
      intro hz
      rw [hz] at k1
      simp [wedge] at k1
      simp [wedge] at h
      rw [show a.re * b.im - a.im * b.re = 0 by linarith] at h
      simp at h
    refine ⟨b - a, -wedge a b, hne, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
      first | rw [k1] | rw [k2] | rw [k3] | rw [k4]
    all_goals nlinarith [mul_self_pos.mpr (left_ne_zero_of_mul h.ne),
      mul_self_pos.mpr (right_ne_zero_of_mul h.ne)]
  · have ha := hab.1
    have hb := dot_pos hab h
    have hn : 0 < a.re * a.re + a.im * a.im := by
      have := normSq_pos' ha; rwa [normSq_apply] at this
    have e4 : wedge a d = wedge a c := by
      subst hd; simp [wedge] at h ⊢; linarith
    refine ⟨a, if wedge a c = 0 then 1 else wedge a c, ha,
      Or.inr ⟨by simp [wedge]; ring, hn⟩, Or.inr ⟨h, hb⟩, ?_, ?_⟩
    · by_cases hc : wedge a c = 0
      · refine Or.inr ⟨hc, ?_⟩
        have hbc0 : wedge b c = 0 := by
          simp only [wedge] at h hc ⊢
          have : (a.re * a.re + a.im * a.im) * (b.re * c.im - b.im * c.re) = 0 := by
            linear_combination (a.re * b.re + a.im * b.im) * hc -
              (a.re * c.re + a.im * c.im) * h
          exact (mul_eq_zero.mp this).resolve_left hn.ne'
        have hbc1 := dot_pos hbc hbc0
        have e : (a.re * a.re + a.im * a.im) * (b.re * c.re + b.im * c.im) =
            (a.re * b.re + a.im * b.im) * (a.re * c.re + a.im * c.im) + wedge a b * wedge a c := by
          simp only [wedge]; ring
        rw [h, zero_mul, add_zero] at e
        by_contra hle
        nlinarith [mul_pos hn hbc1]
      · exact Or.inl (by rw [if_neg hc]; exact mul_self_pos.mpr hc)
    · by_cases hc : wedge a c = 0
      · refine Or.inr ⟨e4.trans hc, ?_⟩
        have hda0 : wedge d a = 0 := by
          have : wedge d a = -wedge a d := by simp [wedge]; ring
          rw [this, e4, hc, neg_zero]
        have := dot_pos hda hda0
        linarith
      · exact Or.inl (by rw [if_neg hc, e4]; exact mul_self_pos.mpr hc)

/-- The angles round a closed quadrilateral make whole turns. -/
theorem exists_turn {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ k : ℤ, angle a b + angle b c + angle c d + angle d a = 2 * π * k := by
  have h : ((angle a b + angle b c + angle c d + angle d a : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) := by
    simp only [Real.Angle.coe_add, angle, arg_div_coe_angle, ha, hb, hc, hd, ne_eq,
      not_false_eq_true, Real.Angle.coe_zero]
    abel
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  exact ⟨k, by linarith⟩

/-- **One cell.**  For a parallelogram whose sides avoid `0`, the winding number is odd exactly
when the four areas have one strict sign. -/
theorem cell {a b c d : ℂ} (hp : a + c = b + d) (hab : NotOpposite a b)
    (hbc : NotOpposite b c) (hcd : NotOpposite c d) (hda : NotOpposite d a) :
    ∃ k : ℤ, angle a b + angle b c + angle c d + angle d a = 2 * π * k ∧
      (Odd k ↔ CellCross a b c d) := by
  have hπ := Real.pi_pos
  by_cases hX : CellCross a b c d
  · obtain ⟨k, hk⟩ := exists_turn hab.1 hbc.1 hcd.1 hda.1
    refine ⟨k, hk, iff_of_true ?_ hX⟩
    rcases hX with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
    · obtain ⟨l1, u1⟩ := angle_mem_Ioo_of_pos hab.1 s1
      obtain ⟨l2, u2⟩ := angle_mem_Ioo_of_pos hbc.1 s2
      obtain ⟨l3, u3⟩ := angle_mem_Ioo_of_pos hcd.1 s3
      obtain ⟨l4, u4⟩ := angle_mem_Ioo_of_pos hda.1 s4
      have h1 : (0 : ℝ) < k := by nlinarith
      have h2 : (k : ℝ) < 2 := by nlinarith
      have h1' : (0 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 2 := by exact_mod_cast h2
      have : k = 1 := by omega
      exact this ▸ odd_one
    · obtain ⟨l1, u1⟩ := angle_mem_Ioo_of_neg hab.1 s1
      obtain ⟨l2, u2⟩ := angle_mem_Ioo_of_neg hbc.1 s2
      obtain ⟨l3, u3⟩ := angle_mem_Ioo_of_neg hcd.1 s3
      obtain ⟨l4, u4⟩ := angle_mem_Ioo_of_neg hda.1 s4
      have h1 : (k : ℝ) < 0 := by nlinarith
      have h2 : (-2 : ℝ) < k := by nlinarith
      have h1' : k < 0 := by exact_mod_cast h1
      have h2' : (-2 : ℤ) < k := by exact_mod_cast h2
      have : k = -1 := by omega
      exact this ▸ ⟨-1, by norm_num⟩
  · refine ⟨0, ?_, iff_of_false (by simp) hX⟩
    have half : ∃ e η, e ≠ 0 ∧ InHalf e η a ∧ InHalf e η b ∧ InHalf e η c ∧ InHalf e η d := by
      have T : wedge a b + wedge c d = wedge b c + wedge d a := by
        have hd : d = a + c - b := by linear_combination (norm := ring_nf) -hp
        subst hd; simp [wedge]; ring
      rcases lt_trichotomy (wedge a b * wedge c d) 0 with h | h | h
      · exact exists_inHalf hp hab hbc hcd hda (Or.inl h)
      · rcases mul_eq_zero.mp h with h | h
        · exact exists_inHalf hp hab hbc hcd hda (Or.inr h)
        · obtain ⟨e, η, he, hc', hd', ha', hb'⟩ := exists_inHalf (a := c) (b := d) (c := a)
            (d := b) (by linear_combination hp) hcd hda hab hbc (Or.inr h)
          exact ⟨e, η, he, ha', hb', hc', hd'⟩
      · rcases lt_trichotomy (wedge b c * wedge d a) 0 with h' | h' | h'
        · obtain ⟨e, η, he, hb', hc', hd', ha'⟩ := exists_inHalf (a := b) (b := c) (c := d)
            (d := a) (by linear_combination -hp) hbc hcd hda hab (Or.inl h')
          exact ⟨e, η, he, ha', hb', hc', hd'⟩
        · rcases mul_eq_zero.mp h' with h' | h'
          · obtain ⟨e, η, he, hb', hc', hd', ha'⟩ := exists_inHalf (a := b) (b := c) (c := d)
              (d := a) (by linear_combination -hp) hbc hcd hda hab (Or.inr h')
            exact ⟨e, η, he, ha', hb', hc', hd'⟩
          · obtain ⟨e, η, he, hd', ha', hb', hc'⟩ := exists_inHalf (a := d) (b := a) (c := b)
              (d := c) (by linear_combination -hp) hda hab hbc hcd (Or.inr h')
            exact ⟨e, η, he, ha', hb', hc', hd'⟩
        · exfalso
          rcases mul_pos_iff.mp h with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
            rcases mul_pos_iff.mp h' with ⟨q1, q2⟩ | ⟨q1, q2⟩
          · exact hX (Or.inl ⟨p1, q1, p2, q2⟩)
          · linarith
          · linarith
          · exact hX (Or.inr ⟨p1, q1, p2, q2⟩)
    obtain ⟨e, η, he, ha', hb', hc', hd'⟩ := half
    rw [(angle_eq_sub he ha' hb').2, (angle_eq_sub he hb' hc').2, (angle_eq_sub he hc' hd').2,
      (angle_eq_sub he hd' ha').2]
    push_cast; ring

/-- The angle through the sum of two vectors is the angle between them. -/
theorem angle_add_angle {u v : ℂ} (h : NotOpposite u v) :
    u + v ≠ 0 ∧ angle u (u + v) + angle (u + v) v = angle u v := by
  have hu := h.1
  obtain ⟨η, hu', hv', hs'⟩ : ∃ η, InHalf u η u ∧ InHalf u η v ∧ InHalf u η (u + v) := by
    have hn : 0 < u.re * u.re + u.im * u.im := by
      have := normSq_pos' hu; rwa [normSq_apply] at this
    have hs : wedge u (u + v) = wedge u v := by simp [wedge]; ring
    refine ⟨if wedge u v = 0 then 1 else wedge u v, Or.inr ⟨by simp [wedge]; ring, hn⟩, ?_, ?_⟩
    · by_cases hc : wedge u v = 0
      · exact Or.inr ⟨hc, dot_pos h hc⟩
      · exact Or.inl (by rw [if_neg hc]; exact mul_self_pos.mpr hc)
    · by_cases hc : wedge u v = 0
      · refine Or.inr ⟨hs.trans hc, ?_⟩
        have := dot_pos h hc
        simp only [Complex.add_re, Complex.add_im]; nlinarith
      · exact Or.inl (by rw [if_neg hc, hs]; exact mul_self_pos.mpr hc)
  obtain ⟨hne, e1⟩ := angle_eq_sub hu hs' hv'
  refine ⟨hne, ?_⟩
  rw [e1]; ring

/-- The difference of two vertices. -/
def chord (P : ℤ → ℂ) (i j : ℤ) : ℂ := P j - P i

open Classical in
/-- The number of crossing pairs of segments `0`, `d` with `2 ≤ d ≤ K`, in all the links. -/
noncomputable def crossings {α : Type*} [Fintype α] (P : α → ℤ → ℂ) (K : ℕ) : ℕ :=
  ((univ ×ˢ Icc 2 K).filter fun q : α × ℕ =>
    CellCross (chord (P q.1) 0 q.2) (chord (P q.1) 1 q.2) (chord (P q.1) 1 (q.2 + 1))
      (chord (P q.1) 0 (q.2 + 1))).card

/-- The angles at the far end of the range of crossings. -/
noncomputable def farAngles {α : Type*} [Fintype α] (P : α → ℤ → ℂ) (K : ℕ) : ℝ :=
  ∑ a, (angle (chord (P a) 0 (K + 1)) (chord (P a) 1 (K + 1)) +
    angle (chord (P a) 0 K) (chord (P a) 0 (K + 1)))

/-- **Parity of the crossings of polygons.**  When the permutation `σ` shifts the polygons by one
step, their turning is the sum of the far angles and `2 π m`, with `m` of the parity of the
number of crossings. -/
theorem exists_turns_eq {α : Type*} [Fintype α] {P : α → ℤ → ℂ} (σ : Equiv.Perm α) {K : ℕ}
    (hK : 2 ≤ K)
    (hP : ∀ a i j k l, angle (chord (P (σ a)) i j) (chord (P (σ a)) k l) =
      angle (chord (P a) (i + 1) (j + 1)) (chord (P a) (k + 1) (l + 1)))
    (hh : ∀ a (d : ℕ), 2 ≤ d → d ≤ K + 1 → NotOpposite (chord (P a) 0 d) (chord (P a) 1 d))
    (hg : ∀ a (d : ℕ), 1 ≤ d → d ≤ K →
      NotOpposite (chord (P a) 0 d) (chord (P a) 0 (d + 1)))
    (hturn : ∀ a, NotOpposite (chord (P a) 0 1) (chord (P a) 1 2)) :
    ∃ m : ℤ, ∑ a, angle (chord (P a) 0 1) (chord (P a) 1 2) = farAngles P K + 2 * π * m ∧
      (Even m ↔ Even (crossings P K)) := by
  classical
  -- horizontal and vertical sums on the diagonals
  let fH : ℕ → α → ℝ := fun d a => angle (chord (P a) 0 d) (chord (P a) 1 d)
  let fG : ℕ → α → ℝ := fun d a => angle (chord (P a) 0 d) (chord (P a) 0 (d + 1))
  have hcell : ∀ (a : α) (d : ℕ), 2 ≤ d → d ≤ K → ∃ k : ℤ,
      fH d a + fG (d - 1) (σ a) - fH (d + 1) a - fG d a = 2 * π * k ∧
      (Odd k ↔ CellCross (chord (P a) 0 d) (chord (P a) 1 d) (chord (P a) 1 (d + 1))
        (chord (P a) 0 (d + 1))) := by
    intro a d h2 hd
    have e0 : ((d - 1 : ℕ) : ℤ) + 1 = d := by omega
    have es : fG (d - 1) (σ a) = angle (chord (P a) 1 d) (chord (P a) 1 (d + 1)) := by
      simp only [fG]
      rw [hP, zero_add, e0]
    have e1 := hh a d h2 (by omega)
    have e3 := hh a (d + 1) (by omega) (by omega)
    have e4 := hg a d (by omega) hd
    push_cast at e3
    have e2 : NotOpposite (chord (P a) 1 d) (chord (P a) 1 (d + 1)) := by
      refine ⟨e1.2.1, e3.2.1, ?_⟩
      rw [← es]
      exact (hg (σ a) (d - 1) (by omega) (by omega)).2.2
    have sw : ∀ {u v : ℂ}, NotOpposite u v → NotOpposite v u ∧ angle v u = -angle u v := by
      intro u v h
      obtain ⟨hu, hv, hπ⟩ := h
      have e : angle v u = -angle u v := by
        simp only [angle] at hπ
        rw [angle, angle, ← inv_div, arg_inv, if_neg hπ]
      refine ⟨⟨hv, hu, ?_⟩, e⟩
      rw [e]
      intro hh
      have := neg_pi_lt_arg (v / u)
      simp only [angle] at hh
      linarith
    obtain ⟨k, hk, hodd⟩ := cell (by simp [chord]; ring) e1 e2 (sw e3).1 (sw e4).1
    refine ⟨k, ?_, hodd⟩
    rw [← hk, (sw e3).2, (sw e4).2, es]
    simp only [fH, fG]
    push_cast
    ring
  choose! kf hkf using hcell
  have hsum : ∀ d : ℕ, 2 ≤ d → d ≤ K →
      2 * π * (∑ a, (kf a d : ℝ)) =
      (∑ a, fH d a) + (∑ a, fG (d - 1) a) - (∑ a, fH (d + 1) a) - ∑ a, fG d a := by
    intro d h2 hd
    rw [Finset.mul_sum, ← Equiv.sum_comp σ (fG (d - 1)), ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => ((hkf a d h2 hd).1).symm
  -- telescope over the diagonals
  have htel : ∀ M : ℕ, 1 ≤ M → M ≤ K →
      2 * π * (∑ d ∈ Icc 2 M, ∑ a, (kf a d : ℝ)) =
      (∑ a, fH 2 a) + (∑ a, fG 1 a) - (∑ a, fH (M + 1) a) - ∑ a, fG M a := by
    intro M h1 hM
    induction M with
    | zero => omega
    | succ M ih =>
      rcases Nat.eq_zero_or_pos M with rfl | hM0
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih hM0 (by omega),
          hsum (M + 1) (by omega) hM, Nat.add_sub_cancel]
        ring
  have hT := htel K (by omega) le_rfl
  -- the turning
  have hturns : (∑ a, fH 2 a) + (∑ a, fG 1 a) =
      ∑ a, angle (chord (P a) 0 1) (chord (P a) 1 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨-, e⟩ := angle_add_angle (hturn a)
    have es : chord (P a) 0 1 + chord (P a) 1 2 = chord (P a) 0 2 := by simp [chord]
    rw [← e, es]
    simp only [fH, fG]
    norm_num
    ring
  refine ⟨∑ d ∈ Icc 2 K, ∑ a, kf a d, ?_, ?_⟩
  · push_cast
    rw [← hturns, farAngles, Finset.sum_add_distrib]
    simp only [fH, fG] at hT ⊢
    push_cast at hT ⊢
    linarith
  · have hpar : (((∑ d ∈ Icc 2 K, ∑ a, kf a d) : ℤ) : ZMod 2) =
        ((crossings P K : ℕ) : ZMod 2) := by
      rw [crossings, Finset.sum_comm, ← Finset.sum_product', Finset.natCast_card_filter]
      push_cast
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨-, hq2⟩ := Finset.mem_product.mp hq
      obtain ⟨h2, hd⟩ := Finset.mem_Icc.mp hq2
      have hodd := (hkf q.1 q.2 h2 hd).2
      by_cases hX : CellCross (chord (P q.1) 0 q.2) (chord (P q.1) 1 q.2)
          (chord (P q.1) 1 (q.2 + 1)) (chord (P q.1) 0 (q.2 + 1))
      · rw [if_pos hX]
        exact ZMod.intCast_eq_one_iff_odd.mpr (hodd.mpr hX)
      · rw [if_neg hX]
        refine ZMod.intCast_eq_zero_iff_even.mpr ?_
        exact Int.not_odd_iff_even.mp (fun h => hX (hodd.mp h))
    rw [← ZMod.intCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, hpar]

end PlanarPolygon
