/-
Components of different colours of a drawn diagram cross an even number of times.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic

/-!
# The parity of the crossings of two colours

The segments of one colour of a drawn diagram form closed polygons, and two closed polygons in
general position cross an even number of times.  So a sign that depends on the two colours at a
crossing alone has no effect on the product over the crossings of different colours.

After a shear no segment is upright.  Two segments that meet at no end cross exactly if the number
of ends that lie below the other segment, for the first, and above it, for the second, is odd.
Every end point belongs to two segments of its colour, so these numbers add up to an even one.

## Main results

* `GlFoam.CrossingParity.ind_segments`: the count for two segments.
* `GlFoam.DrawnDiagram.even_card_crossings`: two colours cross an even number of times.
* `GlFoam.DrawnDiagram.prod_crossings_eq_one`: signs at crossings of different colours cancel.
-/

open Finset

namespace GlFoam

namespace CrossingParity

/-- The number `x` lies strictly between `u` and `v`. -/
def Between (x u v : ℝ) : Prop :=
  (u < x ∧ x < v) ∨ (v < x ∧ x < u)

theorem between_comm {x u v : ℝ} : Between x u v ↔ Between x v u :=
  or_comm

theorem between_iff {x u v : ℝ} (h : u < v) : Between x u v ↔ u < x ∧ x < v :=
  ⟨fun h' => h'.elim id fun h'' => absurd (h''.1.trans h''.2) (not_lt.2 h.le), Or.inl⟩

open Classical in
/-- The number of a proposition modulo two: one if it holds. -/
noncomputable def ind (p : Prop) : ZMod 2 :=
  if p then 1 else 0

theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 :=
  if_neg h

theorem ind_not_iff (p q : Prop) : ind (¬ (p ↔ q)) + ind p + ind q = 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq] <;> decide

/-- An affine function vanishes inside an interval if its signs at the ends differ. -/
theorem exists_zero_iff {m k l r : ℝ} (hlr : l < r) (hl : m * l + k ≠ 0) (hr : m * r + k ≠ 0) :
    (∃ x, l < x ∧ x < r ∧ m * x + k = 0) ↔ ¬ (0 < m * l + k ↔ 0 < m * r + k) := by
  constructor
  · rintro ⟨x, h1, h2, h3⟩ h
    have hm : m ≠ 0 := fun h0 => hl (by rw [h0] at h3 ⊢; linarith)
    rcases lt_or_gt_of_ne hm with hm | hm
    · have e1 : 0 < m * l + k := by nlinarith
      have e2 := h.1 e1
      nlinarith
    · have e1 : 0 < m * r + k := by nlinarith
      have e2 := h.2 e1
      nlinarith
  · intro h
    have hm : m ≠ 0 := fun h0 => h (by simp [h0])
    have hlr' : (0 < m * l + k ∧ m * r + k < 0) ∨ (m * l + k < 0 ∧ 0 < m * r + k) := by
      rcases lt_or_gt_of_ne hl with h1 | h1 <;> rcases lt_or_gt_of_ne hr with h2 | h2
      · exact absurd ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩ h
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd ⟨fun _ => h2, fun _ => h1⟩ h
    refine ⟨-k / m, ?_, ?_, by field_simp; ring⟩
    · rcases hlr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : m < 0 := by nlinarith
        rw [lt_div_iff_of_neg this]
        linarith
      · have : 0 < m := by nlinarith
        rw [lt_div_iff₀ this]
        linarith
    · rcases hlr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : m < 0 := by nlinarith
        rw [div_lt_iff_of_neg this]
        linarith
      · have : 0 < m := by nlinarith
        rw [div_lt_iff₀ this]
        linarith

/-- The case of `ind_crossing` in which the first interval starts first. -/
theorem ind_crossing_of_lt {m k a b c d : ℝ} (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (hbc : b ≠ c) (hbd : b ≠ d) (hb : Between b c d → m * b + k ≠ 0)
    (hc : Between c a b → m * c + k ≠ 0) (hd : Between d a b → m * d + k ≠ 0) :
    ind (∃ x, Between x a b ∧ Between x c d ∧ m * x + k = 0) +
      (ind (Between a c d ∧ 0 < m * a + k) + ind (Between b c d ∧ 0 < m * b + k)) +
      (ind (Between c a b ∧ 0 < m * c + k) + ind (Between d a b ∧ 0 < m * d + k)) = 0 := by
  simp only [between_iff h1, between_iff h2] at hb hc hd ⊢
  have e1 : ¬ ((c < a ∧ a < d) ∧ 0 < m * a + k) := fun h => by linarith [h.1.1]
  rcases lt_or_gt_of_ne hbc with h4 | h4
  · have e0 : ¬ ∃ x, (a < x ∧ x < b) ∧ (c < x ∧ x < d) ∧ m * x + k = 0 := by
      rintro ⟨x, ⟨-, h⟩, ⟨h', -⟩, -⟩
      linarith
    have e2 : ¬ ((c < b ∧ b < d) ∧ 0 < m * b + k) := fun h => by linarith [h.1.1]
    have e3 : ¬ ((a < c ∧ c < b) ∧ 0 < m * c + k) := fun h => by linarith [h.1.2]
    have e4 : ¬ ((a < d ∧ d < b) ∧ 0 < m * d + k) := fun h => by linarith [h.1.2]
    simp only [ind_of_not e0, ind_of_not e1, ind_of_not e2, ind_of_not e3, ind_of_not e4, add_zero]
  have e3 : ((a < c ∧ c < b) ∧ 0 < m * c + k) ↔ 0 < m * c + k := and_iff_right ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hbd with h5 | h5
  · have e0 : (∃ x, (a < x ∧ x < b) ∧ (c < x ∧ x < d) ∧ m * x + k = 0) ↔
        ¬ (0 < m * c + k ↔ 0 < m * b + k) := by
      rw [← exists_zero_iff h4 (hc ⟨h3, h4⟩) (hb ⟨h4, h5⟩)]
      exact exists_congr fun x => ⟨fun h => ⟨h.2.1.1, h.1.2, h.2.2⟩,
        fun h => ⟨⟨h3.trans h.1, h.2.1⟩, ⟨h.1, h.2.1.trans h5⟩, h.2.2⟩⟩
    have e2 : ((c < b ∧ b < d) ∧ 0 < m * b + k) ↔ 0 < m * b + k := and_iff_right ⟨h4, h5⟩
    have e4 : ¬ ((a < d ∧ d < b) ∧ 0 < m * d + k) := fun h => by linarith [h.1.2]
    simp only [e0, e2, e3, ind_of_not e1, ind_of_not e4]
    linear_combination ind_not_iff (0 < m * c + k) (0 < m * b + k)
  · have e0 : (∃ x, (a < x ∧ x < b) ∧ (c < x ∧ x < d) ∧ m * x + k = 0) ↔
        ¬ (0 < m * c + k ↔ 0 < m * d + k) := by
      rw [← exists_zero_iff h2 (hc ⟨h3, h4⟩) (hd ⟨h3.trans h2, h5⟩)]
      exact exists_congr fun x => ⟨fun h => ⟨h.2.1.1, h.2.1.2, h.2.2⟩,
        fun h => ⟨⟨h3.trans h.1, h.2.1.trans h5⟩, ⟨h.1, h.2.1⟩, h.2.2⟩⟩
    have e2 : ¬ ((c < b ∧ b < d) ∧ 0 < m * b + k) := fun h => by linarith [h.1.2]
    have e4 : ((a < d ∧ d < b) ∧ 0 < m * d + k) ↔ 0 < m * d + k :=
      and_iff_right ⟨h3.trans h2, h5⟩
    simp only [e0, e3, e4, ind_of_not e1, ind_of_not e2]
    linear_combination ind_not_iff (0 < m * c + k) (0 < m * d + k)

/-- The case of `ind_crossing` in which both intervals are given in their order. -/
theorem ind_crossing_of_lt_lt {m k a b c d : ℝ} (h1 : a < b) (h2 : c < d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (ha : Between a c d → m * a + k ≠ 0)
    (hb : Between b c d → m * b + k ≠ 0) (hc : Between c a b → m * c + k ≠ 0)
    (hd : Between d a b → m * d + k ≠ 0) :
    ind (∃ x, Between x a b ∧ Between x c d ∧ m * x + k = 0) +
      (ind (Between a c d ∧ 0 < m * a + k) + ind (Between b c d ∧ 0 < m * b + k)) +
      (ind (Between c a b ∧ 0 < m * c + k) + ind (Between d a b ∧ 0 < m * d + k)) = 0 := by
  rcases lt_or_gt_of_ne hac with h3 | h3
  · exact ind_crossing_of_lt h1 h2 h3 hbc hbd hb hc hd
  · have e : (∃ x, Between x a b ∧ Between x c d ∧ m * x + k = 0) ↔
        ∃ x, Between x c d ∧ Between x a b ∧ m * x + k = 0 :=
      exists_congr fun x => by tauto
    rw [e]
    linear_combination ind_crossing_of_lt h2 h1 h3 had.symm hbd.symm hd ha hb

/-- An affine function `m x + k` vanishes in the common part of two intervals exactly if it is
positive at an odd number of those ends that lie inside the other interval. -/
theorem ind_crossing {m k a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (ha : Between a c d → m * a + k ≠ 0)
    (hb : Between b c d → m * b + k ≠ 0) (hc : Between c a b → m * c + k ≠ 0)
    (hd : Between d a b → m * d + k ≠ 0) :
    ind (∃ x, Between x a b ∧ Between x c d ∧ m * x + k = 0) +
      (ind (Between a c d ∧ 0 < m * a + k) + ind (Between b c d ∧ 0 < m * b + k)) +
      (ind (Between c a b ∧ 0 < m * c + k) + ind (Between d a b ∧ 0 < m * d + k)) = 0 := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · exact ind_crossing_of_lt_lt h1 h2 hac had hbc hbd ha hb hc hd
  · simp only [between_comm (u := c)] at ha hb ⊢
    linear_combination ind_crossing_of_lt_lt h1 h2 had hac hbd hbc ha hb hd hc
  · simp only [between_comm (u := a)] at hc hd ⊢
    linear_combination ind_crossing_of_lt_lt h1 h2 hbc hbd hac had hb ha hc hd
  · simp only [between_comm (u := a), between_comm (u := c)] at ha hb hc hd ⊢
    linear_combination ind_crossing_of_lt_lt h1 h2 hbd hbc had hac hb ha hd hc

/-- The first coordinate of a point after a shear. -/
def shear (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + t * p.2

theorem ext_of_shear {t : ℝ} {p q : ℝ × ℝ} (h : shear t p = shear t q) (h2 : p.2 = q.2) :
    p = q := by
  refine Prod.ext ?_ h2
  unfold shear at h
  rw [h2] at h
  linarith

/-- The slope of a segment after a shear. -/
noncomputable def slopeOf (t : ℝ) (u v : ℝ × ℝ) : ℝ :=
  (v.2 - u.2) / (shear t v - shear t u)

/-- The height of a segment over `x` after a shear. -/
noncomputable def heightOf (t : ℝ) (u v : ℝ × ℝ) (x : ℝ) : ℝ :=
  u.2 + slopeOf t u v * (x - shear t u)

theorem mem_openSegment_iff {t : ℝ} {u v p : ℝ × ℝ} (h : shear t u ≠ shear t v) :
    p ∈ openSegment ℝ u v ↔
      Between (shear t p) (shear t u) (shear t v) ∧ heightOf t u v (shear t p) = p.2 := by
  have h0 : shear t v - shear t u ≠ 0 := sub_ne_zero.2 h.symm
  have e : ∀ θ : ℝ, shear t (u + θ • (v - u)) = shear t u + θ * (shear t v - shear t u) := by
    intro θ
    simp only [shear, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    ring
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    rw [e]
    constructor
    · rcases lt_or_gt_of_ne h with h3 | h3
      · left
        constructor <;> nlinarith
      · right
        constructor <;> nlinarith
    · simp only [heightOf, slopeOf, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      ring
  · rintro ⟨h1, h2⟩
    refine ⟨(shear t p - shear t u) / (shear t v - shear t u), ?_, ?_⟩
    · rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have : 0 < shear t v - shear t u := by linarith
        exact ⟨div_pos (by linarith) this, (div_lt_one this).2 (by linarith)⟩
      · have : shear t v - shear t u < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg (by linarith) this, (div_lt_one_of_neg this).2 (by linarith)⟩
    · refine ext_of_shear (t := t) ?_ ?_
      · rw [e, div_mul_cancel₀ _ h0]
        ring
      · rw [← h2]
        simp only [heightOf, slopeOf, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        ring

/-- The point lies below the segment. -/
def Below (t : ℝ) (p u v : ℝ × ℝ) : Prop :=
  Between (shear t p) (shear t u) (shear t v) ∧ p.2 < heightOf t u v (shear t p)

/-- The point lies above the segment. -/
def Above (t : ℝ) (p u v : ℝ × ℝ) : Prop :=
  Between (shear t p) (shear t u) (shear t v) ∧ heightOf t u v (shear t p) < p.2

/-- Two segments cross exactly if the number of ends of the first below the second and of ends of
the second above the first is odd. -/
theorem ind_segments {t : ℝ} {a b c d : ℝ × ℝ} (hab : shear t a ≠ shear t b)
    (hcd : shear t c ≠ shear t d) (hac : shear t a ≠ shear t c) (had : shear t a ≠ shear t d)
    (hbc : shear t b ≠ shear t c) (hbd : shear t b ≠ shear t d) (ha : a ∉ openSegment ℝ c d)
    (hb : b ∉ openSegment ℝ c d) (hc : c ∉ openSegment ℝ a b) (hd : d ∉ openSegment ℝ a b) :
    ind (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty +
      (ind (Below t a c d) + ind (Below t b c d)) +
      (ind (Above t c a b) + ind (Above t d a b)) = 0 := by
  have hab0 : shear t b - shear t a ≠ 0 := sub_ne_zero.2 hab.symm
  have hcd0 : shear t d - shear t c ≠ 0 := sub_ne_zero.2 hcd.symm
  have key := ind_crossing (m := slopeOf t c d - slopeOf t a b)
    (k := c.2 - slopeOf t c d * shear t c - (a.2 - slopeOf t a b * shear t a)) hab hcd hac had hbc
    hbd
  have hφ : ∀ x, (slopeOf t c d - slopeOf t a b) * x +
      (c.2 - slopeOf t c d * shear t c - (a.2 - slopeOf t a b * shear t a)) =
        heightOf t c d x - heightOf t a b x := fun x => by
    unfold heightOf
    ring
  have ea : heightOf t a b (shear t a) = a.2 := by simp [heightOf]
  have eb : heightOf t a b (shear t b) = b.2 := by
    unfold heightOf slopeOf
    field_simp
    ring
  have ec : heightOf t c d (shear t c) = c.2 := by simp [heightOf]
  have ed : heightOf t c d (shear t d) = d.2 := by
    unfold heightOf slopeOf
    field_simp
    ring
  simp only [hφ, ea, eb, ec, ed, sub_pos, ne_eq, sub_eq_zero] at key
  replace key := key (fun h h' => ha ((mem_openSegment_iff hcd).2 ⟨h, h'⟩))
    (fun h h' => hb ((mem_openSegment_iff hcd).2 ⟨h, h'⟩))
    (fun h h' => hc ((mem_openSegment_iff hab).2 ⟨h, h'.symm⟩))
    (fun h h' => hd ((mem_openSegment_iff hab).2 ⟨h, h'.symm⟩))
  have e : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      ∃ x, Between x (shear t a) (shear t b) ∧ Between x (shear t c) (shear t d) ∧
        heightOf t c d x = heightOf t a b x := by
    constructor
    · rintro ⟨p, h1, h2⟩
      rw [mem_openSegment_iff hab] at h1
      rw [mem_openSegment_iff hcd] at h2
      exact ⟨shear t p, h1.1, h2.1, h2.2.trans h1.2.symm⟩
    · rintro ⟨x, h1, h2, h3⟩
      have hx : shear t (x - t * heightOf t a b x, heightOf t a b x) = x := by
        simp [shear]
      refine ⟨(x - t * heightOf t a b x, heightOf t a b x), (mem_openSegment_iff hab).2 ?_,
        (mem_openSegment_iff hcd).2 ?_⟩
      · rw [hx]
        exact ⟨h1, rfl⟩
      · rw [hx]
        exact ⟨h2, h3⟩
  rw [e]
  exact key

/-- If two segments cross and are not parallel, no end of the first is on the second. -/
theorem notMem_openSegment_of_det {a b c d x : ℝ × ℝ}
    (h : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0) (h1 : x ∈ openSegment ℝ a b)
    (h2 : x ∈ openSegment ℝ c d) : a ∉ openSegment ℝ c d ∧ b ∉ openSegment ℝ c d := by
  rw [openSegment_eq_image'] at h1 h2
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := h1
  obtain ⟨s, -, hs⟩ := h2
  have e1 := congrArg Prod.fst hs
  have e2 := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] at e1 e2
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨q, -, hq⟩
    have f1 := congrArg Prod.fst hq
    have f2 := congrArg Prod.snd hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at f1 f2
    refine h ((mul_eq_zero_iff_left hr0.ne').1 ?_)
    linear_combination (d.2 - c.2) * (f1 - e1) - (d.1 - c.1) * (f2 - e2)
  · rintro ⟨q, -, hq⟩
    have f1 := congrArg Prod.fst hq
    have f2 := congrArg Prod.snd hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at f1 f2
    refine h ((mul_eq_zero_iff_left (sub_pos.2 hr1).ne').1 ?_)
    linear_combination -(d.2 - c.2) * (f1 - e1) + (d.1 - c.1) * (f2 - e2)

end CrossingParity

namespace DrawnDiagram

open CrossingParity

variable (D : DrawnDiagram)

/-- After some shear the different ends of segments have different first coordinates. -/
theorem exists_shear :
    ∃ t : ℝ, ∀ e f, shear t (D.tail e) = shear t (D.tail f) → D.tail e = D.tail f := by
  obtain ⟨t, ht⟩ := (Set.finite_range fun x : Fin D.numEdges × Fin D.numEdges =>
    ((D.tail x.1).1 - (D.tail x.2).1) / ((D.tail x.2).2 - (D.tail x.1).2)).exists_notMem
  refine ⟨t, fun e f h => ?_⟩
  by_cases h2 : (D.tail e).2 = (D.tail f).2
  · exact ext_of_shear h h2
  · refine absurd ⟨(e, f), ?_⟩ ht
    have h0 : (D.tail f).2 - (D.tail e).2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
    simp only [shear] at h
    rw [div_eq_iff h0]
    linarith

/-- A function of points modulo two adds up to zero over both ends of the segments of a colour. -/
theorem sum_ends (a : ℕ) (g : ℝ × ℝ → ZMod 2) :
    ∑ e with D.colour e = a, (g (D.tail e) + g (D.head e)) = 0 := by
  have h : ∑ e with D.colour e = a, g (D.head e) = ∑ e with D.colour e = a, g (D.tail e) := by
    rw [sum_filter, sum_filter,
      ← Equiv.sum_comp D.succEdge fun e => if D.colour e = a then g (D.tail e) else 0]
    refine sum_congr rfl fun e _ => ?_
    rw [D.colour_next e (D.succEdge e) (D.tail_succEdge e), D.tail_succEdge]
  rw [sum_add_distrib, h]
  exact CharTwo.add_self_eq_zero _

/-- Segments of different colours have different ends. -/
theorem ends_ne {e f : Fin D.numEdges} (h : D.colour e ≠ D.colour f) :
    D.tail e ≠ D.tail f ∧ D.tail e ≠ D.head f ∧ D.head e ≠ D.tail f ∧ D.head e ≠ D.head f := by
  refine ⟨fun h' => h ?_, fun h' => h (D.colour_next f e h'),
    fun h' => h (D.colour_next e f h'.symm).symm, fun h' => h (by rw [D.head_injective h'])⟩
  obtain ⟨g, hg, -⟩ := D.existsUnique_prev e
  rw [D.colour_next g e hg.symm, D.colour_next g f (h'.symm.trans hg.symm)]

/-- The two segments form a crossing. -/
def Crosses (e f : Fin D.numEdges) : Prop :=
  ∃ c, (D.leftStrand c = e ∧ D.rightStrand c = f) ∨ (D.leftStrand c = f ∧ D.rightStrand c = e)

/-- Segments of different colours form a crossing if they meet, and then not at an end. -/
theorem crosses_facts {e f : Fin D.numEdges} (h : D.colour e ≠ D.colour f) :
    (D.Crosses e f ↔ (openSegment ℝ (D.tail e) (D.head e) ∩
        openSegment ℝ (D.tail f) (D.head f)).Nonempty) ∧
      D.tail e ∉ openSegment ℝ (D.tail f) (D.head f) ∧
      D.head e ∉ openSegment ℝ (D.tail f) (D.head f) ∧
      D.tail f ∉ openSegment ℝ (D.tail e) (D.head e) ∧
      D.head f ∉ openSegment ℝ (D.tail e) (D.head e) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.ends_ne h
  by_cases hc : D.Crosses e f
  · have key : ∀ {a b c d : ℝ × ℝ},
        (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0 →
        (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty →
        a ∉ openSegment ℝ c d ∧ b ∉ openSegment ℝ c d ∧ c ∉ openSegment ℝ a b ∧
          d ∉ openSegment ℝ a b := by
      rintro a b c d hd ⟨x, hx, hx'⟩
      obtain ⟨k1, k2⟩ := notMem_openSegment_of_det hd hx hx'
      exact ⟨k1, k2, notMem_openSegment_of_det (fun e => hd (by linarith)) hx' hx⟩
    obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := id hc
    · exact ⟨iff_of_true hc (D.strands_cross c).2, key (D.strands_cross c).1 (D.strands_cross c).2⟩
    · obtain ⟨k1, k2, k3, k4⟩ := key (D.strands_cross c).1 (D.strands_cross c).2
      exact ⟨iff_of_true hc (Set.inter_comm _ _ ▸ (D.strands_cross c).2), k3, k4, k1, k2⟩
  · have hm := D.meet e f (fun h' => h (by rw [h'])) fun c => by
      constructor <;> rintro ⟨rfl, rfl⟩ <;> refine hc ⟨c, ?_⟩ <;>
        rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> simp [hl, hr]
    have hm' : Disjoint (segment ℝ (D.tail e) (D.head e)) (segment ℝ (D.tail f) (D.head f)) := by
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨rfl | rfl, h' | h'⟩ := hm ⟨hx, hx'⟩
      · exact h1 h'
      · exact h2 h'
      · exact h3 h'
      · exact h4 h'
    have hs := openSegment_subset_segment ℝ (D.tail e) (D.head e)
    have hs' := openSegment_subset_segment ℝ (D.tail f) (D.head f)
    refine ⟨iff_of_false hc ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, hx, hx'⟩
      exact Set.disjoint_left.1 hm' (hs hx) (hs' hx')
    · exact fun hx => Set.disjoint_left.1 hm' (left_mem_segment ℝ _ _) (hs' hx)
    · exact fun hx => Set.disjoint_left.1 hm' (right_mem_segment ℝ _ _) (hs' hx)
    · exact fun hx => Set.disjoint_left.1 hm' (hs hx) (left_mem_segment ℝ _ _)
    · exact fun hx => Set.disjoint_left.1 hm' (hs hx) (right_mem_segment ℝ _ _)

/-- The pairs of segments of two colours that form a crossing are even in number. -/
theorem sum_crosses {a b : ℕ} (h : a ≠ b) :
    ∑ e with D.colour e = a, ∑ f with D.colour f = b, ind (D.Crosses e f) = 0 := by
  obtain ⟨t, ht⟩ := D.exists_shear
  have key : ∀ e ∈ univ.filter (D.colour · = a), ∀ f ∈ univ.filter (D.colour · = b),
      ind (D.Crosses e f) =
        (ind (Below t (D.tail e) (D.tail f) (D.head f)) +
          ind (Below t (D.head e) (D.tail f) (D.head f))) +
        (ind (Above t (D.tail f) (D.tail e) (D.head e)) +
          ind (Above t (D.head f) (D.tail e) (D.head e))) := by
    intro e he f hf
    rw [mem_filter] at he hf
    have hne : D.colour e ≠ D.colour f := by rwa [he.2, hf.2]
    obtain ⟨h0, k1, k2, k3, k4⟩ := D.crosses_facts hne
    obtain ⟨h1, h2, h3, h4⟩ := D.ends_ne hne
    have h5 := D.tail_ne_head e
    have h6 := D.tail_ne_head f
    simp only [← D.tail_succEdge] at h1 h2 h3 h4 h5 h6 h0 k1 k2 k3 k4 ⊢
    rw [h0, ← CharTwo.add_eq_zero, ← add_assoc]
    exact ind_segments (fun h => h5 (ht _ _ h)) (fun h => h6 (ht _ _ h)) (fun h => h1 (ht _ _ h))
      (fun h => h2 (ht _ _ h)) (fun h => h3 (ht _ _ h)) (fun h => h4 (ht _ _ h)) k1 k2 k3 k4
  have e1 : ∑ e with D.colour e = a, ∑ f with D.colour f = b,
      (ind (Below t (D.tail e) (D.tail f) (D.head f)) +
        ind (Below t (D.head e) (D.tail f) (D.head f))) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun f _ => D.sum_ends a fun p => ind (Below t p (D.tail f) (D.head f))
  have e2 : ∑ e with D.colour e = a, ∑ f with D.colour f = b,
      (ind (Above t (D.tail f) (D.tail e) (D.head e)) +
        ind (Above t (D.head f) (D.tail e) (D.head e))) = 0 :=
    sum_eq_zero fun e _ => D.sum_ends b fun p => ind (Above t p (D.tail e) (D.head e))
  rw [sum_congr rfl fun e he => sum_congr rfl (key e he)]
  simp only [sum_add_distrib (s := univ.filter (D.colour · = b))] at e1 e2 ⊢
  rw [sum_add_distrib, e1, e2, add_zero]

/-- **Components of two different colours cross an even number of times.** -/
theorem even_card_crossings {a b : ℕ} (h : a ≠ b) :
    Even (univ.filter fun c => (D.leftColour c = a ∧ D.rightColour c = b) ∨
      (D.leftColour c = b ∧ D.rightColour c = a)).card := by
  classical
  have hcard : (univ.filter fun c => (D.leftColour c = a ∧ D.rightColour c = b) ∨
      (D.leftColour c = b ∧ D.rightColour c = a)).card =
      ((univ.filter (D.colour · = a) ×ˢ univ.filter (D.colour · = b)).filter fun x =>
        D.Crosses x.1 x.2).card := by
    refine card_bij (fun c _ => if D.leftColour c = a then (D.leftStrand c, D.rightStrand c) else
      (D.rightStrand c, D.leftStrand c)) ?_ ?_ ?_
    · intro c hc
      rw [mem_filter] at hc
      rcases hc.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, mem_filter, mem_product, mem_filter, mem_filter]
        exact ⟨⟨⟨mem_univ _, h1⟩, mem_univ _, h2⟩, c, Or.inl ⟨rfl, rfl⟩⟩
      · rw [if_neg (by rw [h1]; exact h.symm), mem_filter, mem_product, mem_filter, mem_filter]
        exact ⟨⟨⟨mem_univ _, h2⟩, mem_univ _, h1⟩, c, Or.inr ⟨rfl, rfl⟩⟩
    · intro c _ c' _ he
      have k1 : ∀ c c', D.leftStrand c = D.leftStrand c' → c = c' := fun c c' h =>
        Sum.inl_injective (D.strands_injective (a₁ := .inl c) (a₂ := .inl c') h)
      have k2 : ∀ c c', D.leftStrand c ≠ D.rightStrand c' := fun c c' h =>
        Sum.inl_ne_inr (D.strands_injective (a₁ := .inl c) (a₂ := .inr c') h)
      split_ifs at he
      · exact k1 _ _ (congrArg Prod.fst he)
      · exact absurd (congrArg Prod.fst he) (k2 _ _)
      · exact absurd (congrArg Prod.snd he) (k2 _ _)
      · exact k1 _ _ (congrArg Prod.snd he)
    · rintro ⟨e, f⟩ hx
      rw [mem_filter, mem_product, mem_filter, mem_filter] at hx
      obtain ⟨⟨⟨-, rfl⟩, -, rfl⟩, c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hx
      · exact ⟨c, mem_filter.2 ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩, if_pos rfl⟩
      · exact ⟨c, mem_filter.2 ⟨mem_univ _, Or.inr ⟨rfl, rfl⟩⟩, if_neg h.symm⟩
  rw [hcard, ← ZMod.natCast_eq_zero_iff_even, card_filter, Nat.cast_sum, sum_product,
    ← D.sum_crosses h]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  unfold ind
  split_ifs <;> simp

/-- **Signs at the crossings of different colours cancel**, if they depend on the two colours
alone. -/
theorem prod_crossings_eq_one (F : ℕ → ℕ → ℤˣ) (hF : ∀ a b, F a b = F b a) :
    ∏ c, (if D.leftColour c = D.rightColour c then 1 else F (D.leftColour c) (D.rightColour c)) =
      1 := by
  let G : Sym2 ℕ → ℤˣ := Sym2.lift ⟨fun a b => if a = b then 1 else F a b, fun a b => by
    simp only [hF a b, eq_comm (a := a)]⟩
  change ∏ c, G s(D.leftColour c, D.rightColour c) = 1
  rw [prod_comp G fun c => s(D.leftColour c, D.rightColour c)]
  refine prod_eq_one fun x _ => ?_
  induction x with
  | h a b =>
    by_cases h : a = b
    · simp [G, h]
    · obtain ⟨k, hk⟩ := D.even_card_crossings h
      simp only [Sym2.eq_iff]
      rw [hk, pow_add, ← mul_pow, Int.units_mul_self, one_pow]

end DrawnDiagram

end GlFoam
