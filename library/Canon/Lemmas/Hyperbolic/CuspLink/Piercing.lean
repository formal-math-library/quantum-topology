/-
The parity of the piercings of two triangles at infinity and the crossing of their links.
-/
import Canon.Lemmas.Hyperbolic.CuspLink.Winding
import Canon.Lemmas.FareySet.ShearDevelopment
import Mathlib.Data.Fintype.BigOperators

/-!
# Piercings of ideal triangles, read from their vertices

Points of the projective line are given by homogeneous vectors.  A geodesic pierces an ideal
triangle when the three cross-ratios of its ends with the sides of the triangle have imaginary
parts of one strict sign.  If no side of one of two triangles meets a side of the other (no
cross-ratio is a negative real number), the number of piercings is even when the triangles have
no common vertex, and when they have one it has the parity of the crossing of the two opposite
sides in the link of that vertex.

## Main results

* `PlanarPolygon.sum_piercings_eq_zero`: two triangles without a common vertex.
* `PlanarPolygon.piercings_eq_linkCrosses`: two triangles with one common vertex.
-/

open Complex Finset
open FareySet.Developing (hdet hdet_swap hdet_self)
open scoped Real

namespace PlanarPolygon

/-- The cross-ratio of two pairs of points. -/
noncomputable def cr (p q a b : ℂ × ℂ) : ℂ := hdet p a * hdet q b / (hdet p b * hdet q a)

/-- The vector from `a` to `b` in the affine chart that has `v` at infinity. -/
noncomputable def chordAt (v a b : ℂ × ℂ) : ℂ := hdet a b / (hdet v a * hdet v b)

/-- The geodesic from `p` to `q` pierces the triangle `a b c`. -/
def Pierces (p q a b c : ℂ × ℂ) : Prop :=
  (0 < (cr p q a b).im ∧ 0 < (cr p q b c).im ∧ 0 < (cr p q c a).im) ∨
    ((cr p q a b).im < 0 ∧ (cr p q b c).im < 0 ∧ (cr p q c a).im < 0)

/-- In the link of `v`, the segment from `a` to `b` crosses the segment from `c` to `d`. -/
def LinkCrosses (v a b c d : ℂ × ℂ) : Prop :=
  CellCross (chordAt v a c) (chordAt v b c) (chordAt v b d) (chordAt v a d)

open Classical in
/-- The indicator of a proposition, modulo two. -/
noncomputable def ind (P : Prop) : ZMod 2 := if P then 1 else 0

/-- The indicator of a true proposition is `1`. -/
theorem ind_of {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]

/-- The indicator of a false proposition is `0`. -/
theorem ind_not {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

/-- An integer that is odd exactly when a proposition holds reduces to its indicator. -/
theorem ind_eq_intCast {P : Prop} {k : ℤ} (h : Odd k ↔ P) : ind P = (k : ZMod 2) := by
  by_cases hP : P
  · rw [ind_of hP, ZMod.intCast_eq_one_iff_odd.mpr (h.mpr hP)]
  · rw [ind_not hP, ZMod.intCast_eq_zero_iff_even.mpr
      (Int.not_odd_iff_even.mp fun hk => hP (h.mp hk))]

/-- The cross-ratio does not change when the two pairs are exchanged. -/
theorem cr_swap (p q a b : ℂ × ℂ) : cr a b p q = cr p q a b := by
  simp only [cr, hdet]
  ring

/-- Exchanging the points of the second pair inverts the cross-ratio. -/
theorem cr_inv (p q a b : ℂ × ℂ) : cr p q b a = (cr p q a b)⁻¹ := by
  simp only [cr, inv_div]

/-- Exchanging the points of the first pair inverts the cross-ratio. -/
theorem cr_inv' (p q a b : ℂ × ℂ) : cr q p a b = (cr p q a b)⁻¹ := by
  simp only [cr, inv_div]
  ring

/-- The cross-ratio of pairs without a common point is not zero. -/
theorem cr_ne_zero {p q a b : ℂ × ℂ} (h1 : hdet p a ≠ 0) (h2 : hdet q b ≠ 0)
    (h3 : hdet p b ≠ 0) (h4 : hdet q a ≠ 0) : cr p q a b ≠ 0 :=
  div_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)

/-- Off the negative reals inversion negates the argument. -/
theorem arg_inv_of_ne {w : ℂ} (h : arg w ≠ π) : arg w⁻¹ = -arg w := by
  rw [arg_inv, if_neg h]

/-- An argument strictly between `0` and `π` gives a positive imaginary part. -/
theorem im_pos_of_arg_pos {w : ℂ} (h1 : 0 < arg w) (h2 : arg w < π) : 0 < w.im := by
  rcases lt_trichotomy w.im 0 with h | h | h
  · linarith [arg_neg_iff.mpr h]
  · rcases le_or_gt 0 w.re with hr | hr
    · linarith [arg_eq_zero_iff.mpr ⟨hr, h⟩]
    · linarith [arg_eq_pi_iff.mpr ⟨hr, h⟩]
  · exact h

/-- A positive imaginary part gives a positive argument. -/
theorem arg_pos_of_im_pos {w : ℂ} (h : 0 < w.im) : 0 < arg w := by
  refine lt_of_le_of_ne (arg_nonneg_iff.mpr h.le) fun e => ?_
  linarith [(arg_eq_zero_iff.mp e.symm).2]

/-- The arguments of three numbers of product one make whole turns, an odd number exactly when
the imaginary parts have one strict sign. -/
theorem exists_turn_three {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : u * v * w = 1)
    (au : arg u ≠ π) (av : arg v ≠ π) (aw : arg w ≠ π) :
    ∃ k : ℤ, arg u + arg v + arg w = 2 * π * k ∧ (Odd k ↔
      (0 < u.im ∧ 0 < v.im ∧ 0 < w.im) ∨ (u.im < 0 ∧ v.im < 0 ∧ w.im < 0)) := by
  have hw : w ≠ 0 := fun e => by simp [e] at h
  have hπ := Real.pi_pos
  have hcoe : ((arg u + arg v + arg w : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add, ← arg_mul_coe_angle hu hv,
      ← arg_mul_coe_angle (mul_ne_zero hu hv) hw, h, arg_one]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
  rw [sub_zero] at hk
  refine ⟨k, hk, ?_⟩
  have bu : -π < arg u ∧ arg u < π := ⟨neg_pi_lt_arg u, (arg_le_pi u).lt_of_ne au⟩
  have bv : -π < arg v ∧ arg v < π := ⟨neg_pi_lt_arg v, (arg_le_pi v).lt_of_ne av⟩
  have bw : -π < arg w ∧ arg w < π := ⟨neg_pi_lt_arg w, (arg_le_pi w).lt_of_ne aw⟩
  have h1 : (-2 : ℝ) < k := by nlinarith
  have h2 : (k : ℝ) < 2 := by nlinarith
  have h1' : (-2 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < 2 := by exact_mod_cast h2
  constructor
  · intro ho
    obtain rfl | rfl : k = 1 ∨ k = -1 := by
      rcases ho with ⟨j, rfl⟩; omega
    · push_cast at hk
      exact Or.inl ⟨im_pos_of_arg_pos (by linarith) bu.2, im_pos_of_arg_pos (by linarith) bv.2,
        im_pos_of_arg_pos (by linarith) bw.2⟩
    · push_cast at hk
      exact Or.inr ⟨arg_neg_iff.mp (by linarith), arg_neg_iff.mp (by linarith),
        arg_neg_iff.mp (by linarith)⟩
  · rintro (⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩)
    · have := arg_pos_of_im_pos i1
      have := arg_pos_of_im_pos i2
      have := arg_pos_of_im_pos i3
      have h3 : (0 : ℝ) < k := by nlinarith
      have h3' : (0 : ℤ) < k := by exact_mod_cast h3
      exact ⟨0, by omega⟩
    · have := arg_neg_iff.mpr i1
      have := arg_neg_iff.mpr i2
      have := arg_neg_iff.mpr i3
      have h3 : (k : ℝ) < 0 := by nlinarith
      have h3' : k < 0 := by exact_mod_cast h3
      exact ⟨-1, by omega⟩

/-- The winding of the triangle `a b c` round the geodesic from `p` to `q`. -/
theorem exists_winding {p q a b c : ℂ × ℂ} (hpa : hdet p a ≠ 0) (hpb : hdet p b ≠ 0)
    (hpc : hdet p c ≠ 0) (hqa : hdet q a ≠ 0) (hqb : hdet q b ≠ 0) (hqc : hdet q c ≠ 0)
    (h1 : arg (cr p q a b) ≠ π) (h2 : arg (cr p q b c) ≠ π) (h3 : arg (cr p q c a) ≠ π) :
    ∃ k : ℤ, arg (cr p q a b) + arg (cr p q b c) + arg (cr p q c a) = 2 * π * k ∧
      ind (Pierces p q a b c) = (k : ZMod 2) := by
  obtain ⟨k, hk, ho⟩ := exists_turn_three (cr_ne_zero hpa hqb hpb hqa)
    (cr_ne_zero hpb hqc hpc hqb) (by simp only [cr]; field_simp) h1 h2 h3
  exact ⟨k, hk, ind_eq_intCast ho⟩

/-- A geodesic with an end at a vertex of a triangle does not pierce it. -/
theorem not_pierces_of_hdet_eq_zero {p q a b c : ℂ × ℂ}
    (h : hdet p a = 0 ∨ hdet p b = 0 ∨ hdet p c = 0 ∨ hdet q a = 0 ∨ hdet q b = 0 ∨
      hdet q c = 0) : ¬ Pierces p q a b c := by
  rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
  · simp only [cr] at h1 h2 h3
    rcases h with h | h | h | h | h | h <;> simp [h] at h1 h2 h3

/-- **Two triangles without a common vertex**: the number of piercings is even. -/
theorem sum_piercings_eq_zero (A B : Fin 3 → ℂ × ℂ) (hne : ∀ i j, hdet (A i) (B j) ≠ 0)
    (hcr : ∀ i j, arg (cr (A i) (A (i + 1)) (B j) (B (j + 1))) ≠ π) :
    ∑ i, ind (Pierces (A i) (A (i + 1)) (B 0) (B 1) (B 2)) +
      ∑ j, ind (Pierces (B j) (B (j + 1)) (A 0) (A 1) (A 2)) = 0 := by
  have hA : ∀ i, ∃ k : ℤ, ∑ j, arg (cr (A i) (A (i + 1)) (B j) (B (j + 1))) = 2 * π * k ∧
      ind (Pierces (A i) (A (i + 1)) (B 0) (B 1) (B 2)) = (k : ZMod 2) := fun i => by
    rw [Fin.sum_univ_three]
    exact exists_winding (hne _ _) (hne _ _) (hne _ _) (hne _ _) (hne _ _) (hne _ _)
      (hcr i 0) (hcr i 1) (hcr i 2)
  have hne' : ∀ i j, hdet (B j) (A i) ≠ 0 := fun i j => by
    rw [hdet_swap]; exact neg_ne_zero.mpr (hne i j)
  have hB : ∀ j, ∃ k : ℤ, ∑ i, arg (cr (A i) (A (i + 1)) (B j) (B (j + 1))) = 2 * π * k ∧
      ind (Pierces (B j) (B (j + 1)) (A 0) (A 1) (A 2)) = (k : ZMod 2) := fun j => by
    obtain ⟨k, hk, hp⟩ := exists_winding (hne' 0 _) (hne' 1 _) (hne' 2 _) (hne' 0 _) (hne' 1 _)
      (hne' 2 _) (p := B j) (q := B (j + 1)) (by rw [cr_swap]; exact hcr 0 j)
      (by rw [cr_swap]; exact hcr 1 j) (by rw [cr_swap]; exact hcr 2 j)
    refine ⟨k, ?_, hp⟩
    rw [Fin.sum_univ_three, ← hk]
    simp only [cr_swap (B j) (B (j + 1))]
    rfl
  choose k hk hk' using hA
  choose l hl hl' using hB
  have e : (2 * π) * ((∑ i, k i : ℤ) : ℝ) = (2 * π) * ((∑ j, l j : ℤ) : ℝ) := by
    push_cast
    rw [mul_sum, mul_sum]
    simp only [← hk, ← hl]
    exact Finset.sum_comm
  have e' : (∑ i, k i) = ∑ j, l j := by
    exact_mod_cast mul_left_cancel₀ (by positivity) e
  simp only [hk', hl', ← Int.cast_sum, e']
  exact CharTwo.add_self_eq_zero _

/-- The ratio of two chords is a cross-ratio. -/
theorem chordAt_div_chordAt {v a b c : ℂ × ℂ} (hvc : hdet v c ≠ 0) :
    chordAt v b c / chordAt v a c = cr v c a b := by
  simp only [chordAt, cr]
  rw [hdet_swap b c, hdet_swap a c]
  field_simp

/-- **Two triangles with one common vertex**: the piercings have the parity of the crossing in
the link of the vertex. -/
theorem piercings_eq_linkCrosses {v a a' b b' : ℂ × ℂ} (hva : hdet v a ≠ 0)
    (hva' : hdet v a' ≠ 0) (hvb : hdet v b ≠ 0) (hvb' : hdet v b' ≠ 0) (hab : hdet a b ≠ 0)
    (hab' : hdet a b' ≠ 0) (ha'b : hdet a' b ≠ 0) (ha'b' : hdet a' b' ≠ 0)
    (h0 : arg (cr a a' b b') ≠ π) (h1 : arg (cr a a' v b) ≠ π) (h2 : arg (cr a a' b' v) ≠ π)
    (h3 : arg (cr b b' v a) ≠ π) (h4 : arg (cr b b' a' v) ≠ π) :
    ind (Pierces a a' v b b') + ind (Pierces b b' v a a') = ind (LinkCrosses v a a' b b') := by
  have hs : ∀ {p q : ℂ × ℂ}, hdet p q ≠ 0 → hdet q p ≠ 0 := fun {p q} h => by
    rw [hdet_swap]; exact neg_ne_zero.mpr h
  obtain ⟨k, hk, hk'⟩ := exists_winding (hs hva) hab hab' (hs hva') ha'b ha'b' h1 h0 h2
  obtain ⟨l, hl, hl'⟩ := exists_winding (hs hvb) (hs hab) (hs ha'b) (hs hvb') (hs hab') (hs ha'b')
    h3 (by rw [cr_swap]; exact h0) h4
  have e12 : chordAt v a' b / chordAt v a b = cr a a' v b := by
    simp only [chordAt, cr]
    rw [hdet_swap a v, hdet_swap a' v]
    field_simp
  have e23 : chordAt v a' b' / chordAt v a' b = (cr b b' a' v)⁻¹ := by
    rw [← cr_inv]
    simp only [chordAt, cr]
    rw [hdet_swap b v, hdet_swap b' v, hdet_swap b a', hdet_swap b' a']
    field_simp
  have e34 : chordAt v a b' / chordAt v a' b' = cr a a' b' v := by
    simp only [chordAt, cr]
    rw [hdet_swap a v, hdet_swap a' v]
    field_simp
  have e41 : chordAt v a b / chordAt v a b' = (cr b b' v a)⁻¹ := by
    rw [← cr_inv]
    simp only [chordAt, cr]
    rw [hdet_swap b v, hdet_swap b' v, hdet_swap b a, hdet_swap b' a]
    field_simp
  have hc : ∀ {x y : ℂ × ℂ}, hdet x y ≠ 0 → hdet v x ≠ 0 → hdet v y ≠ 0 → chordAt v x y ≠ 0 :=
    fun h h' h'' => div_ne_zero h (mul_ne_zero h' h'')
  have opp : ∀ {w : ℂ}, arg w ≠ π → arg w⁻¹ ≠ π := fun {w} h e => by
    rw [arg_inv_of_ne h] at e
    linarith [neg_pi_lt_arg w]
  obtain ⟨j, hj, hj'⟩ := cell (a := chordAt v a b) (b := chordAt v a' b) (c := chordAt v a' b')
    (d := chordAt v a b')
    (by simp only [chordAt]; field_simp; simp only [hdet]; ring)
    ⟨hc hab hva hvb, hc ha'b hva' hvb, by rwa [angle, e12]⟩
    ⟨hc ha'b hva' hvb, hc ha'b' hva' hvb', by rw [angle, e23]; exact opp h4⟩
    ⟨hc ha'b' hva' hvb', hc hab' hva hvb', by rwa [angle, e34]⟩
    ⟨hc hab' hva hvb', hc hab hva hvb, by rw [angle, e41]; exact opp h3⟩
  rw [angle, angle, angle, angle, e12, e23, e34, e41, arg_inv_of_ne h4, arg_inv_of_ne h3] at hj
  rw [cr_swap a a' b b'] at hl
  have e : (2 * π) * ((k - l : ℤ) : ℝ) = (2 * π) * (j : ℝ) := by
    push_cast
    linarith
  have e' : k - l = j := by exact_mod_cast mul_left_cancel₀ (by positivity) e
  rw [hk', hl', LinkCrosses, ind_eq_intCast hj', ← e', Int.cast_sub, CharTwo.sub_eq_add]

end PlanarPolygon
