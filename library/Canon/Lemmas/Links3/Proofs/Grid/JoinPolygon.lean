/-
The join polygons of grid diagrams.
-/
import Canon.Lemmas.Grid.CubicalKnot.JoinPolygon
import Canon.Published3.Grid.ArcPolygon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Join polygons of grid diagrams

The join polygon of a component of a grid diagram visits in turn the points of columns and of rows
on two skew lines. In an affine hyperplane of `ℂ²` these lines lie in the planes of the two circles
whose join is the 3-sphere. So the central projection takes the join polygons to the arcs of an arc
presentation.

## Main results

* `Published3.Links.JoinPolygon.arcPresentation_angle`: the rays through the join polygons meet the
  3-sphere in an arc presentation of the link of the grid diagram.
-/

namespace Published3.Links.JoinPolygon

open Set Published3.Grid

open scoped Real

variable {n : ℕ} (G : Grid.Diagram n)

/-- The angles with the tangents `2 a`, between `π / 2` and `3 π / 2`. -/
noncomputable def angle {a : Fin n → ℝ} (ha : StrictMono a) : Fin n ↪o Ico (0 : ℝ) (2 * π) :=
  OrderEmbedding.ofStrictMono (fun c => ⟨π + Real.arctan (2 * a c), by
    linarith [Real.neg_pi_div_two_lt_arctan (2 * a c), Real.pi_pos], by
    linarith [Real.arctan_lt_pi_div_two (2 * a c), Real.pi_pos]⟩) fun _ _ h => Subtype.mk_lt_mk.2
      (add_lt_add_right (Real.arctan_strictMono (mul_lt_mul_of_pos_left (ha h) two_pos)) π)

theorem exp_angle {a : Fin n → ℝ} (ha : StrictMono a) (c : Fin n) :
    √(1 + (2 * a c) ^ 2) * (Circle.exp (angle ha c) : ℂ) = -⟨1, 2 * a c⟩ := by
  have h : √(1 + (2 * a c) ^ 2) ≠ 0 := by positivity
  have h' : (angle ha c : ℝ) = Real.arctan (2 * a c) + π := add_comm ..
  rw [h', Circle.coe_exp]
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi, Real.cos_arctan,
      mul_neg, mul_one_div_cancel h, Complex.neg_re]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi, Real.sin_arctan,
      mul_neg, mul_div_cancel₀ _ h, Complex.neg_im]

/-- The point `(z, w)` of the affine hyperplane `re z + re w = -1` of `ℂ²` with `im z = -x 0`,
`im w = -x 1` and `re z - re w = -x 2`. -/
noncomputable def toPlane (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 2) :=
  -!₂[⟨(1 + x 2) / 2, x 0⟩, ⟨(1 - x 2) / 2, x 1⟩]

theorem toPlane_ne_zero (x : EuclideanSpace ℝ (Fin 3)) : toPlane x ≠ 0 := fun h => by
  have h0 := congrArg (fun p => (p 0).re) h
  have h1 := congrArg (fun p => (p 1).re) h
  simp [toPlane] at h0 h1
  linarith

theorem toPlane_combination {a b : Fin n → ℝ} (ha : StrictMono a) (hb : StrictMono b) (c r : Fin n)
    {s t : ℝ} (h : s + t = 1) : toPlane (s • !₂[2 * a c, 0, 1] + t • !₂[0, 2 * b r, -1]) =
      !₂[(s * √(1 + (2 * a c) ^ 2) : ℝ) * (Circle.exp (angle ha c) : ℂ),
        (t * √(1 + (2 * b r) ^ 2) : ℝ) * (Circle.exp (angle hb r) : ℂ)] := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc, exp_angle, exp_angle]
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩) <;>
    simp [toPlane] <;> linarith

theorem joinSeq_two_mul (i : Fin n) (a b : Fin n → ℝ) (k : ℤ) :
    G.joinSeq i a b (2 * k) = !₂[2 * a ((G.next ^ k) i), 0, 1] ∧
      G.joinSeq i a b (2 * k + 1) = !₂[0, 2 * b (G.O ((G.next ^ k) i)), -1] := by
  constructor
  · rw [Grid.Diagram.joinSeq, if_pos (by omega), Int.mul_ediv_cancel_left k two_ne_zero]
  · rw [Grid.Diagram.joinSeq, if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

/-- The edges of the join polygons join the places of the columns and of the rows of the marked
squares. -/
theorem exists_mem_segment_joinSeq {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    (∃ i k, x ∈ segment ℝ (G.joinSeq i a b k) (G.joinSeq i a b (k + 1))) ↔
      ∃ c r, (r = G.O c ∨ r = G.X c) ∧ x ∈ segment ℝ !₂[2 * a c, 0, 1] !₂[0, 2 * b r, -1] := by
  have hX (i : Fin n) (k : ℤ) : x ∈ segment ℝ (G.joinSeq i a b (2 * k + 1))
      (G.joinSeq i a b (2 * k + 1 + 1)) ↔ x ∈ segment ℝ !₂[2 * a ((G.next ^ (k + 1)) i), 0, 1]
        !₂[0, 2 * b (G.X ((G.next ^ (k + 1)) i)), -1] := by
    rw [segment_symm, (joinSeq_two_mul G i a b k).2, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      (joinSeq_two_mul G i a b (k + 1)).1, G.X_zpow, add_sub_cancel_right]
  constructor
  · rintro ⟨i, k, h⟩
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [(joinSeq_two_mul G i a b m).1, (joinSeq_two_mul G i a b m).2] at h
      exact ⟨_, _, .inl rfl, h⟩
    · exact ⟨_, _, .inr rfl, (hX i m).1 h⟩
  · rintro ⟨c, r, rfl | rfl, h⟩
    · refine ⟨c, 2 * 0, ?_⟩
      rwa [(joinSeq_two_mul G c a b 0).1, (joinSeq_two_mul G c a b 0).2]
    · exact ⟨c, 2 * (-1) + 1, (hX c (-1)).2 h⟩

/-- **The join polygons are the central projection of an arc presentation**: the rays through their
points meet the 3-sphere in the points of the arcs. -/
theorem arcPresentation_angle {a b : Fin n → ℝ} (ha : StrictMono a) (hb : StrictMono b) :
    arcPresentation G (angle ha) (angle hb) = {p | ∃ x,
      (∃ i k, x ∈ segment ℝ (G.joinSeq i a b k) (G.joinSeq i a b (k + 1))) ∧
        SameRay ℝ p.1 (toPlane x)} := by
  ext p
  have hA (c : Fin n) : 0 < √(1 + (2 * a c) ^ 2) := by positivity
  have hB (r : Fin n) : 0 < √(1 + (2 * b r) ^ 2) := by positivity
  simp only [exists_mem_segment_joinSeq, mem_ofPred_eq]
  constructor
  · rintro ⟨c, r, h, ⟨s, hs, h0⟩, t, ht, h1⟩
    set u := s / √(1 + (2 * a c) ^ 2) + t / √(1 + (2 * b r) ^ 2) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≠ 0 := fun h => by
      have h3 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 (hu.symm.trans h)
      rw [div_eq_zero_iff, or_iff_left (hA c).ne', div_eq_zero_iff, or_iff_left (hB r).ne'] at h3
      have h4 : p.1 = 0 := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp [h0, h3], by simp [h1, h3]⟩)
      simpa [h4] using p.2
    refine ⟨_, ⟨c, r, h, s / √(1 + (2 * a c) ^ 2) / u, t / √(1 + (2 * b r) ^ 2) / u, by positivity,
      by positivity, by rw [← add_div, ← hu, div_self hu1], rfl⟩, ?_⟩
    have h2 {A s : ℝ} (hA : 0 < A) : s / A / u * A = u⁻¹ * s := by field_simp
    rw [toPlane_combination ha hb c r (by rw [← add_div, ← hu, div_self hu1]), h2 (hA c), h2 (hB r)]
    refine (congrArg (SameRay ℝ p.1) (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))).mpr
      (SameRay.sameRay_nonneg_smul_right p.1 (inv_nonneg.2 hu0))
    · simp [h0, mul_assoc]
    · simp [h1, mul_assoc]
  · rintro ⟨_, ⟨c, r, h, s, t, hs, ht, hst, rfl⟩, hp⟩
    obtain ⟨m, hm, hp⟩ := hp.exists_nonneg_right (toPlane_ne_zero _)
    rw [toPlane_combination ha hb c r hst] at hp
    refine ⟨c, r, h, ⟨m * (s * √(1 + (2 * a c) ^ 2)), by positivity, ?_⟩,
      m * (t * √(1 + (2 * b r) ^ 2)), by positivity, ?_⟩
    · simp [hp, mul_assoc]
    · simp [hp, mul_assoc]

end Published3.Links.JoinPolygon
