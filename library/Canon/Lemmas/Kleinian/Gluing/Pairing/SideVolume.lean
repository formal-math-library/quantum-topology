/-
The orientations of the sides of a face at one corner.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.FaceSides
import Mathlib.LinearAlgebra.Determinant

/-!
# The volumes on the sides of a face

The vectors of the two ends of a side and the normals of its two planes span a volume, whose sign
says which end comes first.  For two sides of one face at a common end the two volumes have
opposite signs, with a ratio read off from the products; for three orthogonal planes it is opposite
to the sign of the planes themselves.

## Main definitions and results

* `Kleinian.Gluing.Pairing.vol4`: the volume of four vectors.
* `Kleinian.Gluing.Pairing.IsSidePair`: the vectors of the ends of a side.
* `Kleinian.Gluing.Pairing.IsSidePair.lorentz_pos`: the far end of a side is off the next side.
* `Kleinian.Gluing.Pairing.IsSidePair.vol4_next`: the sides at one end.
* `Kleinian.Gluing.Pairing.IsSidePair.vol4_triangle`: three orthogonal planes.
* `Kleinian.Gluing.Pairing.IsSidePair.vol4_centre`: with a centre.
-/

open Set
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- The volume of four vectors. -/
def vol4 (a b c d : Fin 4 → ℝ) : ℝ := (Pi.basisFun ℝ (Fin 4)).det ![a, b, c, d]

/-- Exchanging the first two vectors negates the volume. -/
theorem vol4_swap₀₁ (a b c d : Fin 4 → ℝ) : vol4 b a c d = -vol4 a b c d := by
  simp only [vol4, Pi.basisFun_det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Exchanging the last two vectors negates the volume. -/
theorem vol4_swap₂₃ (a b c d : Fin 4 → ℝ) : vol4 a b d c = -vol4 a b c d := by
  simp only [vol4, Pi.basisFun_det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Volumes of combinations of four vectors. -/
theorem vol4_combination (u v n x : Fin 4 → ℝ) (p q g r a b c e : ℝ) :
    vol4 u (p • u + q • v + g • n + r • x) n (a • u + b • v + c • n + e • x) =
        (q * e - r * b) * vol4 u v n x ∧
      vol4 n x (a • u + b • v + c • n + e • x) (p • u + q • v + g • n + r • x) =
        (a * q - b * p) * vol4 u v n x ∧
      vol4 (a • u + b • v + c • n + e • x) u v n = -e * vol4 u v n x := by
  simp only [vol4, Pi.basisFun_det_apply]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring

variable {ι : Type*} (P : RightAngledWalls ι)

/-- The future causal vectors of the two ends of the side of `n` on `x`. -/
structure IsSidePair (n x : ι) (u v : Fin 4 → ℝ) : Prop where
  /-- The planes are orthogonal. -/
  orth : IsOrth P n x
  /-- The first end. -/
  left : 0 < u 0 ∧ lorentz u u ≤ 0 ∧ lorentz (P.wall n).normalVector u = 0 ∧
    lorentz (P.wall x).normalVector u = 0
  /-- The second end. -/
  right : 0 < v 0 ∧ lorentz v v ≤ 0 ∧ lorentz (P.wall n).normalVector v = 0 ∧
    lorentz (P.wall x).normalVector v = 0
  /-- The ends differ. -/
  ne : ∀ c : ℝ, v ≠ c • u

variable {P}

namespace IsSidePair

variable {n x y : ι} {u v v' : Fin 4 → ℝ}

/-- The ends have negative product. -/
theorem lorentz_neg (h : IsSidePair P n x u v) : lorentz u v < 0 :=
  (lorentz_nonpos_of_future h.left.2.1 h.left.1.le h.right.2.1 h.right.1.le).lt_of_ne fun e =>
    h.ne _ (eq_smul_of_lorentz_eq_zero h.left.2.1 h.left.1 h.right.2.1 e)

/-- No null vector but zero is orthogonal to both ends. -/
theorem eq_zero_of_null (h : IsSidePair P n x u v) {d : Fin 4 → ℝ} (hd : lorentz d d = 0)
    (hdu : lorentz d u = 0) (hdv : lorentz d v = 0) : d = 0 := by
  rcases eq_or_ne (d 0) 0 with h0 | h0
  · rw [lorentz_apply, h0] at hd
    funext i
    fin_cases i
    · exact h0
    all_goals simp; nlinarith [sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
  · exfalso
    set w := (d 0)⁻¹ • d with hw
    have hw0 : w 0 = 1 := by simp [hw, h0]
    have hww : lorentz w w ≤ 0 := by simp [hw, hd]
    have hu' := eq_smul_of_lorentz_eq_zero hww (by simp [hw0]) h.left.2.1
      (show lorentz w u = 0 by simp [hw, hdu])
    have hv' := eq_smul_of_lorentz_eq_zero hww (by simp [hw0]) h.right.2.1
      (show lorentz w v = 0 by simp [hw, hdv])
    rw [hw0, div_one] at hu' hv'
    refine h.ne (v 0 / u 0) ?_
    calc v = v 0 • w := hv'
      _ = (v 0 / u 0) • (u 0 • w) := by
        rw [smul_smul (v 0 / u 0) (u 0) w, div_mul_cancel₀ _ h.left.1.ne']
      _ = (v 0 / u 0) • u := by rw [← hu']

/-- The ends and the normals are independent. -/
theorem linearIndependent (h : IsSidePair P n x u v) :
    LinearIndependent ℝ ![u, v, (P.wall n).normalVector, (P.wall x).normalVector] := by
  set νn := (P.wall n).normalVector
  set νx := (P.wall x).normalVector
  have hnx : lorentz νn νx = 0 := (Wall.inner_eq_lorentz _ _).symm.trans h.orth
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have hu : lorentz νn u = 0 ∧ lorentz νx u = 0 := h.left.2.2
  have hv : lorentz νn v = 0 ∧ lorentz νx v = 0 := h.right.2.2
  have e₂ : g 2 = 0 := by
    have := congrArg (lorentz νn) hg
    simpa [hu.1, hv.1, hnx, νn, Wall.lorentz_normalVector_self] using this
  have e₃ : g 3 = 0 := by
    have := congrArg (lorentz νx) hg
    simpa [hu.2, hv.2, lorentz_comm νx νn, hnx, νx, Wall.lorentz_normalVector_self] using this
  rw [e₂, e₃, zero_smul, zero_smul, add_zero, add_zero] at hg
  have e₁ : g 1 = 0 := by
    by_contra h1
    refine h.ne (-(g 0 / g 1)) ?_
    have : v = -((g 1)⁻¹ • (g 0 • u)) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← smul_right_inj h1, smul_add, smul_inv_smul₀ h1,
        smul_zero, hg]
    rw [this, smul_smul, neg_smul, div_eq_inv_mul]
  have e₀ : g 0 = 0 := by
    rw [e₁, zero_smul, add_zero, smul_eq_zero] at hg
    exact hg.resolve_right fun e => h.left.1.ne' (by simp [e])
  intro i
  fin_cases i <;> assumption

/-- Every vector is a combination of them. -/
theorem exists_combination (h : IsSidePair P n x u v) (w : Fin 4 → ℝ) : ∃ a b c e : ℝ,
    w = a • u + b • v + c • (P.wall n).normalVector + e • (P.wall x).normalVector := by
  let B := basisOfLinearIndependentOfCardEqFinrank h.linearIndependent (by simp)
  refine ⟨B.repr w 0, B.repr w 1, B.repr w 2, B.repr w 3, ?_⟩
  conv_lhs => rw [← B.sum_repr w]
  simp [Fin.sum_univ_four, B]

/-- The coordinates of the normal of another neighbour through the first end. -/
theorem exists_coords_neighbour (h : IsSidePair P n x u v) (hny : IsOrth P n y)
    (hyu : lorentz (P.wall y).normalVector u = 0) : ∃ a b : ℝ,
    (P.wall y).normalVector = a • u + b • v + (0 : ℝ) • (P.wall n).normalVector +
        ((P.wall x).inner (P.wall y)) • (P.wall x).normalVector ∧
      a * lorentz u u + b * lorentz u v = 0 ∧
      a * lorentz u v + b * lorentz v v = lorentz (P.wall y).normalVector v ∧
      (P.wall x).inner (P.wall y) ^ 2 + b * lorentz (P.wall y).normalVector v = 1 := by
  obtain ⟨a, b, c, e, hw⟩ := h.exists_combination (P.wall y).normalVector
  obtain ⟨-, -, hnu, hxu⟩ := h.left
  obtain ⟨-, -, hnv, hxv⟩ := h.right
  set νn := (P.wall n).normalVector with hνn
  set νx := (P.wall x).normalVector with hνx
  set νy := (P.wall y).normalVector with hνy
  have hnx : lorentz νn νx = 0 := (Wall.inner_eq_lorentz _ _).symm.trans h.orth
  have hny' : lorentz νn νy = 0 := (Wall.inner_eq_lorentz _ _).symm.trans hny
  have h1 := congrArg (lorentz νn) hw
  have h2 := congrArg (lorentz νx) hw
  have h3 := congrArg (lorentz u) hw
  have h4 := congrArg (lorentz v) hw
  have h5 := congrArg (lorentz νy) hw
  simp only [map_add, map_smul, smul_eq_mul, hνn, hνx, hνy, Wall.lorentz_normalVector_self]
    at h1 h2 h3 h4 h5
  simp only [← hνn, ← hνx, ← hνy, hnu, hnv, hxu, hxv, hnx, hny', lorentz_comm νx νn,
    lorentz_comm u νn, lorentz_comm u νx, lorentz_comm v νn, lorentz_comm v νx,
    lorentz_comm u νy, lorentz_comm v νy, lorentz_comm νy νn, hyu, lorentz_comm v u]
    at h1 h2 h3 h4 h5
  have hc : c = 0 := by linarith
  have he : e = (P.wall x).inner (P.wall y) := by
    rw [Wall.inner_eq_lorentz, ← hνx, ← hνy]
    linarith
  refine ⟨a, b, by rw [hw, hc, he], by linarith, by linarith, ?_⟩
  rw [lorentz_comm νy νx, show lorentz νx νy = e by linarith] at h5
  rw [← he]
  linarith

/-- **The far end of a side is off the next side.** -/
theorem lorentz_pos (h : IsSidePair P n x u v) (hxy : x ≠ y) (hny : IsOrth P n y)
    (hyu : lorentz (P.wall y).normalVector u = 0)
    (hyv : 0 ≤ lorentz (P.wall y).normalVector v) :
    0 < lorentz (P.wall y).normalVector v := by
  refine hyv.lt_of_ne' fun h0 => ?_
  obtain ⟨a, b, hw, -, -, h1⟩ := h.exists_coords_neighbour hny hyu
  rw [h0, mul_zero, add_zero, sq_eq_one_iff] at h1
  set νx := (P.wall x).normalVector with hνx
  set νy := (P.wall y).normalVector with hνy
  have he : (P.wall x).inner (P.wall y) = -1 :=
    h1.resolve_left fun e => by
      rcases P.inner_eq_zero_or_le x y hxy with h' | h' <;> rw [e] at h' <;> norm_num at h'
  set d := νx + νy with hd_def
  have hd0 : d = 0 := h.eq_zero_of_null (by
      simp only [hd_def, map_add, LinearMap.add_apply, hνx, hνy, ← Wall.inner_eq_lorentz,
        Wall.inner_self, Wall.inner_comm (P.wall y) (P.wall x), he]
      norm_num)
    (by simp [hd_def, hyu, show lorentz νx u = 0 from h.left.2.2.2])
    (by simp [hd_def, h0, show lorentz νx v = 0 from h.right.2.2.2])
  have hq := add_pos (P.value_base_pos x) (P.value_base_pos y)
  rw [Wall.value_eq_lorentz, Wall.value_eq_lorentz, ← mul_add, ← LinearMap.add_apply, ← map_add,
    ← hνx, ← hνy, ← hd_def, hd0, map_zero, LinearMap.zero_apply, mul_zero] at hq
  exact lt_irrefl _ hq

/-- **The sides at one end** have opposite orientations, with a ratio given by the products. -/
theorem vol4_next (h : IsSidePair P n x u v) (h' : IsSidePair P n y u v')
    (hyv : lorentz (P.wall y).normalVector v ≠ 0) :
    vol4 u v' (P.wall n).normalVector (P.wall y).normalVector =
      -(lorentz (P.wall x).normalVector v' / lorentz (P.wall y).normalVector v) *
        vol4 u v (P.wall n).normalVector (P.wall x).normalVector := by
  obtain ⟨a, b, hw, -, -, h1⟩ := h.exists_coords_neighbour h'.orth h'.left.2.2.2
  obtain ⟨p, q, g, r, hv'⟩ := h.exists_combination v'
  set νn := (P.wall n).normalVector with hνn
  set νx := (P.wall x).normalVector with hνx
  set νy := (P.wall y).normalVector with hνy
  have hnx : lorentz νn νx = 0 := (Wall.inner_eq_lorentz _ _).symm.trans h.orth
  have hr : lorentz νx v' = r := by
    have := congrArg (lorentz νx) hv'
    simp only [map_add, map_smul, smul_eq_mul, show lorentz νx u = 0 from h.left.2.2.2,
      show lorentz νx v = 0 from h.right.2.2.2, lorentz_comm νx νn, hnx,
      show lorentz νx νx = 1 from Wall.lorentz_normalVector_self _] at this
    linarith
  have hq : q * lorentz νy v + r * (P.wall x).inner (P.wall y) = 0 := by
    have := congrArg (lorentz νy) hv'
    simp only [map_add, map_smul, smul_eq_mul, show lorentz νy v' = 0 from h'.right.2.2.2,
      show lorentz νy u = 0 from h'.left.2.2.2, lorentz_comm νy νn,
      show lorentz νn νy = 0 from (Wall.inner_eq_lorentz _ _).symm.trans h'.orth] at this
    rw [Wall.inner_eq_lorentz, ← hνx, ← hνy, lorentz_comm νx νy]
    linarith
  conv_lhs => rw [hv', hw]
  rw [(vol4_combination u v νn νx p q g r a b 0 _).1, hr]
  congr 1
  field_simp
  linear_combination ((P.wall x).inner (P.wall y)) * hq - r * h1

/-- **Three orthogonal planes** show the opposite sign to the volume of a side at their point. -/
theorem vol4_triangle (h : IsSidePair P n x u v) (hny : IsOrth P n y) (hxy : IsOrth P x y)
    (hyu : lorentz (P.wall y).normalVector u = 0) (hyv : 0 < lorentz (P.wall y).normalVector v)
    (o : UpperHalfSpace) :
    ∃ k < (0 : ℝ), vol4 (P.wall n).normalVector (P.wall x).normalVector (P.wall y).normalVector
      (toHyperboloid o) = k * vol4 u v (P.wall n).normalVector (P.wall x).normalVector := by
  obtain ⟨a, b, hw, ha, -, h1⟩ := h.exists_coords_neighbour hny hyu
  obtain ⟨p, q, g, r, ho⟩ := h.exists_combination (toHyperboloid o)
  rw [show (P.wall x).inner (P.wall y) = 0 from hxy, zero_pow two_ne_zero, zero_add] at h1
  have hb : 0 < b := (pos_and_pos_or_neg_and_neg_of_mul_pos (by linarith : 0 < b *
    lorentz (P.wall y).normalVector v)).elim (·.1) fun hh => absurd hh.2 hyv.not_gt
  have hneg := h.lorentz_neg
  have huu : lorentz u u < 0 := h.left.2.1.lt_of_ne fun e => by
    rw [e, mul_zero, zero_add, mul_eq_zero] at ha
    exact ha.elim hb.ne' hneg.ne
  have hou : p * lorentz u u + q * lorentz u v < 0 := by
    have := congrArg (lorentz u) ho
    simp only [map_add, map_smul, smul_eq_mul, lorentz_comm u (P.wall n).normalVector,
      h.left.2.2.1, lorentz_comm u (P.wall x).normalVector, h.left.2.2.2, mul_zero,
      add_zero] at this
    rw [← this]
    rw [lorentz_comm]
    exact lorentz_neg_of_future (by simp [lorentz_toHyperboloid_self]) (toHyperboloid_zero_pos o)
      h.left.2.1 h.left.1
  refine ⟨a * q - b * p, ?_, ?_⟩
  · have e : (a * q - b * p) * lorentz u u = -b * (p * lorentz u u + q * lorentz u v) := by
      linear_combination q * ha
    nlinarith [mul_neg_of_pos_of_neg hb hou]
  · conv_lhs => rw [hw, ho]
    exact (vol4_combination u v _ _ p q g r a b 0 _).2.1

/-- **With a centre**: a vector forms with the ends and the normal of `n` their volume times
minus its product with the normal of `x`. -/
theorem vol4_centre (h : IsSidePair P n x u v) (c : Fin 4 → ℝ) :
    vol4 c u v (P.wall n).normalVector =
      -lorentz (P.wall x).normalVector c *
        vol4 u v (P.wall n).normalVector (P.wall x).normalVector := by
  obtain ⟨a, b, g, e, he⟩ := h.exists_combination c
  have hxe : lorentz (P.wall x).normalVector c = e := by
    have := congrArg (lorentz (P.wall x).normalVector) he
    simp only [map_add, map_smul, smul_eq_mul, h.left.2.2.2, h.right.2.2.2, mul_zero, zero_add,
      Wall.lorentz_normalVector_self, mul_one, lorentz_comm _ (P.wall n).normalVector,
      show lorentz (P.wall n).normalVector (P.wall x).normalVector = 0 from
        (Wall.inner_eq_lorentz _ _).symm.trans h.orth] at this
    exact this
  conv_lhs => rw [he]
  rw [(vol4_combination u v _ _ 0 0 0 0 a b g e).2.2, hxe]

end IsSidePair

end Kleinian.Gluing.Pairing
