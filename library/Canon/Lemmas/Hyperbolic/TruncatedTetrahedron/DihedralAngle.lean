/-
The dihedral angles of a truncated tetrahedron as angles between tangent vectors of its faces.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Edges
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Dihedral angles and tangent vectors

The metric of the upper half-space is a multiple of the Euclidean one, so its angles are those of
`ℝ³`.  At a point of an edge, a vector tangent to one face and a vector tangent to the other, both
orthogonal to the edge, make the dihedral angle of the edge; an edge has the angle `0` exactly when
its faces do not meet in the half-space.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.HasDihedralAngles.angle_eq`: the angle at an edge.
* `UpperHalfSpace.TruncatedTetrahedron.HasDihedralAngles.eq_zero_iff`: the angle `0`.
-/

noncomputable section

open Real

namespace UpperHalfSpace

/-- The gradient at `p` of the product of the height with the Minkowski pairing with `n`. -/
def gradientVector (n : Fin 4 → ℝ) (p : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 0 * (n 0 - n 3) - n 1, p.1 1 * (n 0 - n 3) - n 2, p.1 2 * (n 0 - n 3)]

/-- The gradients of two planes through `p` have the inner product of their normals. -/
theorem inner_gradientVector {n m : Fin 4 → ℝ} {p : UpperHalfSpace}
    (hn : minkowskiPairing (toMinkowski p) n = 0) (hm : minkowskiPairing (toMinkowski p) m = 0) :
    inner ℝ (gradientVector n p) (gradientVector m p) = -minkowskiPairing n m := by
  have hp := p.height_pos
  simp only [minkowskiPairing, toMinkowski, Matrix.cons_val] at hn hm
  field_simp at hn hm
  simp only [gradientVector, minkowskiPairing, PiLp.inner_apply, Fin.sum_univ_three,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  linear_combination (m 0 - m 3) / 2 * hn + (n 0 - n 3) / 2 * hm

/-- If a set of the half-space lies on the side of a plane where the normal is positive, so do its
tangent vectors at a point of the plane. -/
theorem inner_gradientVector_nonneg {s : Set UpperHalfSpace} {n : Fin 4 → ℝ} {p : UpperHalfSpace}
    (hs : ∀ q ∈ s, 0 ≤ minkowskiPairing (toMinkowski q) n)
    (hn : minkowskiPairing (toMinkowski p) n = 0) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ posTangentConeAt (UpperHalfSpace.coe '' s) p) :
    0 ≤ inner ℝ (gradientVector n p) u := by
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) *
    ((n 0 - n 3) / 2) - x 0 * n 1 - x 1 * n 2 + (n 0 + n 3) / 2 with hgdef
  have hg : ∀ q : UpperHalfSpace, g q = q.1 2 * minkowskiPairing (toMinkowski q) n := fun q => by
    have := q.height_pos
    simp only [hgdef, minkowskiPairing, toMinkowski, Matrix.cons_val]
    field_simp
    ring
  have hd : HasFDerivAt g (innerSL ℝ (gradientVector n p)) p := by
    have hc : ∀ i, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p.1 := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    refine ((((((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).mul_const
      ((n 0 - n 3) / 2)).sub ((hc 0).mul_const (n 1))).sub
      ((hc 1).mul_const (n 2))).add_const ((n 0 + n 3) / 2)).congr_fderiv ?_
    ext v
    simp [gradientVector, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hmin : IsLocalMinOn g (UpperHalfSpace.coe '' s) p := by
    refine Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall ?_)
    rintro _ ⟨q, hq, rfl⟩
    rw [hg, hg, hn, mul_zero]
    exact mul_nonneg q.height_pos.le (hs q hq)
  exact hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hu

/-- The tangent vectors at a point of a set in a plane are orthogonal to the gradient. -/
theorem inner_gradientVector_eq_zero {s : Set UpperHalfSpace} {n : Fin 4 → ℝ} {p : UpperHalfSpace}
    (hs : ∀ q ∈ s, minkowskiPairing (toMinkowski q) n = 0)
    (hn : minkowskiPairing (toMinkowski p) n = 0) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ posTangentConeAt (UpperHalfSpace.coe '' s) p) :
    inner ℝ (gradientVector n p) u = 0 := by
  have hneg : ∀ x, minkowskiPairing x (-n) = -minkowskiPairing x n := fun x => by
    simp only [minkowskiPairing, Pi.neg_apply]
    ring
  have h1 := inner_gradientVector_nonneg (fun q hq => (hs q hq).ge) hn hu
  have h2 := inner_gradientVector_nonneg (n := -n) (fun q hq => by rw [hneg, hs q hq, neg_zero])
    (by rw [hneg, hn, neg_zero]) hu
  have h3 : gradientVector (-n) p = -gradientVector n p := by
    ext i
    fin_cases i <;> simp [gradientVector] <;> ring
  rw [h3, inner_neg_left] at h2
  linarith

/-- The inner product of two vectors of `ℝ³`, one of them in the plane of two unit vectors. -/
theorem inner_mul_of_plane {a b w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0)
    (haw : inner ℝ a w = 0) (hbw : inner ℝ b w = 0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : inner ℝ x w = 0) (y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y * (1 - inner ℝ a b ^ 2) = inner ℝ a x * inner ℝ a y + inner ℝ b x * inner ℝ b y -
      inner ℝ a b * (inner ℝ a x * inner ℝ b y + inner ℝ b x * inner ℝ a y) := by
  have hA := real_inner_self_eq_norm_sq a
  have hB := real_inner_self_eq_norm_sq b
  rw [ha, one_pow] at hA
  rw [hb, one_pow] at hB
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    at haw hbw hx hA hB ⊢
  have hdet : x 0 * (a 1 * b 2 - a 2 * b 1) + x 1 * (a 2 * b 0 - a 0 * b 2) +
      x 2 * (a 0 * b 1 - a 1 * b 0) = 0 := by
    by_contra hne
    refine hw (PiLp.ext fun i => (mul_eq_zero_iff_left hne).1 ?_)
    fin_cases i
    · simp only [Fin.zero_eta]
      linear_combination (a 1 * b 2 - a 2 * b 1) * hx + (b 1 * x 2 - b 2 * x 1) * haw +
        (x 1 * a 2 - x 2 * a 1) * hbw
    · simp only [Fin.mk_one]
      linear_combination (a 2 * b 0 - a 0 * b 2) * hx + (b 2 * x 0 - b 0 * x 2) * haw +
        (x 2 * a 0 - x 0 * a 2) * hbw
    · simp only [Fin.reduceFinMk]
      linear_combination (a 0 * b 1 - a 1 * b 0) * hx + (b 0 * x 1 - b 1 * x 0) * haw +
        (x 0 * a 1 - x 1 * a 0) * hbw
  linear_combination (y 0 * (a 1 * b 2 - a 2 * b 1) + y 1 * (a 2 * b 0 - a 0 * b 2) +
      y 2 * (a 0 * b 1 - a 1 * b 0)) * hdet -
    (y 0 * x 0 + y 1 * x 1 + y 2 * x 2) *
      ((b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * hA + hB) +
    (x 0 * a 0 + x 1 * a 1 + x 2 * a 2) * (y 0 * a 0 + y 1 * a 1 + y 2 * a 2) * hB +
    (x 0 * b 0 + x 1 * b 1 + x 2 * b 2) * (y 0 * b 0 + y 1 * b 1 + y 2 * b 2) * hA

/-- Two vectors of a plane of `ℝ³`, orthogonal to two unit vectors of the plane and each on the
positive side of the other one, make the angle supplementary to that of the unit vectors. -/
theorem angle_eq_of_plane {a b u v w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0)
    (haw : inner ℝ a w = 0) (hbw : inner ℝ b w = 0) (huw : inner ℝ u w = 0)
    (hvw : inner ℝ v w = 0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b ^ 2 < 1)
    (hua : inner ℝ a u = 0) (hvb : inner ℝ b v = 0) (hub : 0 ≤ inner ℝ b u)
    (hva : 0 ≤ inner ℝ a v) (hu : u ≠ 0) (hv : v ≠ 0) :
    InnerProductGeometry.angle u v = arccos (-inner ℝ a b) := by
  have h1 := inner_mul_of_plane hw haw hbw ha hb huw u
  have h2 := inner_mul_of_plane hw haw hbw ha hb hvw v
  have h3 := inner_mul_of_plane hw haw hbw ha hb huw v
  simp only [real_inner_self_eq_norm_sq, hua, hvb, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero] at h1 h2 h3
  have hD : 0 < 1 - inner ℝ a b ^ 2 := sub_pos.2 hab
  have hP : ‖u‖ * √(1 - inner ℝ a b ^ 2) = inner ℝ b u := by
    rw [← sqrt_sq (norm_nonneg u), ← sqrt_mul (sq_nonneg _), h1, sqrt_mul_self hub]
  have hQ : ‖v‖ * √(1 - inner ℝ a b ^ 2) = inner ℝ a v := by
    rw [← sqrt_sq (norm_nonneg v), ← sqrt_mul (sq_nonneg _), h2, sqrt_mul_self hva]
  rw [InnerProductGeometry.angle]
  congr 1
  rw [div_eq_iff (mul_ne_zero (norm_ne_zero_iff.2 hu) (norm_ne_zero_iff.2 hv))]
  refine mul_right_cancel₀ hD.ne' ?_
  rw [h3, ← hP, ← hQ]
  linear_combination (-(‖u‖ * ‖v‖ * inner ℝ a b)) * mul_self_sqrt hD.le

namespace TruncatedTetrahedron

variable {T : TruncatedTetrahedron} {α : Fin 6 → ℝ}

/-- **The dihedral angle at an edge.**  At a point of the edge of the faces `i` and `j`, a vector
tangent to the face `i` and one tangent to the face `j`, both orthogonal to the edge, make the
angle of the edge. -/
theorem HasDihedralAngles.angle_eq (h : T.HasDihedralAngles α) {i j : Fin 4} (hij : i ≠ j)
    {p : UpperHalfSpace} (hp : p ∈ T.edge i j) {u v w : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ posTangentConeAt (UpperHalfSpace.coe '' T.face i) p) (hu0 : u ≠ 0)
    (hv : v ∈ posTangentConeAt (UpperHalfSpace.coe '' T.face j) p) (hv0 : v ≠ 0)
    (hw : w ∈ posTangentConeAt (UpperHalfSpace.coe '' T.edge i j) p) (hw0 : w ≠ 0)
    (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) :
    InnerProductGeometry.angle u v = α (edgeIndex i j) := by
  have hz : ∀ {k : Fin 4} {q : UpperHalfSpace}, minkowskiPairing (toMinkowski q) (T.normal k) = 0 →
      minkowskiPairing (toMinkowski q) (T.unitNormal k) = 0 := fun {k q} hq => by
    rw [unitNormal, minkowskiPairing_smul_right, hq, mul_zero]
  have hnn : ∀ {k : Fin 4} {q : UpperHalfSpace}, q ∈ T.toSet →
      0 ≤ minkowskiPairing (toMinkowski q) (T.unitNormal k) := fun {k q} hq => by
    rw [unitNormal, minkowskiPairing_smul_right]
    exact mul_nonneg (inv_nonneg.2 (T.sqrt_neg_normal_pos k).le) (hq k).1
  have hi := hz hp.1.2
  have hj := hz hp.2.2
  have hone : ∀ {k : Fin 4}, minkowskiPairing (toMinkowski p) (T.unitNormal k) = 0 →
      ‖gradientVector (T.unitNormal k) p‖ = 1 := fun {k} hk => by
    have h1 := inner_gradientVector hk hk
    rw [real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h1.trans (T.normalGram_self k))
  have hab : inner ℝ (gradientVector (T.unitNormal i) p) (gradientVector (T.unitNormal j) p) =
      T.normalGram i j := inner_gradientVector hi hj
  have hrange : 0 ≤ T.angles (edgeIndex i j) ∧ T.angles (edgeIndex i j) ≤ π := by
    generalize edgeIndex i j = k
    fin_cases k <;> exact ⟨arccos_nonneg _, arccos_le_pi _⟩
  rw [angle_eq_of_plane hw0 (inner_gradientVector_eq_zero (fun q hq => hz hq.1.2) hi hw)
    (inner_gradientVector_eq_zero (fun q hq => hz hq.2.2) hj hw) huw hvw (hone hi) (hone hj)
    (hab ▸ (T.edge_nonempty_iff_normalGram hij).1 ⟨p, hp⟩)
    (inner_gradientVector_eq_zero (fun q hq => hz hq.2) hi hu)
    (inner_gradientVector_eq_zero (fun q hq => hz hq.2) hj hv)
    (inner_gradientVector_nonneg (fun q hq => hnn hq.1) hj hu)
    (inner_gradientVector_nonneg (fun q hq => hnn hq.1) hi hv) hu0 hv0, hab,
    ← T.gramMatrix_angles, gramMatrix, Matrix.of_apply, if_neg hij, neg_neg,
    arccos_cos hrange.1 hrange.2, ← h]

/-- The angle is `0` exactly where two faces do not meet in hyperbolic space: they are tangent at
infinity. -/
theorem HasDihedralAngles.eq_zero_iff (h : T.HasDihedralAngles α) {i j : Fin 4} (hij : i ≠ j) :
    α (edgeIndex i j) = 0 ↔ T.edge i j = ∅ := by
  rw [← not_iff_not, ← ne_eq, ← h, ← T.edge_nonempty_iff hij, Set.nonempty_iff_ne_empty]

end TruncatedTetrahedron

end UpperHalfSpace
