/-
The sides and radical lines in the plane picture of a tetrahedron with one ideal vertex.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.PlaneTriangle
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.CornerAngles

/-!
# The lines under a tetrahedron with one ideal vertex

In the plane picture `Hyperbolic.OneIdealVertexPicture` the function `z ↦ ⟨z, Aᵢ⟩ - 1` is half the
difference of the powers of `z` with respect to the `i`-th truncation circle and the unit circle.
The three corners of the triangle where one of these functions is nonnegative do not overlap, the
rest of the triangle lies in the unit disc and each corner in its truncation disc.  The pieces of
the sides and radical lines bounding them are given in coordinates along unit vectors.

* `Hyperbolic.OneIdealVertexPicture.dot_le_one`: the corners do not overlap.
* `Hyperbolic.OneIdealVertexPicture.exists_side_direction`: coordinates along a side.
* `Hyperbolic.OneIdealVertexPicture.exists_radical_direction`: coordinates along a radical line.
-/

noncomputable section

open Real ComplexConjugate

namespace Hyperbolic

/-- A sum over `Fin 3` started anywhere. -/
theorem sum_fin_three_cyclic {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (i : Fin 3) :
    ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp <;> abel

/-- A statement about all indices, started anywhere. -/
theorem forall_fin_three_cyclic {P : Fin 3 → Prop} (i : Fin 3) :
    (∀ k, P k) ↔ P i ∧ P (i + 1) ∧ P (i + 2) := by
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h0, h1, h2⟩ k => ?_⟩
  rcases (by decide : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2) i k with
    rfl | rfl | rfl <;> assumption

/-- A vector in an orthonormal frame of the plane. -/
theorem eq_dot_smul_add {u m : ℂ} (hu : Complex.normSq u = 1) (hm : Complex.normSq m = 1)
    (h : (m * conj u).re = 0) (z : ℂ) : z = (z * conj u).re * u + (z * conj m).re * m := by
  have key : ∀ w : ℂ, w * conj u * u = w := fun w => by
    rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, hu, Complex.ofReal_one, mul_one]
  have hs : ((m * conj u).im) ^ 2 = 1 := by
    have h' : Complex.normSq (m * conj u) = 1 := by
      rw [map_mul, Complex.normSq_conj, hm, hu, one_mul]
    rw [Complex.normSq_apply, h] at h'
    linarith
  have hzm : (z * conj m).re = (z * conj u).im * (m * conj u).im := by
    have e : z * conj m = (z * conj u) * conj (m * conj u) := by
      rw [map_mul, Complex.conj_conj]
      calc z * conj m = z * conj m * (conj u * u) := by
            rw [← Complex.normSq_eq_conj_mul_self, hu, Complex.ofReal_one, mul_one]
        _ = _ := by ring
    rw [e, Complex.mul_re, Complex.conj_re, Complex.conj_im, h]
    ring
  conv_lhs => rw [← key z]
  conv_rhs => arg 2; arg 2; rw [← key m]
  rw [hzm, ← mul_assoc, ← add_mul]
  congr 1
  generalize z * conj u = X, m * conj u = Y at h hs ⊢
  apply Complex.ext
  · simp [h]
  · simp [h]
    linear_combination (-X.im) * hs

namespace OneIdealVertexPicture

variable {u A : Fin 3 → ℂ} {r a b : Fin 3 → ℝ} (h : OneIdealVertexPicture u A r a b)
include h

/-- The polar point lies outside the unit circle. -/
theorem one_lt_sqrt_normSq (i : Fin 3) : 1 < √(Complex.normSq (A i)) := by
  rw [h.orthogonal, lt_sqrt zero_le_one]
  nlinarith [h.radius_pos i]

/-- The square of the distance from the centre to a polar point. -/
theorem sqrt_normSq_sq (i : Fin 3) : √(Complex.normSq (A i)) ^ 2 = 1 + r i ^ 2 := by
  rw [Real.sq_sqrt (Complex.normSq_nonneg _), h.orthogonal]

/-- The inner product of the polar point with itself. -/
theorem dot_self (i : Fin 3) : (A i * conj (A i)).re = 1 + r i ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, h.orthogonal]

/-- Each bottom angle is below `π`, and so is the sum of the two at a corner. -/
theorem bottom_lt_pi (i : Fin 3) : 0 ≤ b i ∧ b i < π ∧ b (i + 1) + b (i + 2) < π := by
  have h1 := h.triad_lt_pi (i + 1)
  have h2 := h.triad_lt_pi i
  have := (h.angle i).1.1
  have := (h.angle (i + 1)).1.1
  obtain ⟨e1, e2, -, -⟩ := fin_three_succ i
  rw [e1, e2] at h1
  exact ⟨(h.bottom i).1, by linarith [(h.bottom (i + 2)).1], by linarith⟩

/-- The distance from a corner to the foot on one of its sides. -/
theorem sqrt_sub_eq (i : Fin 3) :
    √(√(Complex.normSq (A i)) ^ 2 - cos (b (i + 1)) ^ 2) =
        footDistance (a i) (b (i + 1)) (b (i + 2)) ∧
      √(√(Complex.normSq (A i)) ^ 2 - cos (b (i + 2)) ^ 2) =
        footDistance (a i) (b (i + 2)) (b (i + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.corner i
  rw [h.sqrt_normSq_sq]
  constructor
  · rw [show 1 + r i ^ 2 - cos (b (i + 1)) ^ 2 = r i ^ 2 + sin (b (i + 1)) ^ 2 by
      rw [sin_sq]; ring, ← h1, sqrt_sq h3.le]
  · rw [show 1 + r i ^ 2 - cos (b (i + 2)) ^ 2 = r i ^ 2 + sin (b (i + 2)) ^ 2 by
      rw [sin_sq]; ring, ← h2, sqrt_sq h4.le]

/-- The inner product of two polar points. -/
theorem dot_succ (i : Fin 3) :
    (A (i + 1) * conj (A (i + 2))).re = 1 - (footDistance (a (i + 1)) (b i) (b (i + 2)) *
      footDistance (a (i + 2)) (b i) (b (i + 1)) + sin (b i) ^ 2) := by
  obtain ⟨-, -, -, -, hX⟩ := h.side i
  rw [Complex.normSq_sub, h.orthogonal, h.orthogonal] at hX
  linarith

/-- Two polar points have inner product below `1`, and their circles are disjoint or tangent. -/
theorem dot_lt_one {i j : Fin 3} (hij : i ≠ j) :
    (A i * conj (A j)).re < 1 ∧ r i ^ 2 * r j ^ 2 ≤ ((A i * conj (A j)).re - 1) ^ 2 := by
  have key : ∀ k, (A (k + 1) * conj (A (k + 2))).re < 1 ∧
      r (k + 1) ^ 2 * r (k + 2) ^ 2 ≤ ((A (k + 1) * conj (A (k + 2))).re - 1) ^ 2 := by
    intro k
    obtain ⟨h1, h2, h3, h4, -⟩ := h.side k
    rw [h.dot_succ]
    refine ⟨by nlinarith [mul_pos h3 h4], ?_⟩
    set p := footDistance (a (k + 1)) (b k) (b (k + 2))
    set q := footDistance (a (k + 2)) (b k) (b (k + 1))
    rw [show r (k + 1) ^ 2 = p ^ 2 - sin (b k) ^ 2 by linarith,
      show r (k + 2) ^ 2 = q ^ 2 - sin (b k) ^ 2 by linarith]
    nlinarith [mul_nonneg (sq_nonneg (sin (b k))) (sq_nonneg (p + q))]
  have symm : ∀ z w : ℂ, (z * conj w).re = (w * conj z).re := fun z w => by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ : ∃ k, (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by
    clear key symm h
    revert i j
    decide
  · exact key k
  · rw [symm (A (k + 2)), mul_comm (r (k + 2) ^ 2)]
    exact key k

/-- A point of the plane in barycentric coordinates of the three corners. -/
theorem exists_weights (z : ℂ) : ∃ l : Fin 3 → ℝ, ∑ i, l i = 1 ∧
    (∀ i, 0 ≤ l i ↔ (z * conj (u i)).re ≤ cos (b i)) ∧
      ∀ w, (z * conj w).re = ∑ i, l i * (A i * conj w).re := by
  obtain ⟨ν, hν, hsum⟩ := h.balanced
  have hbal : ∀ w : ℂ, ∑ i, ν i * (w * conj (u i)).re = 0 := fun w => by
    have h1 := congrArg (fun v : ℂ => (w * conj v).re) hsum
    simp only [map_zero, mul_zero, Complex.zero_re, map_sum, Finset.mul_sum, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  set d := fun i => cos (b i) - (A i * conj (u i)).re with hd
  set N := ∑ i, ν i * cos (b i)
  have hN : ∀ i, ν i * d i = N := fun i => by
    have h1 := hbal (A i)
    rw [sum_fin_three_cyclic _ i, h.corner_left, h.corner_right] at h1
    simp only [N, sum_fin_three_cyclic _ i, hd]
    linarith
  have hd0 : ∀ i, 0 < d i := fun i => sub_pos.2 (h.corner_inner i)
  set l := fun i => (cos (b i) - (z * conj (u i)).re) / d i with hl
  have hN0 : N ≠ 0 := by
    rw [← hN 0]
    exact (mul_pos (hν 0) (hd0 0)).ne'
  have hsum1 : ∑ i, l i = 1 := by
    have e : ∀ i, l i = (ν i * cos (b i) - ν i * (z * conj (u i)).re) / N := fun i => by
      rw [← hN i, ← mul_sub, mul_div_mul_left _ _ (hν i).ne']
    simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, hbal z, sub_zero]
    exact div_self hN0
  refine ⟨l, hsum1, fun i => ?_, ?_⟩
  · rw [hl]
    simp only [div_nonneg_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩) <;> linarith [hd0 i]
    · exact fun h1 => Or.inl ⟨by linarith, (hd0 i).le⟩
  have hdot : ∀ i, ∑ j, l j * (A j * conj (u i)).re = (z * conj (u i)).re := fun i => by
    obtain ⟨-, e2, e3, -⟩ := fin_three_succ i
    have c1 : (A (i + 1) * conj (u i)).re = cos (b i) := by
      have := h.corner_right (i + 1); rwa [e2] at this
    have c2 : (A (i + 2) * conj (u i)).re = cos (b i) := by
      have := h.corner_left (i + 2); rwa [e3] at this
    have e : l i * d i = cos (b i) - (z * conj (u i)).re := div_mul_cancel₀ _ (hd0 i).ne'
    rw [sum_fin_three_cyclic _ i] at hsum1 ⊢
    rw [c1, c2]
    simp only [hd] at e
    linear_combination cos (b i) * hsum1 - e
  intro w
  -- the difference is orthogonal to two independent normals
  set v := z - ∑ j, (l j : ℂ) * A j
  have hv : ∀ i, (v * conj (u i)).re = 0 := fun i => by
    simp only [v, sub_mul, Complex.sub_re, Finset.sum_mul, Complex.re_sum, mul_assoc,
      Complex.re_ofReal_mul, hdot i, sub_self]
  have hv0 : v = 0 := by
    have hc := h.cross_ne_zero 0
    have h1 := hv 1
    have h2 := hv 2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, planeCross, zero_add] at h1 h2 hc
    apply Complex.ext
    · refine (mul_eq_zero.1 (?_ : v.re * _ = 0)).resolve_right hc
      linear_combination (u 2).im * h1 - (u 1).im * h2
    · refine (mul_eq_zero.1 (?_ : v.im * _ = 0)).resolve_right hc
      linear_combination (u 1).re * h2 - (u 2).re * h1
  rw [sub_eq_zero.1 hv0]
  simp only [Finset.sum_mul, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul]

/-- The power function of a corner in barycentric coordinates. -/
theorem dot_sub_one {z : ℂ} {l : Fin 3 → ℝ} (h1 : ∑ i, l i = 1)
    (hl : ∀ w, (z * conj w).re = ∑ i, l i * (A i * conj w).re) (i : Fin 3) :
    (z * conj (A i)).re - 1 = l i * r i ^ 2 + l (i + 1) * ((A (i + 1) * conj (A i)).re - 1) +
      l (i + 2) * ((A (i + 2) * conj (A i)).re - 1) := by
  rw [hl, sum_fin_three_cyclic _ i, h.dot_self]
  rw [sum_fin_three_cyclic _ i] at h1
  linear_combination h1

/-- A point on the corner side of a radical line, inside the two adjacent sides, is inside the
third one. -/
theorem dot_normal_le {z : ℂ} {i : Fin 3} (h1 : (z * conj (u (i + 1))).re ≤ cos (b (i + 1)))
    (h2 : (z * conj (u (i + 2))).re ≤ cos (b (i + 2))) (hg : 1 ≤ (z * conj (A i)).re) (j : Fin 3) :
    (z * conj (u j)).re ≤ cos (b j) := by
  obtain ⟨l, hl1, hl2, hl3⟩ := h.exists_weights z
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by abel⟩
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_succ i
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, add_zero]
    rw [← hl2]
    have hg' := h.dot_sub_one hl1 hl3 i
    have n1 := mul_nonpos_of_nonneg_of_nonpos ((hl2 _).2 h1)
      (sub_nonpos.2 (h.dot_lt_one (i := i + 1) (j := i) (by simp)).1.le)
    have n2 := mul_nonpos_of_nonneg_of_nonpos ((hl2 _).2 h2)
      (sub_nonpos.2 (h.dot_lt_one (i := i + 2) (j := i) (by simp)).1.le)
    exact (mul_nonneg_iff_of_pos_right (pow_pos (h.radius_pos i) 2)).1 (by linarith)
  · exact h1
  · exact h2

/-- In the triangle the corners cut off by the radical lines do not overlap. -/
theorem dot_le_one {z : ℂ} (hz : ∀ k, (z * conj (u k)).re ≤ cos (b k)) {i j : Fin 3} (hij : i ≠ j)
    (hi : 1 ≤ (z * conj (A i)).re) : (z * conj (A j)).re ≤ 1 := by
  obtain ⟨l, hl1, hl2, hl3⟩ := h.exists_weights z
  by_contra hlt
  push Not at hlt
  have hl0 : ∀ k, 0 ≤ l k := fun k => (hl2 k).2 (hz k)
  have bound : ∀ p q, p ≠ q → (z * conj (A p)).re - 1 ≤ l p * r p ^ 2 +
      l q * ((A q * conj (A p)).re - 1) := by
    intro p q hpq
    rw [h.dot_sub_one hl1 hl3 p]
    have n : ∀ k, k ≠ p → l k * ((A k * conj (A p)).re - 1) ≤ 0 := fun k hk =>
      mul_nonpos_of_nonneg_of_nonpos (hl0 k) (sub_nonpos.2 (h.dot_lt_one hk).1.le)
    rcases (show q = p + 1 ∨ q = p + 2 by clear n h hl2 hl3; revert p q; decide) with rfl | rfl
    · linarith [n (p + 2) (by simp)]
    · linarith [n (p + 1) (by simp)]
  obtain ⟨hneg, hle⟩ := h.dot_lt_one hij.symm
  have b1 := bound i j hij
  have b2 := bound j i hij.symm
  have esymm : (A i * conj (A j)).re = (A j * conj (A i)).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [esymm] at b2
  set G := (A j * conj (A i)).re - 1
  have hG : G < 0 := sub_neg.2 hneg
  have hlj : 0 < l j := by
    rcases (hl0 j).eq_or_lt with e | e
    · rw [← e, zero_mul, zero_add] at b2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hl0 i) hG.le]
    · exact e
  have hli : 0 < l i := by
    rcases (hl0 i).eq_or_lt with e | e
    · rw [← e, zero_mul, zero_add] at b1
      nlinarith [mul_neg_of_pos_of_neg hlj hG]
    · exact e
  have h3 : l j * -G * (l i * -G) < l i * r i ^ 2 * (l j * r j ^ 2) :=
    mul_lt_mul' (by linarith) (by linarith) (by nlinarith)
      (mul_pos hli (pow_pos (h.radius_pos i) 2))
  nlinarith [mul_le_mul_of_nonneg_left hle (mul_pos hli hlj).le]

/-- The part of the triangle outside the corners lies in the unit disc. -/
theorem normSq_le_one {z : ℂ} (hz : ∀ k, (z * conj (u k)).re ≤ cos (b k))
    (hg : ∀ k, (z * conj (A k)).re ≤ 1) :
    Complex.normSq z ≤ 1 := by
  obtain ⟨l, hl1, hl2, hl3⟩ := h.exists_weights z
  calc Complex.normSq z = (z * conj z).re := by rw [Complex.mul_conj, Complex.ofReal_re]
    _ = ∑ k, l k * (A k * conj z).re := hl3 z
    _ ≤ ∑ k, l k * 1 := Finset.sum_le_sum fun k _ => by
        refine mul_le_mul_of_nonneg_left ?_ ((hl2 k).2 (hz k))
        refine le_of_eq_of_le ?_ (hg k)
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
    _ = 1 := by simp only [mul_one, hl1]

/-- Each corner lies in its truncation disc, off the circle away from the radical line. -/
theorem normSq_sub_le {z : ℂ} (hz : ∀ k, (z * conj (u k)).re ≤ cos (b k)) {i : Fin 3}
    (hi : 1 ≤ (z * conj (A i)).re) : Complex.normSq (z - A i) ≤ r i ^ 2 - ((z * conj (A i)).re -
        1) := by
  obtain ⟨l, hl1, hl2, hl3⟩ := h.exists_weights z
  have hl0 : ∀ k, 0 ≤ l k := fun k => (hl2 k).2 (hz k)
  have hnorm : Complex.normSq z = ∑ k, l k * (z * conj (A k)).re := by
    calc Complex.normSq z = (z * conj z).re := by rw [Complex.mul_conj, Complex.ofReal_re]
      _ = _ := by
        rw [hl3 z]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
  have e1 := hl1
  rw [sum_fin_three_cyclic _ i] at e1 hnorm
  rw [Complex.normSq_sub, h.orthogonal, hnorm]
  nlinarith [mul_le_mul_of_nonneg_left (h.dot_le_one hz (j := i + 1) (by simp) hi) (hl0 (i + 1)),
    mul_le_mul_of_nonneg_left (h.dot_le_one hz (j := i + 2) (by simp) hi) (hl0 (i + 2)),
    mul_nonneg (show 0 ≤ 1 - l i by linarith [hl0 (i + 1), hl0 (i + 2)]) (sub_nonneg.2 hi)]

/-- Coordinates along a side, and the piece of it outside the two corners at its ends. -/
theorem exists_side_direction (i : Fin 3) : ∃ m : ℂ, Complex.normSq m = 1 ∧ (m * conj (u i)).re =
    0 ∧
    -(sin (b i) ^ 2 / footDistance (a (i + 1)) (b i) (b (i + 2))) ≤
      sin (b i) ^ 2 / footDistance (a (i + 2)) (b i) (b (i + 1)) ∧
    ∀ t : ℝ, ((∀ k, ((cos (b i) * u i + t * m) * conj (u k)).re ≤ cos (b k)) ∧
        ∀ k, ((cos (b i) * u i + t * m) * conj (A k)).re ≤ 1) ↔
      t ∈ Set.Icc (-(sin (b i) ^ 2 / footDistance (a (i + 1)) (b i) (b (i + 2))))
        (sin (b i) ^ 2 / footDistance (a (i + 2)) (b i) (b (i + 1))) := by
  obtain ⟨hp2, hq2, hp, hq, hX⟩ := h.side i
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_succ i
  have hdot := h.dot_succ i
  set p := footDistance (a (i + 1)) (b i) (b (i + 2))
  set q := footDistance (a (i + 2)) (b i) (b (i + 1))
  set P := A (i + 1)
  set Q := A (i + 2)
  have hpq : 0 < p + q := add_pos hp hq
  have cP : (P * conj (u i)).re = cos (b i) := by have := h.corner_right (i + 1); rwa [e2] at this
  have cQ : (Q * conj (u i)).re = cos (b i) := by have := h.corner_left (i + 2); rwa [e3] at this
  have cP' : (P * conj (u (i + 1))).re < cos (b (i + 1)) := h.corner_inner _
  have cQ' : (Q * conj (u (i + 2))).re < cos (b (i + 2)) := h.corner_inner _
  have cP'' : (P * conj (u (i + 2))).re = cos (b (i + 2)) := by
    have := h.corner_left (i + 1); rwa [e1] at this
  have cQ'' : (Q * conj (u (i + 1))).re = cos (b (i + 1)) := by
    have := h.corner_right (i + 2); rwa [e4] at this
  set m : ℂ := ((p + q)⁻¹ : ℝ) * (Q - P)
  have hmdot : ∀ w, (m * conj w).re = ((Q * conj w).re - (P * conj w).re) / (p + q) := fun w => by
    rw [show m * conj w = ((p + q)⁻¹ : ℝ) * (Q * conj w - P * conj w) by simp only [m]; ring,
      Complex.re_ofReal_mul, Complex.sub_re, inv_mul_eq_div]
  have hPP : (P * conj P).re = 1 + r (i + 1) ^ 2 := h.dot_self _
  have hQQ : (Q * conj Q).re = 1 + r (i + 2) ^ 2 := h.dot_self _
  have hQP : (Q * conj P).re = (P * conj Q).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hmu : (m * conj (u i)).re = 0 := by rw [hmdot, cP, cQ, sub_self, zero_div]
  have hmP : (m * conj P).re = -p := by
    rw [hmdot, hPP, hQP, hdot, div_eq_iff hpq.ne']
    linear_combination hp2
  have hmQ : (m * conj Q).re = q := by
    rw [hmdot, hQQ, hdot, div_eq_iff hpq.ne']
    linear_combination -hq2
  have hm : Complex.normSq m = 1 := by
    have e : Complex.normSq m = (m * conj m).re := by rw [Complex.mul_conj, Complex.ofReal_re]
    rw [e, hmdot, div_eq_iff hpq.ne']
    have s1 : (Q * conj m).re = (m * conj Q).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have s2 : (P * conj m).re = (m * conj P).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [s1, s2, hmP, hmQ]
    ring
  have hQ : Q = cos (b i) * u i + (q : ℝ) * m := by
    have := eq_dot_smul_add (h.norm_u i) hm hmu Q
    rw [cQ, show (Q * conj m).re = q by
      rw [← hmQ]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring] at this
    exact this
  have hlin : ∀ (t : ℝ) (w : ℂ),
      ((cos (b i) * u i + t * m) * conj w).re = (Q * conj w).re + (t - q) * (m * conj w).re :=
          fun t w => by
    rw [hQ]
    simp only [add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
    ring
  have hS : 0 ≤ sin (b i) ^ 2 := sq_nonneg _
  refine ⟨m, hm, hmu, (neg_nonpos.2 (div_nonneg hS hp.le)).trans (div_nonneg hS hq.le), fun t => ?_⟩
  have gP : ((cos (b i) * u i + t * m) * conj P).re - 1 = -(sin (b i) ^ 2 + p * t) := by
    rw [hlin, hQP, hdot, hmP]
    ring
  have gQ : ((cos (b i) * u i + t * m) * conj Q).re - 1 = q * t - sin (b i) ^ 2 := by
    rw [hlin, hQQ, hmQ]
    linear_combination -hq2
  constructor
  · rintro ⟨-, hg⟩
    have hP := hg (i + 1)
    have hQ := hg (i + 2)
    constructor
    · rw [← neg_div, div_le_iff₀ hp]
      linarith
    · rw [le_div_iff₀ hq]
      linarith
  · rintro ⟨ht1, ht2⟩
    rw [← neg_div, div_le_iff₀ hp] at ht1
    rw [le_div_iff₀ hq] at ht2
    have htq : t ≤ q := by
      refine le_of_mul_le_mul_right (a := q) ?_ hq
      linarith [pow_pos (h.radius_pos (i + 2)) 2, sq q]
    have htp : -p ≤ t := by
      refine le_of_mul_le_mul_right (a := p) ?_ hp
      linarith [pow_pos (h.radius_pos (i + 1)) 2, sq p]
    rw [forall_fin_three_cyclic i, forall_fin_three_cyclic i]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hlin, cQ, hmu, mul_zero, add_zero]
    · rw [hlin, cQ'', hmdot, cQ'']
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 htq)
        (div_nonneg (sub_nonneg.2 cP'.le) hpq.le)]
    · rw [hlin, hmdot, cP'']
      have e : (Q * conj (u (i + 2))).re + (t - q) * (((Q * conj (u (i + 2))).re - cos (b (i +
          2))) / (p + q)) =
          cos (b (i + 2)) + (t + p) * (((Q * conj (u (i + 2))).re - cos (b (i + 2))) / (p + q)) :=
              by
        field_simp
        ring
      rw [e]
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t + p by linarith)
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 cQ'.le) hpq.le)]
    · rw [hlin, hmdot]
      have g1 : (P * conj (A i)).re < 1 := (h.dot_lt_one (by simp)).1
      have g2 : (Q * conj (A i)).re < 1 := (h.dot_lt_one (by simp)).1
      have e : (Q * conj (A i)).re + (t - q) * (((Q * conj (A i)).re - (P * conj (A i)).re) / (p +
          q)) - 1 =
          ((q - t) * ((P * conj (A i)).re - 1) + (t + p) * ((Q * conj (A i)).re - 1)) / (p + q) :=
              by
        field_simp
        ring
      have : ((q - t) * ((P * conj (A i)).re - 1) + (t + p) * ((Q * conj (A i)).re - 1)) / (p + q) ≤
          0 :=
        div_nonpos_of_nonpos_of_nonneg (by
          linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 htq) (sub_nonpos.2 g1.le),
            mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t + p by linarith) (sub_nonpos.2 g2.le)])
          hpq.le
      linarith
    · linarith
    · linarith

/-- The sine and cosine of the angle at a corner in terms of the distances to the feet. -/
theorem sin_cos_angle (i : Fin 3) :
    cos (a i) * (1 + r i ^ 2) + cos (b (i + 1)) * cos (b (i + 2)) =
        footDistance (a i) (b (i + 1)) (b (i + 2)) * footDistance (a i) (b (i + 2)) (b (i + 1)) ∧
      sin (a i) * (1 + r i ^ 2) = cos (b (i + 1)) * footDistance (a i) (b (i + 2)) (b (i + 1)) +
        cos (b (i + 2)) * footDistance (a i) (b (i + 1)) (b (i + 2)) := by
  obtain ⟨σ, -, hc⟩ := h.exists_orientation
  have hs := (hc i).2
  obtain ⟨h1, -, -, -⟩ := h.corner i
  set p := footDistance (a i) (b (i + 1)) (b (i + 2)) with hp_def
  set q := footDistance (a i) (b (i + 2)) (b (i + 1)) with hq_def
  have ep : p * sin (a i) = cos (a i) * cos (b (i + 1)) + cos (b (i + 2)) := by
    rw [hp_def, footDistance, div_mul_cancel₀ _ hs.ne']
  have eq : q * sin (a i) = cos (a i) * cos (b (i + 2)) + cos (b (i + 1)) := by
    rw [hq_def, footDistance, div_mul_cancel₀ _ hs.ne']
  have hR : (1 + r i ^ 2) * sin (a i) ^ 2 = cos (b (i + 1)) ^ 2 +
      2 * cos (a i) * cos (b (i + 1)) * cos (b (i + 2)) + cos (b (i + 2)) ^ 2 := by
    have : (1 + r i ^ 2) = p ^ 2 + cos (b (i + 1)) ^ 2 := by
      linear_combination -h1 - sin_sq_add_cos_sq (b (i + 1))
    rw [this, add_mul, ← mul_pow, ep]
    linear_combination (cos (b (i + 1)) ^ 2) * sin_sq_add_cos_sq (a i)
  constructor
  · refine mul_right_cancel₀ (pow_ne_zero 2 hs.ne') ?_
    linear_combination cos (a i) * hR - q * sin (a i) * ep -
      (cos (a i) * cos (b (i + 1)) + cos (b (i + 2))) * eq +
      cos (b (i + 1)) * cos (b (i + 2)) * sin_sq_add_cos_sq (a i)
  · refine mul_right_cancel₀ hs.ne' ?_
    linear_combination hR - cos (b (i + 1)) * eq - cos (b (i + 2)) * ep

/-- Coordinates along a radical line, and the piece of it between the two adjacent sides. -/
theorem exists_radical_direction (i : Fin 3) : ∃ τ : ℂ, Complex.normSq τ = 1 ∧ (τ * conj (A i)).re =
    0 ∧
    let R := √(Complex.normSq (A i))
    let lo := -(cos (b (i + 2)) * r i ^ 2 / (R * footDistance (a i) (b (i + 2)) (b (i + 1))))
    let hi := cos (b (i + 1)) * r i ^ 2 / (R * footDistance (a i) (b (i + 1)) (b (i + 2)))
    lo ≤ hi ∧ ∀ t : ℝ, ((((R ^ 2)⁻¹ * A i + t * τ) * conj (u (i + 1))).re ≤ cos (b (i + 1)) ∧
        (((R ^ 2)⁻¹ * A i + t * τ) * conj (u (i + 2))).re ≤ cos (b (i + 2))) ↔ t ∈ Set.Icc lo hi :=
            by
  obtain ⟨h1, h2, hp, hq⟩ := h.corner i
  obtain ⟨hcos, hsin⟩ := h.sin_cos_angle i
  obtain ⟨σ, -, hc⟩ := h.exists_orientation
  have hs := (hc i).2
  have ha := (h.angle i).2
  set p := footDistance (a i) (b (i + 1)) (b (i + 2))
  set q := footDistance (a i) (b (i + 2)) (b (i + 1))
  set h' := cos (b (i + 1))
  set k' := cos (b (i + 2))
  set R := √(Complex.normSq (A i))
  have hR : 0 < R := lt_trans one_pos (h.one_lt_sqrt_normSq i)
  have hR2 : R ^ 2 = 1 + r i ^ 2 := h.sqrt_normSq_sq i
  have hp' : p ^ 2 = R ^ 2 - h' ^ 2 := by
    rw [hR2]; linear_combination h1 + sin_sq_add_cos_sq (b (i + 1))
  set τ : ℂ := (R / p : ℝ) * (u (i + 1) - (h' / R ^ 2 : ℝ) * A i)
  have hτdot : ∀ w, (τ * conj w).re = R / p * ((u (i + 1) * conj w).re -
      h' / R ^ 2 * (A i * conj w).re) := fun w => by
    simp only [τ, mul_assoc, sub_mul, Complex.re_ofReal_mul, Complex.sub_re]
  have huu : (u (i + 1) * conj (u (i + 1))).re = 1 := by rw [Complex.mul_conj, Complex.ofReal_re,
      h.norm_u]
  have huA : (u (i + 1) * conj (A i)).re = h' := by
    refine Eq.trans ?_ (h.corner_left i)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hAA : (A i * conj (A i)).re = R ^ 2 := by rw [h.dot_self, hR2]
  have hτA : (τ * conj (A i)).re = 0 := by
    rw [hτdot, huA, hAA]
    field_simp
    ring
  have hτu : (τ * conj (u (i + 1))).re = p / R := by
    rw [hτdot, huu, h.corner_left]
    field_simp
    linear_combination -hp'
  have hτv : (τ * conj (u (i + 2))).re = -(q / R) := by
    rw [hτdot, h.corner_right, show (u (i + 1) * conj (u (i + 2))).re = -cos (a i) by linarith]
    field_simp
    rw [hR2]
    linear_combination -hcos
  have hτ1 : Complex.normSq τ = 1 := by
    have e : Complex.normSq τ = (τ * conj τ).re := by rw [Complex.mul_conj, Complex.ofReal_re]
    rw [e, hτdot, show (u (i + 1) * conj τ).re = p / R by
      rw [← hτu]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring,
      show (A i * conj τ).re = 0 by
        rw [← hτA]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring]
    field_simp
    ring
  refine ⟨τ, hτ1, hτA, ?_, fun t => ?_⟩
  · have : 0 < h' / p + k' / q := by
      rw [div_add_div _ _ hp.ne' hq.ne']
      refine div_pos ?_ (mul_pos hp hq)
      nlinarith [mul_pos hs (show 0 < 1 + r i ^ 2 by positivity)]
    have e : h' * r i ^ 2 / (R * p) + k' * r i ^ 2 / (R * q) = r i ^ 2 / R * (h' / p + k' / q) := by
      ring
    nlinarith [mul_nonneg (div_nonneg (sq_nonneg (r i)) hR.le) this.le]
  · have e : ∀ w, (((((R ^ 2)⁻¹ : ℝ) : ℂ) * A i + t * τ) * conj w).re =
        (R ^ 2)⁻¹ * (A i * conj w).re + t * (τ * conj w).re :=
      fun w => by simp only [add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
    rw [e, e, h.corner_left, h.corner_right, hτu, hτv, Set.mem_Icc, and_comm]
    have hr2 : r i ^ 2 = R ^ 2 - 1 := by linarith
    refine and_congr ?_ ?_
    · rw [neg_le (b := t), le_div_iff₀ (mul_pos hR hq), ← sub_nonneg]
      have e2 : k' - ((R ^ 2)⁻¹ * k' + t * -(q / R)) = (k' * r i ^ 2 - -t * (R * q)) / R ^ 2 := by
        rw [hr2]
        field_simp
        ring
      rw [e2]
      exact ⟨fun H => sub_nonneg.1 ((div_nonneg_iff.1 H).resolve_right fun hh =>
          absurd hh.2 (not_le.2 (pow_pos hR 2))).1,
        fun H => div_nonneg (sub_nonneg.2 H) (sq_nonneg R)⟩
    · rw [le_div_iff₀ (mul_pos hR hp), ← sub_nonneg]
      have e1 : h' - ((R ^ 2)⁻¹ * h' + t * (p / R)) = (h' * r i ^ 2 - t * (R * p)) / R ^ 2 := by
        rw [hr2]
        field_simp
        ring
      rw [e1]
      exact ⟨fun H => sub_nonneg.1 ((div_nonneg_iff.1 H).resolve_right fun hh =>
          absurd hh.2 (not_le.2 (pow_pos hR 2))).1,
        fun H => div_nonneg (sub_nonneg.2 H) (sq_nonneg R)⟩

end OneIdealVertexPicture

end Hyperbolic
