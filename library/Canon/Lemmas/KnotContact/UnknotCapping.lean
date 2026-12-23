/-
A null homotopy of orthonormal frames along a path on the conormal of the round circle, for tests
of capping paths.
-/
import Canon.Lemmas.KnotContact.Oval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A capping frame over the round circle

For `s` in `[0, π]` the vector `(-cos² s, -cos s sin s, sin s)` is normal to the circle at
`(cos s, sin s, 0)`.  A family of quaternions carries the standard pair of vectors to this vector
and to a unit vector making the angle `s` with the tangent, and shrinks along straight lines to
the unit quaternion.
-/

noncomputable section

namespace KnotContact.UnknotCapping

open scoped RealInnerProductSpace
open Real

/-- The four components of the quaternion at the parameter `s`, moved towards `1` by `r`. -/
def coord (s r : ℝ) (i : Fin 4) : ℝ :=
  ![(1 - r) * (cos (s / 2) ^ 3 + sin (s / 2) ^ 3) + r,
    (1 - r) * (cos (s / 2) * sin (s / 2) * (cos (s / 2) - sin (s / 2))),
    (1 - r) * (cos (s / 2) * sin (s / 2) * (cos (s / 2) + sin (s / 2))),
    (1 - r) * (cos (s / 2) * sin (s / 2) * (cos (s / 2) - sin (s / 2)))] i

/-- The square of the length of the quaternion `(a, b, c, d)`. -/
def normSq (q : Fin 4 → ℝ) : ℝ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

/-- The image of `(-1, 0, 0)` under the rotation of a quaternion. -/
def first (q : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (normSq q)⁻¹ • !₂[-(q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2), -(2 * (q 1 * q 2 + q 0 * q 3)),
    -(2 * (q 1 * q 3 - q 0 * q 2))]

/-- The image of `(0, 1, 0)` under the rotation of a quaternion. -/
def second (q : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (normSq q)⁻¹ • !₂[2 * (q 1 * q 2 - q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
    2 * (q 2 * q 3 + q 0 * q 1)]

/-- The frame over the square `[0, 1]²`: the parameter runs from `π` to `0`. -/
def frame (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (first (coord ((1 - x.1) * π) x.2), second (coord ((1 - x.1) * π) x.2))

theorem half_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cos ((1 - t) * π / 2) ∧ 0 ≤ sin ((1 - t) * π / 2) := by
  have h1 : 0 ≤ (1 - t) * π / 2 := by have := ht.2; positivity
  have h2 : (1 - t) * π / 2 ≤ π / 2 := by nlinarith [ht.1, pi_pos]
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩,
    sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [pi_pos])⟩

theorem coord_zero_pos {t r : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 < coord ((1 - t) * π) r 0 := by
  obtain ⟨hc, hs⟩ := half_mem ht
  have e := sin_sq_add_cos_sq ((1 - t) * π / 2)
  have hp : 0 < cos ((1 - t) * π / 2) ^ 3 + sin ((1 - t) * π / 2) ^ 3 := by
    rcases hc.eq_or_lt with h | h
    · have : sin ((1 - t) * π / 2) = 1 := by nlinarith
      rw [← h, this]
      norm_num
    · positivity
  simp only [coord, Matrix.cons_val_zero]
  rcases hr.1.eq_or_lt with h | h
  · rw [← h]; simpa using hp
  · have : 0 ≤ (1 - r) * (cos ((1 - t) * π / 2) ^ 3 + sin ((1 - t) * π / 2) ^ 3) :=
      mul_nonneg (by linarith [hr.2]) hp.le
    linarith

theorem normSq_pos {q : Fin 4 → ℝ} (h : 0 < q 0) : 0 < normSq q := by
  simp only [normSq]
  positivity

theorem norm_smul_vec {a b c n : ℝ} (hn : 0 < n) (h : a * a + b * b + c * c = n ^ 2) :
    ‖n⁻¹ • (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hn).le,
    norm_eq_sqrt_real_inner (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), inner_vec, h,
    Real.sqrt_sq hn.le, inv_mul_cancel₀ hn.ne']

theorem orthonormal_frame {a : ℝ × ℝ} (h : a ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    ‖(frame a).1‖ = 1 ∧ ‖(frame a).2‖ = 1 ∧ ⟪(frame a).1, (frame a).2⟫ = 0 := by
  have hn := normSq_pos (coord_zero_pos h.1 h.2)
  simp only [frame]
  set q := coord ((1 - a.1) * π) a.2
  refine ⟨?_, ?_, ?_⟩
  · exact norm_smul_vec hn (by simp only [normSq]; ring)
  · exact norm_smul_vec hn (by simp only [normSq]; ring)
  · rw [first, second, real_inner_smul_left, real_inner_smul_right, inner_vec]
    ring

theorem continuousOn_frame : ContinuousOn frame (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hq : ∀ i, Continuous fun x : ℝ × ℝ => coord ((1 - x.1) * π) x.2 i := by
    intro i
    fin_cases i <;> simp only [coord, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> fun_prop
  have hn : ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      normSq (coord ((1 - x.1) * π) x.2) ≠ 0 := fun x hx =>
    (normSq_pos (coord_zero_pos hx.1 hx.2)).ne'
  have hv : ∀ f g h : (ℝ × ℝ) → ℝ, Continuous f → Continuous g → Continuous h →
      Continuous fun x => (!₂[f x, g x, h x] : EuclideanSpace ℝ (Fin 3)) := fun f g h hf hg hh =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simpa)
  have h1 : ContinuousOn (fun x : ℝ × ℝ => (normSq (coord ((1 - x.1) * π) x.2))⁻¹)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.inv₀ ?_ hn
    exact (((((hq 0).pow 2).add ((hq 1).pow 2)).add ((hq 2).pow 2)).add ((hq 3).pow 2)).continuousOn
  exact (h1.smul (hv _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn).prodMk
    (h1.smul (hv _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn)

theorem normSq_bottom (s : ℝ) : normSq (coord s 0) = 1 := by
  have e := sin_sq_add_cos_sq (s / 2)
  simp only [normSq, coord, Fin.isValue, Matrix.cons_val]
  linear_combination
    ((cos (s / 2) ^ 4 + cos (s / 2) ^ 2 * sin (s / 2) ^ 2 * 2 + sin (s / 2) ^ 4) +
      (cos (s / 2) ^ 2 + sin (s / 2) ^ 2) + 1) * e

/-- On the bottom edge the first vector is normal to the circle at the parameter. -/
theorem first_bottom (s : ℝ) :
    first (coord s 0) = !₂[-(cos s * cos s), -(cos s * sin s), sin s] := by
  have e := sin_sq_add_cos_sq (s / 2)
  have hc : cos s = cos (s / 2) ^ 2 - sin (s / 2) ^ 2 := by
    rw [show s = 2 * (s / 2) by ring, cos_two_mul']
    ring_nf
  have hs : sin s = 2 * sin (s / 2) * cos (s / 2) := by
    rw [show s = 2 * (s / 2) by ring, sin_two_mul]
    ring_nf
  rw [first, normSq_bottom, inv_one, one_smul, hc, hs]
  ext i
  fin_cases i <;> simp only [coord, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val]
  · linear_combination
      -((cos (s / 2) ^ 2 - sin (s / 2) ^ 2) ^ 2) * e
  · linear_combination
      -(2 * sin (s / 2) * cos (s / 2) * (cos (s / 2) ^ 2 - sin (s / 2) ^ 2)) * e
  · linear_combination
      (2 * sin (s / 2) * cos (s / 2) * (cos (s / 2) ^ 2 + sin (s / 2) ^ 2 + 1)) * e

/-- On the bottom edge the second vector makes the angle `s` with the tangent of the circle. -/
theorem second_bottom (s : ℝ) :
    second (coord s 0) = !₂[-(cos s * sin s) + sin s * sin s * cos s,
      cos s * cos s + sin s * sin s * sin s, sin s * cos s] := by
  have e := sin_sq_add_cos_sq (s / 2)
  have hc : cos s = cos (s / 2) ^ 2 - sin (s / 2) ^ 2 := by
    rw [show s = 2 * (s / 2) by ring, cos_two_mul']
    ring_nf
  have hs : sin s = 2 * sin (s / 2) * cos (s / 2) := by
    rw [show s = 2 * (s / 2) by ring, sin_two_mul]
    ring_nf
  rw [second, normSq_bottom, inv_one, one_smul, hc, hs]
  ext i
  fin_cases i <;> simp only [coord, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val]
  · linear_combination
      (2 * sin (s / 2) * cos (s / 2) * (sin (s / 2) ^ 2 - cos (s / 2) ^ 2)) * e
  · linear_combination ((cos (s / 2) ^ 2 - sin (s / 2) ^ 2) ^ 2) * e
  · linear_combination
      (2 * sin (s / 2) * cos (s / 2) * (cos (s / 2) ^ 2 - sin (s / 2) ^ 2)) * e

/-- On the three other edges the frame is constant. -/
theorem frame_edges (r : ℝ) :
    frame (0, r) = frame (0, 0) ∧ frame (1, r) = frame (0, 0) ∧ frame (r, 1) = frame (0, 0) := by
  have base : ∀ q : Fin 4 → ℝ, q 0 ≠ 0 → q 1 = 0 → q 2 = 0 → q 3 = 0 →
      first q = !₂[-1, 0, 0] ∧ second q = !₂[0, 1, 0] := by
    intro q h0 h1 h2 h3
    constructor <;> (ext i; fin_cases i <;> simp [first, second, normSq, h1, h2, h3, h0])
  have hval : ∀ s' r' : ℝ, (s' = 0 ∨ s' = π ∨ r' = 1) →
      first (coord s' r') = !₂[-1, 0, 0] ∧ second (coord s' r') = !₂[0, 1, 0] := by
    intro s' r' h
    apply base <;> rcases h with h | h | h <;> simp [coord, h]
  have h00 := hval ((1 - 0) * π) 0 (Or.inr (Or.inl (by ring)))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := hval ((1 - 0) * π) r (Or.inr (Or.inl (by ring)))
    exact Prod.ext (a.trans h00.1.symm) (b.trans h00.2.symm)
  · obtain ⟨a, b⟩ := hval ((1 - 1) * π) r (Or.inl (by ring))
    exact Prod.ext (a.trans h00.1.symm) (b.trans h00.2.symm)
  · obtain ⟨a, b⟩ := hval ((1 - r) * π) 1 (Or.inr (Or.inr rfl))
    exact Prod.ext (a.trans h00.1.symm) (b.trans h00.2.symm)

end KnotContact.UnknotCapping

end
