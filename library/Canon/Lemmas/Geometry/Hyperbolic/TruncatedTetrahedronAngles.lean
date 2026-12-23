/-
A bound on equal dihedral angles of a truncated tetrahedron.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron
import Mathlib.Tactic.LinearCombination

/-!
# Six equal dihedral angles

The Gram matrix of the faces of a truncated tetrahedron has signature `(1, 3)`, which keeps six
equal angles below `arccos (1/3)`.
-/

noncomputable section

open Real

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The vector of a point has square one. -/
theorem toMinkowski_sq (p : UpperHalfSpace) :
    toMinkowski p 1 ^ 2 + toMinkowski p 2 ^ 2 + toMinkowski p 3 ^ 2 + 1 = toMinkowski p 0 ^ 2 := by
  have h := p.height_pos
  simp [toMinkowski]
  field_simp
  ring

/-- No truncated tetrahedron has six equal angles below `π` with cosine at most `1/3`. -/
theorem angles_ne_const (T : TruncatedTetrahedron) {c : ℝ} (hπ : c < π)
    (hc : arccos (1 / 3) ≤ c) : T.angles ≠ fun _ => c := by
  intro h
  set N : Fin 4 → ℝ := fun i => √(-minkowskiPairing (T.normal i) (T.normal i))
  have hN : ∀ i, 0 < N i := fun i => Real.sqrt_pos.2 (neg_pos.2 (T.normal_spacelike i))
  have h13 : 0 < arccos (1 / 3 : ℝ) := arccos_pos.2 (by norm_num)
  have hcx : cos c ≤ 1 / 3 := by
    have := cos_le_cos_of_nonneg_of_le_pi h13.le hπ.le hc
    rwa [cos_arccos (by norm_num) (by norm_num)] at this
  have hd : ∀ i j : Fin 4, i ≠ j → minkowskiPairing (T.normal i) (T.normal j) =
      cos c * (N i * N j) := by
    intro i j hij
    have sym : ∀ k l, T.dihedralAngle k l = T.dihedralAngle l k := fun k l => by
      simp only [TruncatedTetrahedron.dihedralAngle, minkowskiPairing]
      ring_nf
    have e0 : c = T.dihedralAngle 0 1 := (congrFun h 0).symm
    have e1 : c = T.dihedralAngle 0 2 := (congrFun h 1).symm
    have e2 : c = T.dihedralAngle 1 2 := (congrFun h 2).symm
    have e3 : c = T.dihedralAngle 2 3 := (congrFun h 3).symm
    have e4 : c = T.dihedralAngle 1 3 := (congrFun h 4).symm
    have e5 : c = T.dihedralAngle 0 3 := (congrFun h 5).symm
    have ha : T.dihedralAngle i j = c := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact e0.symm
        | exact (sym _ _).trans e0.symm
        | exact e3.symm
        | exact (sym _ _).trans e3.symm
        | exact e1.symm
        | exact (sym _ _).trans e1.symm
        | exact e4.symm
        | exact (sym _ _).trans e4.symm
        | exact e2.symm
        | exact (sym _ _).trans e2.symm
        | exact e5.symm
        | exact (sym _ _).trans e5.symm
    have hs : √(minkowskiPairing (T.normal i) (T.normal i) *
        minkowskiPairing (T.normal j) (T.normal j)) = N i * N j := by
      rw [← Real.sqrt_mul (neg_pos.2 (T.normal_spacelike i)).le, neg_mul_neg]
    rw [TruncatedTetrahedron.dihedralAngle, hs] at ha
    rw [← div_eq_iff (mul_pos (hN i) (hN j)).ne', ← ha, cos_arccos]
    · by_contra hlt
      rw [arccos_of_le_neg_one (not_le.1 hlt).le] at ha
      linarith
    · by_contra hlt
      rw [arccos_of_one_le (not_le.1 hlt).le] at ha
      linarith
  have hind : LinearIndependent ℝ T.normal := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have h' := congrArg (minkowskiPairing (T.vertex t)) hg
    have hsum : minkowskiPairing (T.vertex t) (∑ i, g i • T.normal i) =
        ∑ i, g i * minkowskiPairing (T.vertex t) (T.normal i) := by
      simp only [minkowskiPairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [hsum, Finset.sum_eq_single t (fun i _ hi => by rw [T.vertex_orthogonal i t hi, mul_zero])
      (by simp)] at h'
    simp [minkowskiPairing] at h'
    exact h'.resolve_right (T.vertex_pairing_pos t).ne'
  obtain ⟨p, -⟩ := T.nonempty
  have hps := toMinkowski_sq p
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (show toMinkowski p ∈ Submodule.span ℝ (Set.range T.normal) by
      rw [hind.span_eq_top_of_card_eq_finrank (by simp)]; trivial)
  have one : minkowskiPairing (toMinkowski p) (toMinkowski p) = 1 := by
    simp only [minkowskiPairing]; linarith [hps]
  have exp : minkowskiPairing (toMinkowski p) (toMinkowski p) =
      ∑ i, ∑ j, g i * g j * minkowskiPairing (T.normal i) (T.normal j) := by
    rw [← hg]
    simp only [minkowskiPairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  have hdd : ∀ i, minkowskiPairing (T.normal i) (T.normal i) = -(N i * N i) := fun i => by
    rw [Real.mul_self_sqrt (neg_pos.2 (T.normal_spacelike i)).le, neg_neg]
  simp only [Fin.sum_univ_four, hdd, hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide),
    hd 1 0 (by decide), hd 1 2 (by decide), hd 1 3 (by decide), hd 2 0 (by decide),
    hd 2 1 (by decide), hd 2 3 (by decide), hd 3 0 (by decide), hd 3 1 (by decide),
    hd 3 2 (by decide)] at exp
  rw [one] at exp
  have hx := neg_one_le_cos c
  rcases le_or_gt (cos c) 0 with hs | hs
  · nlinarith [mul_nonneg (neg_nonneg.2 hs) (sq_nonneg (g 0 * N 0 + g 1 * N 1 + g 2 * N 2 + g 3 * N 3)),
      mul_nonneg (by linarith : 0 ≤ 1 + cos c) (sq_nonneg (g 0 * N 0)),
      mul_nonneg (by linarith : 0 ≤ 1 + cos c) (sq_nonneg (g 1 * N 1)),
      mul_nonneg (by linarith : 0 ≤ 1 + cos c) (sq_nonneg (g 2 * N 2)),
      mul_nonneg (by linarith : 0 ≤ 1 + cos c) (sq_nonneg (g 3 * N 3))]
  · nlinarith [mul_nonneg hs.le (sq_nonneg (g 0 * N 0 - g 1 * N 1)),
      mul_nonneg hs.le (sq_nonneg (g 0 * N 0 - g 2 * N 2)),
      mul_nonneg hs.le (sq_nonneg (g 0 * N 0 - g 3 * N 3)),
      mul_nonneg hs.le (sq_nonneg (g 1 * N 1 - g 2 * N 2)),
      mul_nonneg hs.le (sq_nonneg (g 1 * N 1 - g 3 * N 3)),
      mul_nonneg hs.le (sq_nonneg (g 2 * N 2 - g 3 * N 3)),
      mul_nonneg (by linarith : 0 ≤ 1 - 3 * cos c) (sq_nonneg (g 0 * N 0)),
      mul_nonneg (by linarith : 0 ≤ 1 - 3 * cos c) (sq_nonneg (g 1 * N 1)),
      mul_nonneg (by linarith : 0 ≤ 1 - 3 * cos c) (sq_nonneg (g 2 * N 2)),
      mul_nonneg (by linarith : 0 ≤ 1 - 3 * cos c) (sq_nonneg (g 3 * N 3))]

end UpperHalfSpace.TruncatedTetrahedron

end
