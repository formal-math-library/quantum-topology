/-
The holonomy does not change across a triangle of feet.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Curvature
import Canon.Lemmas.Jacobi.Strands.Sweep.Segment

/-!
# Triangles of feet

A segment from a vertex to the opposite side cuts a triangle of feet into two triangles, each with
this segment as a side at a level.  Almost every such segment moves apart all lines that the plane
moves apart, and then the sweep across each part is a triangle identity.

## Main results

* `Jacobi.Strands.segment_feetAt`
* `Jacobi.Strands.exists_generic_cut`
* `Jacobi.Strands.segment_mul_segment_of_crossingIdentity`
* `Jacobi.Strands.segment_mul_segment_of_triangle`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ}

/-- The holonomy between two parameters of a line that is nowhere level. -/
theorem segment_feetAt (p v w : Feet n) (l : ℝ × ℝ) {x y : ℝ} (hxy : x < y) :
    holonomy (feetAt p v w (l.1, 0)) (feetVelocity v w (l.2, 1)) x y =
      segment (feetAt p v w (Sweep.lineAt l x, x)) (feetAt p v w (Sweep.lineAt l y, y)) := by
  have e : ∀ t, feetAt p v w (Sweep.lineAt l t, t) =
      feetAt p v w (l.1, 0) + t • feetVelocity v w (l.2, 1) := fun t => by
    simp only [feetAt, feetVelocity, Sweep.lineAt]
    module
  rw [e, e, segment_part _ _ hxy]

/-- The holonomy between two parameters at a level. -/
theorem segment_level (p v w : Feet n) (t : ℝ) {a b : ℝ} (hab : a < b) :
    holonomy (p + t • w) v a b = segment (feetAt p v w (a, t)) (feetAt p v w (b, t)) := by
  have e : ∀ a, feetAt p v w (a, t) = p + t • w + a • v := fun a => by
    simp only [feetAt]
    module
  rw [e, e, segment_part _ _ hab]

/-- A cut from a vertex that keeps apart what the triangle moves apart. -/
theorem exists_generic_cut (v w : Feet n) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ ∀ a b, (m • w - v) a = (m • w - v) b → v a = v b ∧ w a = w b := by
  set bad : Fin n × Fin n × Fin 2 → ℝ :=
    fun q => (v q.1 q.2.2 - v q.2.1 q.2.2) / (w q.1 q.2.2 - w q.2.1 q.2.2)
  obtain ⟨m, hm, hgood⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff (finite_range bad)).nonempty
  refine ⟨m, hm.1, hm.2, fun a b h => ?_⟩
  have hj : ∀ j, v a j = v b j ∧ w a j = w b j := fun j => by
    have h' := congrFun h j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h'
    by_cases hw : w a j = w b j
    · exact ⟨by rw [hw] at h'; linarith, hw⟩
    · refine absurd ⟨(a, b, j), ?_⟩ hgood
      change (v a j - v b j) / (w a j - w b j) = m
      rw [div_eq_iff (sub_ne_zero.2 hw)]
      linarith
  exact ⟨funext fun j => (hj j).1, funext fun j => (hj j).2⟩

/-- **The holonomy does not change across a triangle** with distinct feet. -/
theorem segment_mul_segment_of_crossingIdentity
    (hC : ∀ (p v w : Feet n) (D : ℕ), (∀ a b, v a = v b → w a = w b) → CrossingIdentity p v w D)
    {P Q R : Feet n}
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      Function.Injective (P + a • (Q - P) + b • (R - P))) :
    segment P Q * segment Q R = segment P R := by
  obtain ⟨m, hm0, hm1, hcut⟩ := exists_generic_cut (Q - P) (R - P)
  set M : Feet n := P + m • (R - P) with hM
  set v : Feet n := M - Q with hv
  set w : Feet n := R - M with hw
  have hv' : v = m • (R - P) - (Q - P) := by rw [hv, hM]; abel
  have hw' : w = (1 - m) • (R - P) := by rw [hw, hM]; module
  have hgen : ∀ a b, v a = v b → w a = w b := fun a b e => by
    rw [hv'] at e
    rw [hw', Pi.smul_apply, Pi.smul_apply, (hcut a b e).2]
  have hC' : ∀ D, CrossingIdentity Q v w D := fun D => hC Q v w D hgen
  -- the corners
  have eQ : feetAt Q v w (0, 0) = Q := by simp [feetAt]
  have eM : feetAt Q v w (1, 0) = M := by simp [feetAt, hv]
  have eR : feetAt Q v w (1, 1) = R := by simp [feetAt, hv, hw]
  set k : ℝ := m / (1 - m) with hk
  have hk0 : 0 < k := div_pos hm0 (sub_pos.2 hm1)
  have hkm : k * (1 - m) = m := div_mul_cancel₀ _ (sub_pos.2 hm1).ne'
  have eP : feetAt Q v w (1, -k) = P := by
    have e : (-k) • w = -(m • (R - P)) := by rw [hw', smul_smul, neg_mul, hkm, neg_smul]
    simp only [feetAt, e, one_smul, hv']
    abel
  -- distinct feet in the triangle
  have hin : ∀ a t : ℝ, a ≤ 1 → 0 ≤ a * m + t * (1 - m) → t ≤ a →
      (a, t) ∈ distinctRegion Q v w := fun a t ha hb hta => by
    have e : (fun i j => Q i j + a * v i j + t * w i j) =
        P + (1 - a) • (Q - P) + (a * m + t * (1 - m)) • (R - P) := by
      funext i j
      simp only [hv', hw', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [distinctRegion, FeetDistinct, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [e]
    exact h _ _ (by linarith) hb (by nlinarith)
  -- the part at the vertex of `R`
  have hupper : segment Q R = segment Q M * segment M R := by
    have key := holonomy_sweep hgen hC' (l := (0, 1)) (c := (1, 0)) (zero_le_one' ℝ)
      (fun t ht => by simp [Sweep.lineAt, ht.2]) fun t ht a ha => by
        simp only [Sweep.lineAt, zero_add, one_mul, zero_mul, add_zero, mem_Icc] at ha
        exact hin a t ha.2 (add_nonneg (mul_nonneg (ht.1.trans ha.1) hm0.le)
          (mul_nonneg ht.1 (sub_pos.2 hm1).le)) ha.1
    rw [segment_feetAt _ _ _ (0, 1) zero_lt_one, segment_feetAt _ _ _ (1, 0) zero_lt_one] at key
    simp only [Sweep.lineAt, zero_add, one_mul, zero_mul, add_zero, holonomy_self, mul_one, eQ,
      eR, eM] at key
    rwa [segment_level _ _ _ 0 zero_lt_one, eQ, eM] at key
  -- the part at the vertex of `P`
  have hlower : segment P Q * segment Q M = segment P M := by
    have hneg : -k ≤ 0 := neg_nonpos.2 hk0.le
    have hline : ∀ t, Sweep.lineAt (0, -1 / k) t = -t / k := fun t => by
      simp only [Sweep.lineAt]
      ring
    have key := holonomy_sweep hgen hC' (l := (0, -1 / k)) (c := (1, 0)) hneg
      (fun t ht => by
        rw [hline, div_le_iff₀ hk0]
        simp only [Sweep.lineAt, zero_mul, add_zero, one_mul]
        linarith [ht.1]) fun t ht a ha => by
        rw [hline] at ha
        simp only [Sweep.lineAt, zero_mul, add_zero, mem_Icc, div_le_iff₀ hk0] at ha
        have h0 : 0 ≤ a := by nlinarith [ht.2, ha.1]
        refine hin a t ha.2 ?_ (ht.2.trans h0)
        nlinarith [mul_le_mul_of_nonneg_right (show -t ≤ a * k from ha.1) (sub_pos.2 hm1).le]
    rw [segment_feetAt _ _ _ (0, -1 / k) (neg_lt_zero.2 hk0),
      segment_feetAt _ _ _ (1, 0) (neg_lt_zero.2 hk0)] at key
    simp only [hline, neg_neg, neg_zero, zero_div, div_self hk0.ne'] at key
    simp only [Sweep.lineAt, zero_mul, add_zero, holonomy_self, one_mul, eP, eQ, eM] at key
    rwa [segment_level _ _ _ 0 zero_lt_one, eQ, eM] at key
  rw [hupper, ← mul_assoc, hlower]
  exact segment_mul_segment P R hm0 hm1

/-- **The holonomy of two sides of a triangle with distinct feet is that of the third.** -/
theorem segment_mul_segment_of_triangle {P Q R : Feet n}
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      Function.Injective (P + a • (Q - P) + b • (R - P))) :
    segment P Q * segment Q R = segment P R :=
  segment_mul_segment_of_crossingIdentity (fun _ _ _ _ hgen => crossingIdentity hgen) h

end Jacobi.Strands

end
