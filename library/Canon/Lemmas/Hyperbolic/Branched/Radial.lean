/-
Radial segments from the ends of a branched developing map.
-/
import Canon.Lemmas.Hyperbolic.Branched.Free
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Coordinates

/-!
# Radial segments

In a space of convex balls a point between two others lies on their segment, and nearest points on
convex sets are unique and depend continuously on the point.  In hyperbolic space a segment has
one extension of each length.

## Main results

* `HypConvex.eq_of_dist_eq`, `HypConvex.foot_unique`, `HypConvex.cosh_dist_foot_le`.
* `Hyperbolic.UpperHalfSpace.exists_eq_combination`, `eq_of_between`: **no branching**.
* `Hyperbolic.Branched.IsEnd.isClosed_image`.
-/

open Real Set Metric HypConvex _root_.UpperHalfSpace _root_.UpperHalfSpace.TruncatedTetrahedron

noncomputable section

namespace HypConvex

variable {X : Type*} [MetricSpace X] (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
include hX

/-- A point at the distances of a point of a segment from its ends is that point. -/
theorem eq_of_dist_eq {c : ℝ → X} {p q u : X} (hc : IsSegment c p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : dist p u = t * dist p q)
    (hq : dist u q = (1 - t) * dist p q) : c t = u := by
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at hp
    have h := hc.dist_left ht
    rw [← h0, mul_zero] at h
    rw [← dist_eq_zero.1 h, dist_eq_zero.1 hp]
  have h := below_of_forall hX hc u t ht
  rw [hc.zero, hc.one, dist_comm u p, hp, hq] at h
  have e : sinh ((1 - t) * dist p q) * cosh (t * dist p q) +
      sinh (t * dist p q) * cosh ((1 - t) * dist p q) = sinh (dist p q) := by
    conv_rhs => rw [show dist p q = (1 - t) * dist p q + t * dist p q by ring, sinh_add]
    ring
  have h1 : cosh (dist u (c t)) ≤ 1 := le_of_mul_le_mul_right (by linarith) (sinh_pos_iff.2 h0)
  by_contra hne
  linarith [one_lt_cosh.2 (dist_pos.2 (Ne.symm hne)).ne']

variable {K : Set X}
  (hK : ∀ {c : ℝ → X} {p q}, IsSegment c p q → p ∈ K → q ∈ K → MapsTo c (Icc 0 1) K)
include hK

/-- Nearest points of near points are near. -/
theorem cosh_dist_foot_le {x x' a a' : X} (ha : a ∈ K) (hfoot : dist x a = infDist x K)
    (ha' : a' ∈ K) (hfoot' : dist x' a' = infDist x' K) :
    cosh (dist x a) * cosh (dist a a') ≤ cosh (dist x a + 2 * dist x x') := by
  refine (cosh_mul_cosh_le_of_foot hX hK ha hfoot ha').trans (cosh_le_cosh.2 ?_)
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
  have h := infDist_le_infDist_add_dist (x := x') (y := x) (s := K)
  rw [← hfoot, ← hfoot', dist_comm x' x] at h
  linarith [dist_triangle x x' a']

/-- **The nearest point is unique.** -/
theorem foot_unique {x a a' : X} (ha : a ∈ K) (hfoot : dist x a = infDist x K) (ha' : a' ∈ K)
    (hle : dist x a' ≤ dist x a) : a = a' := by
  have hfoot' : dist x a' = infDist x K :=
    le_antisymm (hle.trans_eq hfoot) (infDist_le_dist_of_mem ha')
  have h := cosh_dist_foot_le hX hK ha hfoot ha' hfoot'
  rw [dist_self, mul_zero, add_zero] at h
  by_contra hne
  nlinarith [one_lt_cosh.2 (dist_pos.2 hne).ne', cosh_pos (dist x a)]

end HypConvex

namespace Hyperbolic

/-- A point between two others is a positive combination of their vectors. -/
theorem UpperHalfSpace.exists_eq_combination {x y p : UpperHalfSpace}
    (h : dist x p + dist p y = dist x y)
    (hxy : x ≠ y) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a + b ≤ 1 ∧ sheetVector p = a • sheetVector x + b • sheetVector y := by
  set s := dist x p
  set t := dist p y
  have hs : 0 ≤ s := dist_nonneg
  have ht : 0 ≤ t := dist_nonneg
  have hpos : 0 < s + t := h.symm ▸ dist_pos.2 hxy
  have hS : 0 < Real.sinh (s + t) := Real.sinh_pos_iff.2 hpos
  set a := Real.sinh t / Real.sinh (s + t) with ha
  set b := Real.sinh s / Real.sinh (s + t) with hb
  have ha0 : 0 ≤ a := div_nonneg (Real.sinh_nonneg_iff.2 ht) hS.le
  have hb0 : 0 ≤ b := div_nonneg (Real.sinh_nonneg_iff.2 hs) hS.le
  have es : a + b * Real.cosh (s + t) = Real.cosh s := by
    rw [ha, hb]
    field_simp
    rw [Real.sinh_add, Real.cosh_add]
    linear_combination -Real.sinh t * Real.cosh_sq_sub_sinh_sq s
  have et : a * Real.cosh (s + t) + b = Real.cosh t := by
    rw [ha, hb]
    field_simp
    rw [Real.sinh_add, Real.cosh_add]
    linear_combination -Real.sinh s * Real.cosh_sq_sub_sinh_sq t
  have est : a * Real.cosh s + b * Real.cosh t = 1 := by
    rw [ha, hb]
    field_simp
    rw [Real.sinh_add]
    ring
  have hn : a ^ 2 + b ^ 2 + 2 * a * b * Real.cosh (s + t) = 1 := by
    linear_combination est + a * es + b * et
  refine ⟨a, b, ha0, hb0, ?_, ?_⟩
  · nlinarith [Real.one_le_cosh (s + t), mul_nonneg ha0 hb0]
  · have hv : minkowskiPairing (sheetVector p - (a • sheetVector x + b • sheetVector y))
        (sheetVector p - (a • sheetVector x + b • sheetVector y)) = 0 := by
      simp only [minkowskiPairing_sub_left, minkowskiPairing_sub_right, minkowskiPairing_add_left,
        minkowskiPairing_add_right, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
        sheetVector_self, minkowskiPairing_comm (sheetVector y) (sheetVector x),
        minkowskiPairing_comm (sheetVector p) (sheetVector x)]
      rw [← cosh_dist_eq_pairing, ← cosh_dist_eq_pairing, ← cosh_dist_eq_pairing,
        ← cosh_dist_eq_pairing, dist_comm y p, ← h]
      linear_combination hn - 2 * est
    by_contra hne
    have hperp : minkowskiPairing (sheetVector p - (a • sheetVector x + b • sheetVector y))
        (sheetVector x) = 0 := by
      simp only [minkowskiPairing_sub_left, minkowskiPairing_add_left, minkowskiPairing_smul_left,
        sheetVector_self, minkowskiPairing_comm (sheetVector p) (sheetVector x),
        minkowskiPairing_comm (sheetVector y) (sheetVector x)]
      rw [← cosh_dist_eq_pairing, ← cosh_dist_eq_pairing, ← h]
      linear_combination -es
    exact (minkowskiPairing_self_neg (sub_ne_zero.2 hne) (by rw [sheetVector_self]; norm_num)
      hperp).ne hv

/-- **No branching**: a segment of hyperbolic space has one extension of a given length. -/
theorem UpperHalfSpace.eq_of_between {z u w w' : UpperHalfSpace} (hzu : z ≠ u)
    (h : dist z u + dist u w = dist z w) (h' : dist z u + dist u w' = dist z w')
    (he : dist u w = dist u w') : w = w' := by
  have hpos : 0 < dist z u := dist_pos.2 hzu
  have key : ∀ v, dist z u + dist u v = dist z v → ∃ a b : ℝ,
      a + b * cosh (dist z u + dist u v) = cosh (dist z u) ∧
      a * cosh (dist z u) + b * cosh (dist u v) = 1 ∧
      sheetVector u = a • sheetVector z + b • sheetVector v := by
    intro v hv
    have hne : z ≠ v := fun e => by
      subst e; rw [dist_self] at hv; linarith [dist_nonneg (x := u) (y := z)]
    obtain ⟨a, b, -, -, -, hu⟩ := exists_eq_combination hv hne
    refine ⟨a, b, ?_, ?_, hu⟩
    · have h := congrArg (minkowskiPairing (sheetVector z)) hu
      rw [minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right,
        sheetVector_self, ← cosh_dist_eq_pairing, ← cosh_dist_eq_pairing, ← hv] at h
      linarith
    · have h := congrArg (minkowskiPairing (sheetVector u)) hu
      rw [minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right,
        sheetVector_self, ← cosh_dist_eq_pairing, ← cosh_dist_eq_pairing, dist_comm u z] at h
      linarith
  obtain ⟨a, b, e1, e2, hu⟩ := key w h
  obtain ⟨a', b', e1', e2', hu'⟩ := key w' h'
  rw [← he] at e1' e2'
  set s := dist z u with hs
  set t := dist u w with ht
  have hdet : cosh t - cosh s * cosh (s + t) < 0 := by
    rw [cosh_add]
    have hc := cosh_sq s
    have h3 := mul_pos (pow_pos (sinh_pos_iff.2 hpos) 2) (cosh_pos t)
    have h4 := mul_nonneg (mul_nonneg (cosh_pos s).le (sinh_nonneg_iff.2 hpos.le))
      (sinh_nonneg_iff.2 (dist_nonneg (x := u) (y := w)))
    have h5 : cosh s ^ 2 * cosh t = (sinh s ^ 2 + 1) * cosh t := by rw [hc]
    rw [← ht] at h4
    linarith
  have hb : b = b' := by
    refine mul_right_cancel₀ hdet.ne ?_
    linear_combination e2 - e2' - cosh s * (e1 - e1')
  have ha : a = a' := by rw [hb] at e1; linarith
  have hb0 : b ≠ 0 := fun h0 => by
    rw [h0] at e1 e2
    have : a = cosh s := by linarith
    subst this
    nlinarith [one_lt_cosh.2 hpos.ne']
  refine UpperHalfSpace.sheetVector_injective (smul_right_injective _ hb0 ?_)
  have := hu.symm.trans hu'
  rw [← ha, ← hb] at this
  exact add_left_cancel this

namespace Branched.IsEnd

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {D : X → UpperHalfSpace} {Sing : Set X}
  {E : EndData X}

/-- The image of an end is closed. -/
theorem isClosed_image (hE : IsEnd D Sing E) : IsClosed (D '' E.carrier) := by
  have : CompleteSpace E.carrier := hE.isClosed.completeSpace_coe
  have hiso : Isometry (fun z : E.carrier => D z) := Isometry.of_dist_eq fun z w =>
    hE.isometric z z.2 w w.2
  rw [image_eq_range]
  exact hiso.isClosedEmbedding.isClosed_range

end Branched.IsEnd

end Hyperbolic
