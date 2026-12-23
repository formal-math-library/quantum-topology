/-
Pairs of commuting maps of the quaternions which are twisted from the right.
-/
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Analysis.Quaternion

/-!
# Fixed vectors of a pair of twisted maps

Let `p` and `q` be anticommuting quaternions with square `-1`.  A linear isometry of the quaternions
which commutes with the multiplication by `p` from the right and anticommutes with that by `q`, and
one for which it is the other way round, have a common fixed vector if they commute, and it is
unique up to real multiples.

## Main result

* `FurtherProofs.InstantonKnot.exists_fixed_iff`: the theorem.
-/

open scoped Quaternion
open QuaternionAlgebra (Basis)

namespace FurtherProofs.InstantonKnot

variable (b : Basis ℍ[ℝ] (-1 : ℝ) 0 (-1))

/-- The automorphism of the quaternions which belongs to the basis. -/
private noncomputable def lift : ℍ[ℝ] →ₐ[ℝ] ℍ[ℝ] := b.liftHom

private theorem lift_apply (w : ℍ[ℝ]) :
    lift b w = w.re • 1 + w.imI • b.i + w.imJ • b.j + w.imK • b.k := by
  show algebraMap ℝ ℍ[ℝ] w.re + w.imI • b.i + w.imJ • b.j + w.imK • b.k = _
  rw [Algebra.algebraMap_eq_smul_one]

private theorem bijective_lift : Function.Bijective (lift b) :=
  have h : Function.Injective (lift b) := (lift b).toRingHom.injective
  ⟨h, LinearMap.surjective_of_injective (f := (lift b).toLinearMap) h⟩

/-- Quaternions which commute with the basis are real. -/
theorem exists_eq_smul_one {u : ℍ[ℝ]} (h : u * b.i = b.i * u) (h' : u * b.j = b.j * u) :
    ∃ r : ℝ, u = r • 1 := by
  obtain ⟨w, rfl⟩ := (bijective_lift b).2 u
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  rw [show b.i = lift b i by simp [lift_apply, hi], ← map_mul, ← map_mul,
    (bijective_lift b).1.eq_iff] at h
  rw [show b.j = lift b j by simp [lift_apply, hj], ← map_mul, ← map_mul,
    (bijective_lift b).1.eq_iff] at h'
  simp [Quaternion.ext_iff, hi, hj] at h h'
  refine ⟨w.re, ?_⟩
  rw [lift_apply, show w.imI = 0 by linarith, show w.imJ = 0 by linarith,
    show w.imK = 0 by linarith]
  simp

variable {L L' : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}

/-- Maps which commute with the multiplications from the right are multiplications. -/
private theorem apply_eq_mul (h : ∀ v, L (v * b.i) = L v * b.i) (h' : ∀ v, L (v * b.j) = L v * b.j)
    (v : ℍ[ℝ]) : L v = L 1 * v := by
  obtain ⟨w, rfl⟩ := (bijective_lift b).2 v
  have h1 : L b.i = L 1 * b.i := by simpa using h 1
  have h2 : L b.j = L 1 * b.j := by simpa using h' 1
  have h3 : L b.k = L 1 * b.k := by rw [← b.i_mul_j, h', h1, mul_assoc]
  simp [lift_apply, h1, h2, h3, mul_add]

/-- An isometry which commutes with one multiplication and anticommutes with the other one. -/
private theorem exists_apply_mul_eq {p q : ℍ[ℝ]} (hp : p * p = -1) (hpq : q * p = -(p * q))
    (hb : (p = b.i ∧ q = b.j) ∨ (p = b.j ∧ q = b.i)) (hL : ∀ v, ‖L v‖ = ‖v‖)
    (h1 : ∀ v, L (v * p) = L v * p) (h2 : ∀ v, L (v * q) = -(L v * q)) :
    ∃ a : ℍ[ℝ], ‖a‖ = 1 ∧ ∀ v, L v * p = a * v := by
  have h3 (v : ℍ[ℝ]) : L (v * p) * p = L v * p * p := by rw [h1]
  have h4 (v : ℍ[ℝ]) : L (v * q) * p = L v * p * q := by
    rw [h2, neg_mul, mul_assoc, hpq, mul_neg, neg_neg, mul_assoc]
  have h5 : ‖p‖ = 1 := by
    have h := congrArg norm hp
    rw [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg p]
  refine ⟨L 1 * p, by rw [norm_mul, hL, norm_one, h5, one_mul], fun v => ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hb
  · exact apply_eq_mul b (L := LinearMap.mulRight ℝ b.i ∘ₗ L) h3 h4 v
  · exact apply_eq_mul b (L := LinearMap.mulRight ℝ b.j ∘ₗ L) h4 h3 v

/-- Anticommuting quaternions of length one have the square `-1`. -/
private theorem mul_self_eq {a a' : ℍ[ℝ]} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (h : a * a' = -(a' * a)) :
    a * a = -1 := by
  have hs {a : ℍ[ℝ]} (ha : ‖a‖ = 1) : a * star a = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ha, mul_one,
      Quaternion.coe_one]
  have hc (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
    simp only [Quaternion.re_mul]
    ring
  have h0 : a.re = 0 := by
    have h1 : a.re = -a.re := by
      calc a.re = (a * a' * star a').re := by rw [mul_assoc, hs ha', mul_one]
        _ = -(star a' * a' * a).re := by rw [h, neg_mul, Quaternion.re_neg, hc, ← mul_assoc]
        _ = -a.re := by rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, hs ha', one_mul]
    linarith
  have h1 := hs ha
  rw [Quaternion.star_eq_neg.2 h0, mul_neg] at h1
  rw [← h1, neg_neg]

/-- **The common fixed vectors** are the real multiples of one vector. -/
theorem exists_fixed_iff (hL : ∀ v, ‖L v‖ = ‖v‖) (hL' : ∀ v, ‖L' v‖ = ‖v‖)
    (h1 : ∀ v, L (v * b.i) = L v * b.i) (h2 : ∀ v, L (v * b.j) = -(L v * b.j))
    (h1' : ∀ v, L' (v * b.i) = -(L' v * b.i)) (h2' : ∀ v, L' (v * b.j) = L' v * b.j)
    (hc : ∀ v, L (L' v) = L' (L v)) :
    ∃ c, ‖c‖ = 1 ∧ ∀ v, (L v = v ∧ L' v = v) ↔ ∃ r : ℝ, v = r • c := by
  have hi : b.i * b.i = -1 := by simp [b.i_mul_i]
  have hj : b.j * b.j = -1 := by simp [b.j_mul_j]
  have hji : b.j * b.i = -(b.i * b.j) := by simp [b.j_mul_i, b.i_mul_j]
  obtain ⟨a, ha, h⟩ := exists_apply_mul_eq b hi hji (.inl ⟨rfl, rfl⟩) hL h1 h2
  obtain ⟨a', ha', h'⟩ := exists_apply_mul_eq b hj (by rw [hji, neg_neg]) (.inr ⟨rfl, rfl⟩) hL'
    h2' h1'
  have h3 (v : ℍ[ℝ]) : L v = -(a * v * b.i) := by rw [← h, mul_assoc, hi, mul_neg, mul_one, neg_neg]
  have h3' (v : ℍ[ℝ]) : L' v = -(a' * v * b.j) := by
    rw [← h', mul_assoc, hj, mul_neg, mul_one, neg_neg]
  have haa : a * a' = -(a' * a) := by
    have h5 : a * a' * (b.j * b.i) = a' * a * (b.i * b.j) := by
      have h6 := hc 1
      rw [h3, h3' 1, h3', h3 1] at h6
      simpa [mul_assoc] using h6
    have h6 : b.j * b.i * (b.i * b.j) = 1 := by
      rw [← mul_assoc, mul_assoc b.j, hi, mul_neg, mul_one, neg_mul, hj, neg_neg]
    have h7 : b.i * b.j * (b.i * b.j) = -1 := by rw [← h6, hji, neg_mul, neg_neg]
    calc a * a' = a * a' * (b.j * b.i) * (b.i * b.j) := by rw [mul_assoc _ (b.j * b.i), h6, mul_one]
      _ = -(a' * a) := by rw [h5, mul_assoc _ (b.i * b.j), h7, mul_neg, mul_one]
  have hsq {a : ℍ[ℝ]} {p : ℍ[ℝ]} (ha : a * a = -1) (hp : p * p = -1) (v : ℍ[ℝ]) :
      -(a * -(a * v * p) * p) = v := by
    rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, ← mul_assoc, ha, mul_assoc, hp]
    simp
  have h4 (v : ℍ[ℝ]) : L (L v) = v := by rw [h3 (L v), h3 v, hsq (mul_self_eq ha ha' haa) hi]
  have h4' (v : ℍ[ℝ]) : L' (L' v) = v := by
    rw [h3' (L' v), h3' v, hsq (mul_self_eq ha' ha (by rw [haa, neg_neg])) hj]
  have hi0 : b.i ≠ 0 := fun h => by simp [h] at hi
  have hj0 : b.j ≠ 0 := fun h => by simp [h] at hj
  obtain ⟨w, hw⟩ : ∃ v, v + L v + L' v + L (L' v) ≠ 0 := by
    by_contra! h6
    have e2 : 1 + L 1 - L' 1 - L (L' 1) = 0 := (mul_eq_zero.1 (Eq.trans (by
      simp only [h1, h1', map_neg]
      noncomm_ring) (h6 (1 * b.i)))).resolve_right hi0
    have e3 : 1 - L 1 + L' 1 - L (L' 1) = 0 := (mul_eq_zero.1 (Eq.trans (by
      simp only [h2, h2']
      noncomm_ring) (h6 (1 * b.j)))).resolve_right hj0
    have e4 : 1 - L 1 - L' 1 + L (L' 1) = 0 := (mul_eq_zero.1 (Eq.trans (by
      simp only [h1, h2, h1', h2', map_neg, neg_mul]
      noncomm_ring) (h6 (1 * b.i * b.j)))).resolve_right (mul_ne_zero hi0 hj0)
    have e5 : (4 : ℝ) • (1 : ℍ[ℝ]) = 0 := by
      linear_combination (norm := module) h6 1 + e2 + e3 + e4
    simp at e5
  set u := w + L w + L' w + L (L' w)
  have hu : L u = u := by
    simp only [u, map_add, h4]
    abel
  have hu' : L' u = u := by
    simp only [u, map_add, hc, h4']
    abel
  -- the other fixed vectors
  have key {a p v : ℍ[ℝ]} (hp : p * p = -1) (h7 : -(a * u * p) = u) (h8 : -(a * v * p) = v) :
      u⁻¹ * v * p = p * (u⁻¹ * v) := by
    have h9 {v : ℍ[ℝ]} (h : -(a * v * p) = v) : v * p = a * v := by
      rw [← h, neg_mul, mul_assoc _ p, hp, h]
      simp
    rw [mul_assoc, h9 h8, ← mul_assoc, ← mul_assoc, ← mul_inv_cancel_right₀ hw (u⁻¹ * a),
      mul_assoc u⁻¹, ← h9 h7, inv_mul_cancel_left₀ hw]
  refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm (𝕜 := ℝ) hw, fun v => ⟨fun ⟨h7, h8⟩ => ?_, ?_⟩⟩
  · obtain ⟨r, hr⟩ := exists_eq_smul_one b (key hi (by rw [← h3, hu]) (by rw [← h3, h7]))
      (key hj (by rw [← h3', hu']) (by rw [← h3', h8]))
    refine ⟨r * ‖u‖, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), mul_one]
    rw [← mul_one u, ← mul_smul_comm, ← hr, mul_inv_cancel_left₀ hw]
  · rintro ⟨r, rfl⟩
    simp only [map_smul, hu, hu', and_self]

end FurtherProofs.InstantonKnot
