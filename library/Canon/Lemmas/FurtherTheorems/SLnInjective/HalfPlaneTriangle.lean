/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.HalfPlaneMoebius
import Canon.Lemmas.Surface.Cut.SideFace

/-!
# The ideal triangle as a half-plane

An explicit bijection between the triangle without its vertices and the half-plane without two
points of its boundary line, smooth in both directions up to the boundary.  The vertex `0` goes
to infinity, the vertices `1` and `2` to the points `1` and `-1` of the line, and the middles of
the sides `0`, `1` and `2` to the points `2`, `0` and `-2`.

The triangle is taken in the coordinates adapted to the side `0`, `Surface.sideDomain 0`.

## Main definitions and statements

* `FurtherTheorems.SLnInjective.toHalf`, `FurtherTheorems.SLnInjective.ofHalf`: the two maps.
* `FurtherTheorems.SLnInjective.ofHalf_toHalf`, `FurtherTheorems.SLnInjective.toHalf_ofHalf`: they are
  inverse to each other.
* `FurtherTheorems.SLnInjective.exists_hasFDerivAt_toHalf`,
  `FurtherTheorems.SLnInjective.det_fderiv_ofHalf_pos`: they preserve the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The inverse square of the sum of the barycentric coordinates at the vertices `1` and `2`. -/
def invSq (v : EuclideanSpace ℝ (Fin 2)) : ℝ := ((v 0 - v 1) ^ 2)⁻¹

/-- The place along the line of the point of the half-plane. -/
def toLine (v : EuclideanSpace ℝ (Fin 2)) : ℝ := -(v 0 + v 1) * invSq v

/-- The map from the triangle to the half-plane. -/
def toHalf (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(invSq v - 1) * (invSq v - toLine v ^ 2), toLine v]

/-- The square root of the discriminant in the definition of `rootSq`. -/
def disc (p : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 - p 1 ^ 2) ^ 2 + 4 * p 0

/-- The larger root `R` of `(R - 1) (R - y²) = x`. -/
def rootSq (p : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 + p 1 ^ 2 + √(disc p)) / 2

/-- The map from the half-plane to the triangle. -/
def ofHalf (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(√(rootSq p) - p 1) / (2 * rootSq p), -(√(rootSq p) + p 1) / (2 * rootSq p)]

theorem toHalf_zero (v : EuclideanSpace ℝ (Fin 2)) :
    toHalf v 0 = (invSq v - 1) * (invSq v - toLine v ^ 2) := rfl

theorem toHalf_one (v : EuclideanSpace ℝ (Fin 2)) : toHalf v 1 = toLine v := rfl

theorem ofHalf_zero (p : EuclideanSpace ℝ (Fin 2)) :
    ofHalf p 0 = (√(rootSq p) - p 1) / (2 * rootSq p) := rfl

theorem ofHalf_one (p : EuclideanSpace ℝ (Fin 2)) :
    ofHalf p 1 = -(√(rootSq p) + p 1) / (2 * rootSq p) := rfl

/-- The adapted coordinates of the points of the triangle. -/
theorem mem_sideDomain_zero_iff {v : EuclideanSpace ℝ (Fin 2)} : v ∈ sideDomain 0 ↔
    (0 ≤ v 0 ∧ v 1 ≤ 0 ∧ v 0 - v 1 ≤ 1) ∧ 0 < v 0 - v 1 ∧ v 0 < 1 ∧ -1 < v 1 := by
  have e0 : sidePoint 0 v 0 = 1 - v 0 + v 1 := sidePoint_self 0 v
  have e1 : sidePoint 0 v 1 = -v 1 := sidePoint_add_one 0 v
  have e2 : sidePoint 0 v 2 = v 0 := sidePoint_add_two 0 v
  constructor
  · intro h
    have h0 := idealTriangle_nonneg h 0
    have h1 := idealTriangle_nonneg h 1
    have h2 := idealTriangle_nonneg h 2
    have k0 := idealTriangle_lt_one h 0
    have k1 := idealTriangle_lt_one h 1
    have k2 := idealTriangle_lt_one h 2
    rw [e0] at h0 k0
    rw [e1] at h1 k1
    rw [e2] at h2 k2
    exact ⟨⟨h2, by linarith, by linarith⟩, by linarith, k2, by linarith⟩
  · rintro ⟨⟨h0, h1, h2⟩, h3, h4, h5⟩
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i
      · exact e0 ▸ by linarith
      · exact e1 ▸ by linarith
      · exact e2 ▸ h0
    · rw [Fin.sum_univ_three, e0, e1, e2]
      ring
    · fin_cases i
      · exact ne_of_lt (e0 ▸ by linarith)
      · exact ne_of_lt (e1 ▸ by linarith)
      · exact ne_of_lt (e2 ▸ h4)

/-- On the triangle the square root of `invSq` is at least one and at least the place on the
line, and not both are equalities. -/
theorem invSq_spec {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sideDomain 0) :
    1 ≤ invSq v ∧ toLine v ^ 2 ≤ invSq v ∧ 1 + toLine v ^ 2 < 2 * invSq v := by
  obtain ⟨⟨h0, h1, h2⟩, h3, h4, h5⟩ := mem_sideDomain_zero_iff.1 hv
  have ha : 0 < (v 0 - v 1) ^ 2 := by positivity
  have hb : invSq v * (v 0 - v 1) ^ 2 = 1 := inv_mul_cancel₀ ha.ne'
  have hb0 : 0 < invSq v := inv_pos.2 ha
  have k1 : 1 ≤ invSq v := (one_le_inv₀ ha).2 (by nlinarith)
  have hd : (v 0 + v 1) ^ 2 ≤ (v 0 - v 1) ^ 2 := by nlinarith
  have hy : toLine v ^ 2 = (v 0 + v 1) ^ 2 * invSq v * invSq v := by
    rw [toLine]
    ring
  have k2 : toLine v ^ 2 ≤ invSq v := by
    rw [hy]
    have := mul_le_mul_of_nonneg_right hd hb0.le
    nlinarith
  refine ⟨k1, k2, ?_⟩
  by_contra hcon
  have e1 : invSq v = 1 := by linarith
  have e2 : toLine v ^ 2 = 1 := by linarith
  rw [e1, one_mul] at hb
  rw [hy, e1, mul_one, mul_one] at e2
  have h6 : v 0 * v 1 = 0 := by nlinarith
  have h7 : v 0 - v 1 = 1 := by nlinarith
  rcases mul_eq_zero.1 h6 with h | h
  · linarith
  · linarith

/-- The half-plane is the image of the triangle. -/
theorem toHalf_nonneg {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sideDomain 0) : 0 ≤ toHalf v 0 := by
  obtain ⟨h1, h2, -⟩ := invSq_spec hv
  exact mul_nonneg (by linarith) (by linarith)

/-- The map from the half-plane is a left inverse on the triangle. -/
theorem ofHalf_toHalf {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sideDomain 0) :
    ofHalf (toHalf v) = v := by
  obtain ⟨h1, h2, h3⟩ := invSq_spec hv
  have ha : 0 < v 0 - v 1 := (mem_sideDomain_zero_iff.1 hv).2.1
  have hdisc : disc (toHalf v) = (2 * invSq v - 1 - toLine v ^ 2) ^ 2 := by
    rw [disc, toHalf_zero, toHalf_one]
    ring
  have hR : rootSq (toHalf v) = invSq v := by
    rw [rootSq, hdisc, Real.sqrt_sq (by linarith), toHalf_one]
    ring
  have hr : √(invSq v) = (v 0 - v 1)⁻¹ := by
    rw [invSq, Real.sqrt_inv, Real.sqrt_sq ha.le]
  ext i
  fin_cases i
  · show ofHalf (toHalf v) 0 = v 0
    rw [ofHalf_zero, hR, hr, toHalf_one, toLine, invSq]
    field_simp
    ring
  · show ofHalf (toHalf v) 1 = v 1
    rw [ofHalf_one, hR, hr, toHalf_one, toLine, invSq]
    field_simp
    ring

/-- The larger root is at least one and at least the square of the place on the line, with strict
inequalities off the line. -/
theorem rootSq_spec {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    1 < rootSq p ∧ p 1 ^ 2 < rootSq p ∧ (rootSq p - 1) * (rootSq p - p 1 ^ 2) = p 0 := by
  have hd : 0 ≤ disc p := by
    unfold disc
    positivity
  have hs := Real.sq_sqrt hd
  have hlt : |1 - p 1 ^ 2| < √(disc p) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [sq_abs, disc]
    linarith
  obtain ⟨hl, hr⟩ := abs_lt.1 hlt
  refine ⟨by unfold rootSq; linarith, by unfold rootSq; linarith, ?_⟩
  unfold rootSq
  rw [disc] at hs ⊢
  linear_combination (1 / 4 : ℝ) * hs

/-- The map from the triangle is a left inverse on the open half-plane. -/
theorem toHalf_ofHalf {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) : toHalf (ofHalf p) = p := by
  obtain ⟨h1, h2, h3⟩ := rootSq_spec hp
  have hR : 0 < rootSq p := by linarith
  have hs : √(rootSq p) ^ 2 = rootSq p := Real.sq_sqrt hR.le
  have hs0 : 0 < √(rootSq p) := Real.sqrt_pos.2 hR
  have hb : invSq (ofHalf p) = rootSq p := by
    have e : (ofHalf p 0 - ofHalf p 1) = √(rootSq p) / rootSq p := by
      rw [ofHalf_zero, ofHalf_one]
      field_simp
      ring
    rw [invSq, e, div_pow, hs]
    field_simp
  have hy : toLine (ofHalf p) = p 1 := by
    rw [toLine, hb, ofHalf_zero, ofHalf_one]
    field_simp
    ring
  ext i
  fin_cases i
  · show toHalf (ofHalf p) 0 = p 0
    rw [toHalf_zero, hb, hy, h3]
  · exact hy

/-- The image of the open half-plane is the open triangle. -/
theorem ofHalf_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    ofHalf p ∈ IdealRealization.faceRegion := by
  obtain ⟨h1, h2, h3⟩ := rootSq_spec hp
  have hR : 0 < rootSq p := by linarith
  have hlt : |p 1| < √(rootSq p) := Real.lt_sqrt_of_sq_lt (by rwa [sq_abs])
  obtain ⟨hl, hr⟩ := abs_lt.1 hlt
  have hr1 : 1 < √(rootSq p) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs : √(rootSq p) ^ 2 = rootSq p := Real.sq_sqrt hR.le
  refine ⟨?_, ?_, ?_⟩
  · rw [ofHalf_zero]
    exact div_pos (by linarith) (by positivity)
  · rw [ofHalf_one]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  · rw [ofHalf_zero, ofHalf_one, div_sub_div_same, div_lt_one (by positivity)]
    nlinarith

/-- The open triangle goes to the open half-plane. -/
theorem toHalf_pos {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ IdealRealization.faceRegion) :
    0 < toHalf v 0 := by
  obtain ⟨h0, h1, h2⟩ := hv
  have ha : 0 < (v 0 - v 1) ^ 2 := by
    have : 0 < v 0 - v 1 := by linarith
    positivity
  have hb0 : 0 < invSq v := inv_pos.2 ha
  have hb : invSq v * (v 0 - v 1) ^ 2 = 1 := inv_mul_cancel₀ ha.ne'
  have k1 : 1 < invSq v := (one_lt_inv₀ ha).2 (by nlinarith)
  have hd : (v 0 + v 1) ^ 2 < (v 0 - v 1) ^ 2 := by nlinarith [mul_pos h0 (neg_pos.2 h1)]
  refine mul_pos (by linarith) ?_
  have := mul_lt_mul_of_pos_right hd hb0
  have hy : toLine v ^ 2 = (v 0 + v 1) ^ 2 * invSq v * invSq v := by
    rw [toLine]
    ring
  rw [hy]
  nlinarith

/-- The map from the triangle is smooth where the two coordinates differ. -/
theorem contDiffAt_toHalf {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 - v 1 ≠ 0) :
    ContDiffAt ℝ ∞ toHalf v := by
  have hb : ContDiffAt ℝ ∞ invSq v := by
    unfold invSq
    fun_prop (disch := exact pow_ne_zero 2 hv)
  have hy : ContDiffAt ℝ ∞ toLine v := by
    unfold toLine
    fun_prop
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (hb.sub contDiffAt_const).mul (hb.sub (hy.pow 2))
  · exact hy

/-- The map from the half-plane is smooth on the open half-plane. -/
theorem contDiffAt_ofHalf {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    ContDiffAt ℝ ∞ ofHalf p := by
  obtain ⟨h1, -, -⟩ := rootSq_spec hp
  have hd : disc p ≠ 0 := by
    unfold disc
    positivity
  have hR : ContDiffAt ℝ ∞ rootSq p := by
    have h : ContDiffAt ℝ ∞ disc p := by
      unfold disc
      fun_prop
    unfold rootSq
    fun_prop (disch := assumption)
  have hR0 : rootSq p ≠ 0 := by linarith
  have hs := hR.sqrt hR0
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · show ContDiffAt ℝ ∞ (fun q => (√(rootSq q) - q 1) / (2 * rootSq q)) p
    fun_prop (disch := positivity)
  · show ContDiffAt ℝ ∞ (fun q => -(√(rootSq q) + q 1) / (2 * rootSq q)) p
    fun_prop (disch := positivity)

open Skein.HalfPlaneBand in
/-- The map from the triangle has positive Jacobian determinant, the sides included. -/
theorem exists_hasFDerivAt_toHalf {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sideDomain 0) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), HasFDerivAt toHalf D v ∧
      0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨-, -, h3⟩ := invSq_spec hv
  have ha : 0 < v 0 - v 1 := (mem_sideDomain_zero_iff.1 hv).2.1
  have c0 := Surface.DiscTriangle.hasFDerivAt_coord v 0
  have c1 := Surface.DiscTriangle.hasFDerivAt_coord v 1
  obtain ⟨B', hb, hb0, hb1⟩ : ∃ B' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, HasFDerivAt invSq B' v ∧
      B' (EuclideanSpace.single 0 1) = -2 * ((v 0 - v 1)⁻¹) ^ 3 ∧
      B' (EuclideanSpace.single 1 1) = 2 * ((v 0 - v 1)⁻¹) ^ 3 := by
    refine ⟨_, (hasDerivAt_inv (pow_ne_zero 2 ha.ne')).comp_hasFDerivAt v ((c0.sub c1).pow 2),
      ?_, ?_⟩
    · simp
      field_simp
    · simp
      field_simp
  obtain ⟨Y', hy, hyv⟩ : ∃ Y' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, HasFDerivAt toLine Y' v ∧
      ∀ w, Y' w = -(v 0 + v 1) * B' w - invSq v * (w 0 + w 1) := by
    refine ⟨_, (c0.add c1).neg.mul hb, fun w => ?_⟩
    simp
    ring
  obtain ⟨X', hx, hxv⟩ : ∃ X' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => (invSq q - 1) * (invSq q - toLine q ^ 2)) X' v ∧
      ∀ w, X' w = (2 * invSq v - 1 - toLine v ^ 2) * B' w -
        2 * toLine v * (invSq v - 1) * Y' w := by
    refine ⟨_, (hb.sub_const 1).mul (hb.sub (hy.pow 2)), fun w => ?_⟩
    simp
    ring
  refine ⟨planeMap X' Y', hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_), ?_⟩
  · fin_cases i
    · exact hx.hasFDerivWithinAt
    · exact hy.hasFDerivWithinAt
  · rw [Skein.HalfPlaneMoebius.det_planeMap]
    have key : 0 < 4 * ((v 0 - v 1)⁻¹) ^ 5 * (2 * invSq v - 1 - toLine v ^ 2) :=
      mul_pos (by positivity) (by linarith)
    refine key.trans_eq ?_
    have hq : invSq v = ((v 0 - v 1)⁻¹) ^ 2 := (inv_pow _ _).symm
    rw [hxv, hxv, hyv, hyv, hb0, hb1, hq]
    generalize (v 0 - v 1)⁻¹ = c
    simp
    ring

/-- The map from the half-plane has positive Jacobian determinant. -/
theorem det_fderiv_ofHalf_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    0 < (fderiv ℝ ofHalf p).det := by
  have hmem : ofHalf p ∈ sideDomain 0 :=
    (IdealRealization.sidePoint_mem_of_faceRegion (ofHalf_mem hp)).1
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_toHalf hmem
  have h1 := hD.comp p ((contDiffAt_ofHalf hp).differentiableAt (by simp)).hasFDerivAt
  have hev : toHalf ∘ ofHalf =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hp] with q hq
    exact toHalf_ofHalf hq
  have h2 : D ∘L fderiv ℝ ofHalf p = ContinuousLinearMap.id ℝ _ :=
    h1.unique ((hasFDerivAt_id p).congr_of_eventuallyEq hev)
  have h3 : LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
      (fderiv ℝ ofHalf p).det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_comp]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) h2).trans
      LinearMap.det_id
  exact pos_of_mul_pos_right (h3 ▸ one_pos) hdet.le

end FurtherTheorems.SLnInjective
