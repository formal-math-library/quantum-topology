/-
Points of the convex hull of a set at infinity are near its chords.
-/
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Kleinian.Chords
import Canon.Lemmas.Kleinian.NearestPoint.Equivariance

/-!
# Hulls and chords

In the hyperboloid a chord of a set `J` of the sphere at infinity consists of the unit vectors
that are positive combinations of the null vectors of two points of `J`. A unit vector that is a
combination of four such null vectors with nonnegative coefficients pairs with a chord point at
most `3`, as one of the sixteen mutual pairings carries a sixteenth of the square. In particular
the geodesic segment between two chord points stays near the chords.

## Main results

* `Kleinian.exists_sheetVector_eq_add_of_mem_chords`: chord points in coordinates.
* `Kleinian.exists_mem_chords_sheetVector_eq`: conversely.
* `Kleinian.exists_mem_chords_cosh_dist_le`: combinations of four null vectors are near chords.
* `Kleinian.exists_sheetVector_eq_add_of_between`: the points of a segment in coordinates.
-/

noncomputable section

open Set Matrix
open scoped MatrixGroups
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_self_neg
  minkowskiPairing_add_left minkowskiPairing_add_right minkowskiPairing_sub_left
  minkowskiPairing_sub_right minkowskiPairing_smul_left minkowskiPairing_smul_right
  minkowskiPairing_sum_left minkowskiPairing_sum_right)
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace Kleinian

/-- The point of height `t` on the vertical axis in coordinates. -/
theorem sheetVector_axis {t : ℝ} (ht : 0 < t) :
    sheetVector (Hyperbolic.UpperHalfSpace.mk 0 t ht) =
      (1 / (2 * t)) • sphereNullVector (toIdealSphere ((0 : ℂ) : OnePoint ℂ)) +
        (t / 2) • sphereNullVector (toIdealSphere OnePoint.infty) := by
  rw [← toHyperboloid_eq_sheetVector, sphereNullVector_toIdealSphere_zero,
    sphereNullVector_toIdealSphere_infty]
  funext i
  fin_cases i <;> simp [toHyperboloid] <;> field_simp; all_goals ring_nf

/-- A matrix carries a null vector to a positive multiple of that of the image point. -/
theorem exists_lorentzMap_sphereNullVector (g : SL(2, ℂ)) (w : OnePoint ℂ) :
    ∃ κ : ℝ, 0 < κ ∧ lorentzMap (moebius g) (sphereNullVector (toIdealSphere w)) =
      κ • sphereNullVector (toIdealSphere (moebiusAtInfinity g w)) := by
  have h0 := lorentzMap_sphereNullVector_zero_pos (moebius g) (toIdealSphere w)
  refine ⟨_, h0, ?_⟩
  rw [toIdealSphere_moebiusAtInfinity, sphereNullVector_idealMap, smul_smul,
    mul_inv_cancel₀ h0.ne', one_smul]

/-- The vector of a chord point is a positive combination of two null vectors of the set. -/
theorem exists_sheetVector_eq_add_of_mem_chords {J : Set (OnePoint ℂ)}
    {p : Hyperbolic.UpperHalfSpace} (hp : p ∈ chords J) :
    ∃ x ∈ J, ∃ y ∈ J, ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      sheetVector p = α • sphereNullVector (toIdealSphere x) + β • sphereNullVector (toIdealSphere
          y) := by
  obtain ⟨g, t, ht, h0, h1, rfl⟩ := hp
  obtain ⟨κ, hκ, e0⟩ := exists_lorentzMap_sphereNullVector g ((0 : ℂ) : OnePoint ℂ)
  obtain ⟨ι, hι, e1⟩ := exists_lorentzMap_sphereNullVector g OnePoint.infty
  refine ⟨_, h0, _, h1, 1 / (2 * t) * κ, t / 2 * ι, by positivity, by positivity, ?_⟩
  show sheetVector (moebius g (Hyperbolic.UpperHalfSpace.mk 0 t ht)) = _
  rw [← lorentzMap_sheetVector, sheetVector_axis, map_add, map_smul, map_smul, e0, e1, smul_smul,
    smul_smul]
  rfl

/-- Every positive combination of the null vectors of two points of the set is a multiple of the
vector of a chord point. -/
theorem exists_mem_chords_sheetVector_eq {J : Set (OnePoint ℂ)} {x y : OnePoint ℂ} (hx : x ∈ J)
    (hy : y ∈ J) (hxy : x ≠ y) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ q ∈ chords J, ∃ s : ℝ, 0 < s ∧ sheetVector q =
      s • (α • sphereNullVector (toIdealSphere x) + β • sphereNullVector (toIdealSphere y)) := by
  induction x using OnePoint.rec generalizing y α β with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hxy
    | coe w =>
      obtain ⟨g, hg1, hg0⟩ := exists_moebiusAtInfinity_eq hxy
      rw [moebiusAtInfinity] at hg0 hg1
      obtain ⟨κ, hκ, e0⟩ := exists_lorentzMap_sphereNullVector g ((0 : ℂ) : OnePoint ℂ)
      obtain ⟨ι, hι, e1⟩ := exists_lorentzMap_sphereNullVector g OnePoint.infty
      set t := Real.sqrt (κ * α / (ι * β))
      have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
      have ht2 : t ^ 2 = κ * α / (ι * β) := Real.sq_sqrt (by positivity)
      refine ⟨moebius g (Hyperbolic.UpperHalfSpace.mk 0 t ht),
        ⟨g, t, ht, hg0.symm ▸ hy, hg1.symm ▸ hx, rfl⟩, κ / (2 * t * β), by positivity, ?_⟩
      rw [← lorentzMap_sheetVector, sheetVector_axis, map_add, map_smul, map_smul, e0, e1,
        smul_smul, smul_smul, moebiusAtInfinity, moebiusAtInfinity, hg0, hg1, smul_add, smul_smul,
        smul_smul, add_comm]
      have e2 : κ / (2 * t * β) * α = t / 2 * ι := by
        rw [eq_div_iff (by positivity)] at ht2
        field_simp
        linear_combination -ht2
      have e3 : κ / (2 * t * β) * β = 1 / (2 * t) * κ := by field_simp
      rw [e2, e3]
  | coe z =>
    obtain ⟨g, hg1, hg0⟩ := exists_moebiusAtInfinity_eq hxy.symm
    rw [moebiusAtInfinity] at hg0 hg1
    obtain ⟨κ, hκ, e0⟩ := exists_lorentzMap_sphereNullVector g ((0 : ℂ) : OnePoint ℂ)
    obtain ⟨ι, hι, e1⟩ := exists_lorentzMap_sphereNullVector g OnePoint.infty
    set t := Real.sqrt (κ * β / (ι * α))
    have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t ^ 2 = κ * β / (ι * α) := Real.sq_sqrt (by positivity)
    refine ⟨moebius g (Hyperbolic.UpperHalfSpace.mk 0 t ht),
      ⟨g, t, ht, hg0.symm ▸ hx, hg1.symm ▸ hy, rfl⟩, κ / (2 * t * α), by positivity, ?_⟩
    rw [← lorentzMap_sheetVector, sheetVector_axis, map_add, map_smul, map_smul, e0, e1,
      smul_smul, smul_smul, moebiusAtInfinity, moebiusAtInfinity, hg0, hg1, smul_add, smul_smul,
      smul_smul]
    have e2 : κ / (2 * t * α) * β = t / 2 * ι := by
      rw [eq_div_iff (by positivity)] at ht2
      field_simp
      linear_combination -ht2
    have e3 : κ / (2 * t * α) * α = 1 / (2 * t) * κ := by field_simp
    rw [e2, e3]

/-- A point whose vector is a nonnegative combination of four null vectors of the set has a chord
point with pairing at most three. -/
theorem exists_mem_chords_cosh_dist_le {J : Set (OnePoint ℂ)} {p : Hyperbolic.UpperHalfSpace}
    {w : Fin 4 → OnePoint ℂ} (hw : ∀ k, w k ∈ J) {c : Fin 4 → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hp : sheetVector p = ∑ k, c k • sphereNullVector (toIdealSphere (w k))) :
    ∃ q ∈ chords J, Real.cosh (dist p q) ≤ 3 := by
  set ν := fun k => sphereNullVector (toIdealSphere (w k))
  have hν : ∀ k, minkowskiPairing (ν k) (ν k) = 0 := fun k => by
    simpa [lorentz_eq_neg_minkowskiPairing] using lorentz_sphereNullVector_self (toIdealSphere (w
        k))
  have hnn : ∀ i j, 0 ≤ c i * (c j * minkowskiPairing (ν i) (ν j)) := fun i j =>
    mul_nonneg (hc i) (mul_nonneg (hc j) (minkowskiPairing_nonneg (hν i).ge
      (by simp [ν, sphereNullVector]) (hν j).ge (by simp [ν, sphereNullVector])))
  have hsum : ∑ i, ∑ j, c i * (c j * minkowskiPairing (ν i) (ν j)) = 1 := by
    rw [← sheetVector_self p, hp, minkowskiPairing_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [minkowskiPairing_sum_right]
    exact Finset.sum_congr rfl fun j _ => by
      rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right]
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun _ : Fin 4 => (1 / 4 : ℝ)) Finset.univ_nonempty (by rw [hsum]; norm_num)
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun _ : Fin 4 => (1 / 16 : ℝ)) Finset.univ_nonempty (le_trans (by norm_num) hi)
  have hne : w i ≠ w j := fun e => by
    rw [show ν i = ν j by simp only [ν, e], hν, mul_zero, mul_zero] at hj
    norm_num at hj
  have hci : 0 < c i := (hc i).lt_of_ne fun e => by rw [← e] at hj; norm_num at hj
  have hcj : 0 < c j := (hc j).lt_of_ne fun e => by rw [← e] at hj; norm_num at hj
  obtain ⟨q, hq, s, hs, hqs⟩ := exists_mem_chords_sheetVector_eq (hw i) (hw j) hne hci hcj
  refine ⟨q, hq, ?_⟩
  have h1 := sheetVector_self q
  rw [hqs] at h1
  simp only [minkowskiPairing_smul_left, minkowskiPairing_smul_right, minkowskiPairing_add_left,
    minkowskiPairing_add_right] at h1
  rw [show sphereNullVector (toIdealSphere (w i)) = ν i from rfl,
    show sphereNullVector (toIdealSphere (w j)) = ν j from rfl, hν, hν,
    minkowskiPairing_comm (ν j) (ν i)] at h1
  have hs8 : s ^ 2 ≤ 8 := by nlinarith [mul_le_mul_of_nonneg_left hj (sq_nonneg s)]
  have hs3 : s ≤ 3 := by nlinarith
  -- pairing with two of the terms is at most pairing with all of them
  have hle : minkowskiPairing (sheetVector p) (c i • ν i + c j • ν j) ≤ 1 := by
    calc minkowskiPairing (sheetVector p) (c i • ν i + c j • ν j)
        = ∑ k ∈ ({i, j} : Finset (Fin 4)), minkowskiPairing (sheetVector p) (c k • ν k) := by
          rw [Finset.sum_pair (fun e => hne (congrArg w e)), minkowskiPairing_add_right]
      _ ≤ ∑ k, minkowskiPairing (sheetVector p) (c k • ν k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by
            rw [minkowskiPairing_smul_right]
            exact mul_nonneg (hc k) (minkowskiPairing_nonneg
              ((sheetVector_self p).symm ▸ zero_le_one) (sheetVector_zero_pos p).le (hν k).ge
              (by simp [ν, sphereNullVector]))
      _ = 1 := by rw [← minkowskiPairing_sum_right, ← hp, sheetVector_self]
  rw [cosh_dist_eq_pairing, hqs, minkowskiPairing_smul_right]
  calc s * _ ≤ s * 1 := mul_le_mul_of_nonneg_left hle hs.le
    _ ≤ 3 := by rwa [mul_one]

/-- A point between two others is a nonnegative combination of them in coordinates. -/
theorem exists_sheetVector_eq_add_of_between {X Y p : Hyperbolic.UpperHalfSpace}
    (h : dist X p + dist p Y = dist X Y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ sheetVector p = a • sheetVector X + b • sheetVector Y := by
  rcases eq_or_ne X Y with rfl | hXY
  · have hXp : X = p := by
      refine dist_le_zero.1 ?_
      rw [dist_self] at h
      linarith [dist_nonneg (x := p) (y := X)]
    exact ⟨1, 0, zero_le_one, le_rfl, by simp [hXp]⟩
  set a := dist X p
  set b := dist p Y
  have hd : 0 < Real.sinh (a + b) := by
    rw [h]
    exact Real.sinh_pos_iff.2 (dist_pos.2 hXY)
  refine ⟨Real.sinh b / Real.sinh (a + b), Real.sinh a / Real.sinh (a + b),
    div_nonneg (Real.sinh_nonneg_iff.2 dist_nonneg) hd.le,
    div_nonneg (Real.sinh_nonneg_iff.2 dist_nonneg) hd.le, ?_⟩
  by_contra hne
  have hpX : minkowskiPairing (sheetVector p) (sheetVector X) = Real.cosh a := by
    rw [minkowskiPairing_comm, ← cosh_dist_eq_pairing]
  have hpY : minkowskiPairing (sheetVector p) (sheetVector Y) = Real.cosh b :=
    (cosh_dist_eq_pairing _ _).symm
  have hXY' : minkowskiPairing (sheetVector X) (sheetVector Y) = Real.cosh (a + b) := by
    rw [← cosh_dist_eq_pairing, h]
  set A := Real.sinh b / Real.sinh (a + b)
  set B := Real.sinh a / Real.sinh (a + b)
  set u := sheetVector p - (A • sheetVector X + B • sheetVector Y)
  have hu : u ≠ 0 := sub_ne_zero.2 hne
  have hA : Real.sinh (a + b) * A = Real.sinh b := mul_div_cancel₀ _ hd.ne'
  have hB : Real.sinh (a + b) * B = Real.sinh a := mul_div_cancel₀ _ hd.ne'
  have hup : minkowskiPairing u (sheetVector p) = 0 := by
    refine mul_left_cancel₀ hd.ne' ?_
    simp only [u, minkowskiPairing_sub_left, minkowskiPairing_add_left, minkowskiPairing_smul_left,
      minkowskiPairing_comm (sheetVector X) (sheetVector p),
      minkowskiPairing_comm (sheetVector Y) (sheetVector p), sheetVector_self, hpX, hpY]
    linear_combination (-Real.cosh a) * hA + (-Real.cosh b) * hB + Real.sinh_add a b
  have huX : minkowskiPairing u (sheetVector X) = 0 := by
    refine mul_left_cancel₀ hd.ne' ?_
    simp only [u, minkowskiPairing_sub_left, minkowskiPairing_add_left, minkowskiPairing_smul_left,
      minkowskiPairing_comm (sheetVector Y) (sheetVector X), sheetVector_self, hpX, hXY']
    linear_combination (-1 : ℝ) * hA + (-Real.cosh (a + b)) * hB +
      Real.cosh a * Real.sinh_add a b + (-Real.sinh a) * Real.cosh_add a b +
      Real.sinh b * Real.cosh_sq_sub_sinh_sq a
  have huY : minkowskiPairing u (sheetVector Y) = 0 := by
    refine mul_left_cancel₀ hd.ne' ?_
    simp only [u, minkowskiPairing_sub_left, minkowskiPairing_add_left, minkowskiPairing_smul_left,
      sheetVector_self, hpY, hXY']
    linear_combination (-Real.cosh (a + b)) * hA + (-1 : ℝ) * hB +
      Real.cosh b * Real.sinh_add a b + (-Real.sinh b) * Real.cosh_add a b +
      Real.sinh a * Real.cosh_sq_sub_sinh_sq b
  have huu : minkowskiPairing u u = 0 := by
    conv_lhs => arg 2; simp only [u]
    simp only [minkowskiPairing_sub_right, minkowskiPairing_add_right, minkowskiPairing_smul_right,
      hup, huX, huY]
    ring
  exact (minkowskiPairing_self_neg hu ((sheetVector_self p).symm ▸ one_pos) hup).ne huu

end Kleinian
