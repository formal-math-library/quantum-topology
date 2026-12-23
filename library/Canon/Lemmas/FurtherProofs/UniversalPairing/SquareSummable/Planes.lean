/-
Circles of planes of hyperbolic space: centres, radii and the order of tangent triples.
-/
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Circles at infinity

A plane of hyperbolic space with positive first coefficient stands over a disc of the plane.  Planes
of product at most `-1` have disjoint discs.  Three mutually tangent planes and a plane orthogonal
to them span the space; the sign of their determinant orders the three.  It is kept by isometries
that keep the orientation, changes across a common edge, and is the sign of the triangle of the
three centres.

## Main definitions

* `UniversalPairing.centre`: the centre of the circle of a plane.
* `UniversalPairing.spanDet`: the determinant of the vectors of four planes.

## Main results

* `UniversalPairing.summable_radius_sq`: the radii of disjoint discs are square summable.
* `UniversalPairing.inner_eq_neg_one`: planes with two disjoint orthogonal planes are tangent.
* `UniversalPairing.spanDet_mul_pos`: the flip rule.
* `UniversalPairing.mul_area_centre_pos`: the triangle of the centres.
-/

open Complex ComplexConjugate MeasureTheory Matrix
open scoped OnePoint

noncomputable section

namespace UniversalPairing

open Hyperbolic UpperHalfSpace

/-- The centre of the circle of a plane. -/
def centre (u : Wall) : ℂ := -(u.b / u.a)

variable {u v a b c d : Wall}

/-- The distance of two centres. -/
theorem dist_centre_sq (hu : u.a ≠ 0) (hv : v.a ≠ 0) : dist (centre u) (centre v) ^ 2 =
    u.a⁻¹ ^ 2 + v.a⁻¹ ^ 2 - 2 * (u.a⁻¹ * v.a⁻¹) * u.inner v := by
  have h1 := u.normal
  have h2 := v.normal
  rw [Complex.dist_eq, ← normSq_eq_norm_sq]
  simp only [centre, Wall.inner, normSq_apply, mul_re, sub_re, sub_im, conj_re, conj_im, neg_re,
    neg_im, div_ofReal_re, div_ofReal_im] at h1 h2 ⊢
  field_simp
  linear_combination v.a ^ 2 * h1 + u.a ^ 2 * h2

/-- Discs of planes of product at most `-1` are disjoint. -/
theorem disjoint_ball (hu : 0 < u.a) (hv : 0 < v.a) (h : u.inner v ≤ -1) :
    Disjoint (Metric.ball (centre u) u.a⁻¹) (Metric.ball (centre v) v.a⁻¹) := by
  refine Metric.ball_disjoint_ball (abs_le_of_sq_le_sq' ?_ dist_nonneg).2
  rw [dist_centre_sq hu.ne' hv.ne']
  nlinarith [mul_pos (inv_pos.2 hu) (inv_pos.2 hv)]

/-- If `∞` lies in the cap of a plane, the discs of disjoint planes lie in the complement. -/
theorem ball_subset_ball {o : UpperHalfSpace} (hu : u.a < 0) (h : u.inner v ≤ -1)
    (ho : 0 < u.value o + v.value o) :
    0 < v.a ∧ Metric.ball (centre v) v.a⁻¹ ⊆ Metric.ball (centre u) (-u.a⁻¹) := by
  have h0 := Wall.idealValue_add_nonneg h ho ∞
  rw [Wall.idealValue_infty, Wall.idealValue_infty] at h0
  have hv : 0 < v.a := by linarith
  have hle : v.a⁻¹ ≤ -u.a⁻¹ := by
    rw [← inv_neg]
    exact inv_anti₀ (neg_pos.2 hu) (by linarith)
  refine ⟨hv, Metric.ball_subset_ball' (le_sub_iff_add_le'.1 ?_)⟩
  refine (abs_le_of_sq_le_sq' ?_ (sub_nonneg.2 hle)).2
  rw [dist_comm, dist_centre_sq hu.ne hv.ne']
  nlinarith [mul_pos (inv_pos.2 hv) (neg_pos.2 (inv_lt_zero.2 hu))]

/-- **The radii of disjoint discs are square summable** if `∞` lies in a further one. -/
theorem summable_radius_sq {ι : Type*} {w : ι → Wall} (hu : u.a < 0)
    (hw : ∀ i j, i ≠ j → (w i).inner (w j) ≤ -1) (huw : ∀ i, u.inner (w i) ≤ -1)
    {o : UpperHalfSpace} (ho : ∀ i, 0 < u.value o + (w i).value o) :
    Summable fun i => (w i).a⁻¹ ^ 2 := by
  have hpos := fun i => ball_subset_ball hu (huw i) (ho i)
  refine summable_of_sum_le (c := (-u.a⁻¹) ^ 2) (fun _ => sq_nonneg _) fun s => ?_
  have h1 : volume (⋃ i ∈ s, Metric.ball (centre (w i)) (w i).a⁻¹) ≤
      volume (Metric.ball (centre u) (-u.a⁻¹)) :=
    measure_mono (Set.iUnion₂_subset fun i _ => (hpos i).2)
  rw [measure_biUnion_finset (fun i _ j _ hij => disjoint_ball (hpos i).1 (hpos j).1 (hw i j hij))
    fun _ _ => measurableSet_ball] at h1
  simp only [Complex.volume_ball, ← Finset.sum_mul] at h1
  have h2 := (ENNReal.mul_le_mul_iff_left (ENNReal.coe_ne_zero.2 NNReal.pi_ne_zero)
    ENNReal.coe_ne_top).1 h1
  simp only [← ENNReal.ofReal_pow (inv_pos.2 (hpos _).1).le,
    ← ENNReal.ofReal_pow (neg_pos.2 (inv_lt_zero.2 hu)).le] at h2
  rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h2

/-- The planes orthogonal to two disjoint planes that are not tangent have a common point. -/
theorem exists_value_eq_zero (h : a.inner b < -1) :
    ∃ p, ∀ u : Wall, u.inner a = 0 → u.inner b = 0 → u.value p = 0 := by
  set m := a.normalVector + b.normalVector with hm
  have hmm : lorentz m m = 2 + 2 * a.inner b := by
    rw [hm, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Wall.lorentz_normalVector_self, Wall.lorentz_normalVector_self, ← Wall.inner_eq_lorentz,
      ← Wall.inner_eq_lorentz, Wall.inner_comm b a]
    ring
  have hneg : lorentz m m < 0 := by linarith
  have hs : 0 < √(-lorentz m m) := Real.sqrt_pos.2 (neg_pos.2 hneg)
  have hm0 : m 0 ≠ 0 := fun h0 => by
    rw [lorentz_apply, h0] at hneg
    nlinarith [sq_nonneg (m 1), sq_nonneg (m 2), sq_nonneg (m 3)]
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, c ^ 2 = (-lorentz m m)⁻¹ ∧ 0 < c * m 0 := by
    have h2 : (√(-lorentz m m))⁻¹ ^ 2 = (-lorentz m m)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (neg_pos.2 hneg).le]
    rcases hm0.lt_or_gt with h0 | h0
    · exact ⟨-(√(-lorentz m m))⁻¹, by rw [neg_sq, h2],
        mul_pos_of_neg_of_neg (neg_lt_zero.2 (inv_pos.2 hs)) h0⟩
    · exact ⟨_, h2, mul_pos (inv_pos.2 hs) h0⟩
  obtain ⟨p, hp⟩ := exists_toHyperboloid_eq (X := c • m) (by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hc,
      inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]) hc0
  refine ⟨p, fun u ha hb => ?_⟩
  rw [Wall.value_eq_lorentz, hp, map_smul, hm, map_add, ← Wall.inner_eq_lorentz,
    ← Wall.inner_eq_lorentz, ha, hb, add_zero, smul_zero, mul_zero]

/-- **Tangency**: two disjoint planes that have two orthogonal planes in common, disjoint from each
other, are tangent. -/
theorem inner_eq_neg_one {o : UpperHalfSpace} (hab : a.inner b ≤ -1) (huv : u.inner v ≤ -1)
    (ho : 0 < u.value o + v.value o) (hua : u.inner a = 0) (hub : u.inner b = 0)
    (hva : v.inner a = 0) (hvb : v.inner b = 0) : a.inner b = -1 := by
  refine hab.antisymm (not_lt.1 fun h => ?_)
  obtain ⟨p, hp⟩ := exists_value_eq_zero h
  have := Wall.value_add_pos p huv ho
  rw [hp u hua hub, hp v hva hvb, add_zero] at this
  exact this.false

/-- The determinant of the vectors of four planes. -/
def spanDet (u a b c : Wall) : ℝ :=
  (Pi.basisFun ℝ (Fin 4)).det ![u.normalVector, a.normalVector, b.normalVector, c.normalVector]

/-- The product of two determinants of vectors is minus that of their Lorentz products. -/
theorem det_mul_det (A B : Fin 4 → Fin 4 → ℝ) :
    (Pi.basisFun ℝ (Fin 4)).det A * (Pi.basisFun ℝ (Fin 4)).det B =
      -Matrix.det (Matrix.of fun i j => lorentz (A i) (B j)) := by
  have h : (Matrix.of fun i j => lorentz (A i) (B j)) =
      Matrix.of A * diagonal ![-1, 1, 1, 1] * (Matrix.of B)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_four, lorentz_apply]
  rw [h, det_mul, det_mul, det_transpose, det_diagonal, Fin.prod_univ_four,
    Pi.basisFun_det_apply, Pi.basisFun_det_apply]
  simp

/-- The determinant does not change when the last three planes are rotated. -/
theorem spanDet_rotate (u a b c : Wall) : spanDet u b c a = spanDet u a b c := by
  simp only [spanDet, Pi.basisFun_det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The determinant changes its sign when two planes are exchanged. -/
theorem spanDet_swap (u a b c : Wall) : spanDet u b a c = -spanDet u a b c := by
  simp only [spanDet, Pi.basisFun_det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- An isometry that keeps the orientation keeps the sign of the determinant. -/
theorem spanDet_pos_iff {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ orientationPreserving)
    {u' a' b' c' : Wall} (hu : ∀ p, u'.value (g p) = u.value p)
    (ha : ∀ p, a'.value (g p) = a.value p) (hb : ∀ p, b'.value (g p) = b.value p)
    (hc : ∀ p, c'.value (g p) = c.value p) : 0 < spanDet u' a' b' c' ↔ 0 < spanDet u a b c := by
  have h : spanDet u' a' b' c' = LinearMap.det (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
      spanDet u a b c := by
    rw [spanDet, spanDet, ← Module.Basis.det_comp]
    congr 1
    funext i
    fin_cases i <;> simp [Wall.normalVector_eq_lorentzMap hu, Wall.normalVector_eq_lorentzMap ha,
      Wall.normalVector_eq_lorentzMap hb, Wall.normalVector_eq_lorentzMap hc]
  rw [h, mul_pos_iff_of_pos_left (det_lorentzMap_pos hg)]

/-- A point of the sphere can be moved to `∞`.  The first coefficients of the moved planes are
positive multiples of the values of the planes at the point. -/
theorem exists_a_eq (w : OnePoint ℂ) : ∃ g ∈ orientationPreserving, ∃ t : ℝ, 0 < t ∧
    ∀ u v : Wall, (∀ p, v.value (g p) = u.value p) → v.a = t * u.idealValue w := by
  obtain ⟨A, hA⟩ : ∃ A : SpecialLinearGroup (Fin 2) ℂ, moebiusAtInfinity A w = ∞ := by
    induction w using OnePoint.rec with
    | infty => exact ⟨1, by simp [moebiusAtInfinity]⟩
    | coe z =>
      exact ⟨⟨!![0, -1; 1, -z], by simp⟩,
        OnePoint.smul_some_eq_ite.trans (if_pos (by simp [SpecialLinearGroup.toGL]))⟩
  obtain ⟨t, ht, h⟩ := exists_nullLift_sphereMap (moebius A) w
  rw [sphereMap_moebius, hA] at h
  refine ⟨moebius A, ⟨A, rfl⟩, t⁻¹, inv_pos.2 ht, fun u v hv => ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ ht.ne', ← Wall.idealValue_infty, Wall.idealValue_eq_lorentz,
    u.idealValue_eq_lorentz, ← lorentz_lorentzMap (moebius A) u.normalVector, h, map_smul,
    smul_eq_mul, ← Wall.normalVector_eq_lorentzMap hv]
  ring

/-- **The flip rule**: on the two sides of a common edge the triangles have opposite orders. -/
theorem spanDet_mul_pos (hab : a.inner b = -1) (hac : a.inner c < 0) (hbc : b.inner c < 0)
    (had : a.inner d < 0) (hbd : b.inner d < 0) (hua : u.inner a = 0) (hub : u.inner b = 0)
    (hva : v.inner a = 0) (hvb : v.inner b = 0) (huv : u.inner v < 0) :
    0 < spanDet u a b c * spanDet v b a d := by
  have h : Matrix.of (fun i j => lorentz
      ((![u.normalVector, a.normalVector, b.normalVector, c.normalVector] :
        Fin 4 → Fin 4 → ℝ) i)
      ((![v.normalVector, b.normalVector, a.normalVector, d.normalVector] :
        Fin 4 → Fin 4 → ℝ) j)) = !![u.inner v, 0, 0, u.inner d; 0, -1, 1, a.inner d;
        0, 1, -1, b.inner d; c.inner v, b.inner c, a.inner c, c.inner d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← Wall.inner_eq_lorentz, Wall.inner_self, hab, hua, hub,
      hva, hvb, Wall.inner_comm _ v, Wall.inner_comm b a, Wall.inner_comm c b, Wall.inner_comm c a]
  rw [spanDet, spanDet, det_mul_det, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  nlinarith [mul_pos (neg_pos.2 huv) (mul_pos (add_pos (neg_pos.2 hac) (neg_pos.2 hbc))
    (add_pos (neg_pos.2 had) (neg_pos.2 hbd)))]

/-- A null vector with negative product with a point points to the future. -/
theorem zero_pos_of_lorentz_neg {n : Fin 4 → ℝ} {o : UpperHalfSpace} (hn : lorentz n n = 0)
    (ho : lorentz n (toHyperboloid o) < 0) : 0 < n 0 := by
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h | h
  · have := lorentz_toHyperboloid_neg (x := o) (u := -n) (by simpa using hn) (by simpa using h)
    rw [map_neg] at this
    simp only [lorentz_apply] at this ho
    linarith
  · rw [lorentz_apply, h] at hn ho
    rw [show n 1 = 0 by nlinarith [sq_nonneg (n 2), sq_nonneg (n 3)],
      show n 2 = 0 by nlinarith [sq_nonneg (n 1), sq_nonneg (n 3)],
      show n 3 = 0 by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]] at ho
    simp at ho

section Triple

variable (hab : a.inner b = -1) (hbc : b.inner c = -1) (hca : c.inner a = -1)
  (hua : u.inner a = 0) (hub : u.inner b = 0) (huc : u.inner c = 0)
include hab hbc hca hua hub huc

/-- The determinant of three mutually tangent planes with any vector. -/
theorem det_mul_spanDet (x : Fin 4 → ℝ) :
    (Pi.basisFun ℝ (Fin 4)).det ![x, a.normalVector, b.normalVector, c.normalVector] *
      spanDet u a b c = 4 * lorentz x u.normalVector := by
  have h : Matrix.of (fun i j => lorentz
      ((![x, a.normalVector, b.normalVector, c.normalVector] : Fin 4 → Fin 4 → ℝ) i)
      ((![u.normalVector, a.normalVector, b.normalVector, c.normalVector] :
        Fin 4 → Fin 4 → ℝ) j)) = !![lorentz x u.normalVector, lorentz x a.normalVector,
        lorentz x b.normalVector, lorentz x c.normalVector; 0, 1, -1, -1; 0, -1, 1, -1;
        0, -1, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← Wall.inner_eq_lorentz, Wall.inner_self, hab, hbc, hca,
      hua, hub, huc, Wall.inner_comm _ u, Wall.inner_comm b a, Wall.inner_comm c b,
      Wall.inner_comm a c]
  rw [spanDet, det_mul_det, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Three mutually tangent planes and a plane orthogonal to them are independent. -/
theorem spanDet_ne_zero : spanDet u a b c ≠ 0 := fun h0 => by
  have h := det_mul_spanDet hab hbc hca hua hub huc u.normalVector
  rw [h0, mul_zero, Wall.lorentz_normalVector_self] at h
  norm_num at h

/-- There is a point of the sphere in the disc of the orthogonal plane and outside the discs of the
three planes. -/
theorem exists_idealValue {o : UpperHalfSpace} (hu : 0 < u.value o) (ha : 0 < a.value o)
    (hb : 0 < b.value o) (hc : 0 < c.value o) : ∃ w, u.idealValue w < 0 ∧ 0 < a.idealValue w ∧
      0 < b.idealValue w ∧ 0 < c.idealValue w := by
  set n := -(a.normalVector + b.normalVector + c.normalVector) - √3 • u.normalVector with hn
  have key : ∀ v : Wall, lorentz v.normalVector n =
      -(v.inner a + v.inner b + v.inner c) - √3 * v.inner u := fun v => by
    rw [hn, map_sub, map_neg, map_add, map_add, map_smul, smul_eq_mul]
    simp only [Wall.inner_eq_lorentz]
  have hsum : ∀ x, lorentz n x = -(lorentz a.normalVector x + lorentz b.normalVector x +
      lorentz c.normalVector x) - √3 * lorentz u.normalVector x := fun x => by
    simp only [hn, map_sub, map_neg, map_add, map_smul, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hka : lorentz a.normalVector n = 1 := by
    rw [key, Wall.inner_self, hab, Wall.inner_comm a c, hca, Wall.inner_comm a u, hua]
    ring
  have hkb : lorentz b.normalVector n = 1 := by
    rw [key, Wall.inner_self, hbc, Wall.inner_comm b a, hab, Wall.inner_comm b u, hub]
    ring
  have hkc : lorentz c.normalVector n = 1 := by
    rw [key, Wall.inner_self, hca, Wall.inner_comm c b, hbc, Wall.inner_comm c u, huc]
    ring
  have hku : lorentz u.normalVector n = -√3 := by
    rw [key, Wall.inner_self, hua, hub, huc]
    ring
  have hnn : lorentz n n = 0 := by
    rw [hsum, hka, hkb, hkc, hku]
    linear_combination h3
  have hno : lorentz n (toHyperboloid o) < 0 := by
    rw [Wall.value_eq_lorentz] at hu ha hb hc
    rw [hsum]
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  obtain ⟨t, ht, h⟩ := exists_smul_nullLift hnn (zero_pos_of_lorentz_neg hnn hno)
  have hv : ∀ v : Wall, t * v.idealValue (nullPoint n) = 2 * lorentz v.normalVector n := fun v => by
    conv_rhs => rw [h, map_smul, smul_eq_mul]
    rw [Wall.idealValue_eq_lorentz]
    ring
  refine ⟨nullPoint n, neg_of_mul_neg_right ?_ ht.le, pos_of_mul_pos_right ?_ ht.le,
    pos_of_mul_pos_right ?_ ht.le, pos_of_mul_pos_right ?_ ht.le⟩ <;> rw [hv]
  · rw [hku]
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  all_goals simp only [hka, hkb, hkc]; norm_num

/-- **The triangle of the centres** of three mutually tangent circles: its signed area and the first
coefficient of an orthogonal plane have the same sign if the determinant is positive. -/
theorem mul_area_centre_pos (hu : u.a ≠ 0) (ha : 0 < a.a) (hb : 0 < b.a) (hc : 0 < c.a)
    (h : 0 < spanDet u a b c) :
    0 < u.a * (((centre b).re - (centre a).re) * ((centre c).im - (centre a).im) -
      ((centre c).re - (centre a).re) * ((centre b).im - (centre a).im)) := by
  have h1 := det_mul_spanDet hab hbc hca hua hub huc (nullLift ∞)
  have h2 : lorentz (nullLift ∞) u.normalVector = u.a / 2 := by
    simp [lorentz_apply, Wall.normalVector]
    ring
  have h3 : (Pi.basisFun ℝ (Fin 4)).det
      ![nullLift ∞, a.normalVector, b.normalVector, c.normalVector] =
      (((centre b).re - (centre a).re) * ((centre c).im - (centre a).im) -
      ((centre c).re - (centre a).re) * ((centre b).im - (centre a).im)) *
        (a.a * b.a * c.a / 2) := by
    simp only [Pi.basisFun_det_apply]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Wall.normalVector, centre,
      div_ofReal_re, div_ofReal_im]
    field_simp
    ring
  rw [h2, h3, mul_assoc] at h1
  refine (pos_iff_pos_of_mul_pos ?_).2 (mul_pos (a := a.a * b.a * c.a / 2) (by positivity) h)
  rw [mul_assoc, h1, ← mul_assoc, mul_comm u.a 4, mul_assoc, ← mul_div_assoc]
  exact mul_pos (by norm_num) (half_pos (mul_self_pos.2 hu))

end Triple

end UniversalPairing
