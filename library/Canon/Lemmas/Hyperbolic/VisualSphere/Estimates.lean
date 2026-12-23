/-
Estimates for visual distances on the sphere at infinity of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.VisualSphere.Basic
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Estimates for visual distances

* `Hyperbolic.exists_pos_visualDist_bounds`: over a compact set of points all visual distances
  are comparable with the chord.
* `Hyperbolic.exists_le_visualDist_of_dist_le`: a point that sees a small ball of the sphere as a
  large one.
* `Hyperbolic.visualAntipode`: the other end of the geodesic through a point from a point at
  infinity; `Hyperbolic.exists_visualAntipode_eq`: every pair of distinct points occurs.
* `Hyperbolic.exists_notMem_of_visualDist_lt`: two sets that look small from one point do not
  cover the sphere.
* `Hyperbolic.ballPoint`: the projective model; `Hyperbolic.exists_subseq_tendsto_ballPoint` and
  `Hyperbolic.eventually_visualDist_lt`: near the point `ξ` at infinity everything away from `ξ`
  looks small.
* `Hyperbolic.isPreconnected_setOf_lt_dist`: the complement of a closed ball of the sphere is
  connected.
-/

open Real Metric Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The map to the hyperboloid is continuous. -/
theorem continuous_toHyperboloid : Continuous toHyperboloid := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have hn : Continuous fun p : UpperHalfSpace => Complex.normSq p.z + p.t ^ 2 :=
    (Complex.continuous_normSq.comp hz).add (ht.pow 2)
  have hne : ∀ p : UpperHalfSpace, 2 * p.t ≠ 0 := fun p => (mul_pos two_pos p.t_pos).ne'
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [toHyperboloid]
  · exact (continuous_const.add hn).div (continuous_const.mul ht) hne
  · exact (Complex.continuous_re.comp hz).div ht fun p => p.t_pos.ne'
  · exact (Complex.continuous_im.comp hz).div ht fun p => p.t_pos.ne'
  · exact (hn.sub continuous_const).div (continuous_const.mul ht) hne

/-- The visual height depends continuously on the point and the point at infinity. -/
theorem continuous_visualHeight :
    Continuous fun q : UpperHalfSpace × IdealSphere => visualHeight q.1 q.2 := by
  simp only [visualHeight, lorentz_apply]
  have h1 : ∀ i, Continuous fun q : UpperHalfSpace × IdealSphere => toHyperboloid q.1 i :=
    fun i => (continuous_apply i).comp (continuous_toHyperboloid.comp continuous_fst)
  have h2 : ∀ i, Continuous fun q : UpperHalfSpace × IdealSphere => sphereNullVector q.2 i :=
    fun i => (continuous_apply i).comp (continuous_sphereNullVector.comp continuous_snd)
  fun_prop

/-- The visual distance is continuous in all its arguments. -/
theorem continuous_visualDist :
    Continuous fun q : UpperHalfSpace × IdealSphere × IdealSphere =>
      visualDist q.1 q.2.1 q.2.2 := by
  have hx : Continuous fun q : UpperHalfSpace × IdealSphere × IdealSphere => q.1 := continuous_fst
  have ha : Continuous fun q : UpperHalfSpace × IdealSphere × IdealSphere => q.2.1 :=
    continuous_fst.comp continuous_snd
  have hb : Continuous fun q : UpperHalfSpace × IdealSphere × IdealSphere => q.2.2 :=
    continuous_snd.comp continuous_snd
  have h1 : Continuous fun q : UpperHalfSpace × IdealSphere × IdealSphere =>
      visualHeight q.1 q.2.1 := Continuous.comp (g := fun q : UpperHalfSpace × IdealSphere =>
      visualHeight q.1 q.2) (f := fun q : UpperHalfSpace × IdealSphere × IdealSphere => (q.1, q.2.1))
      continuous_visualHeight (hx.prodMk ha)
  have h2 : Continuous fun q : UpperHalfSpace × IdealSphere × IdealSphere =>
      visualHeight q.1 q.2.2 := Continuous.comp (g := fun q : UpperHalfSpace × IdealSphere =>
      visualHeight q.1 q.2) (f := fun q : UpperHalfSpace × IdealSphere × IdealSphere => (q.1, q.2.2))
      continuous_visualHeight (hx.prodMk hb)
  unfold visualDist
  refine (ha.dist hb).div₀ (continuous_const.mul (h1.mul h2).sqrt) fun q => ?_
  have := visualHeight_pos q.1 q.2.1
  have := visualHeight_pos q.1 q.2.2
  positivity

/-- Over a compact set of points the visual distances are comparable with the chord. -/
theorem exists_pos_visualDist_bounds {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x ∈ K, ∀ ξ η,
      m * dist ξ η ≤ visualDist x ξ η ∧ visualDist x ξ η ≤ M * dist ξ η := by
  obtain ⟨B, hB⟩ := (hK.prod isCompact_univ).bddAbove_image
    (f := fun q : UpperHalfSpace × IdealSphere => visualHeight q.1 q.2)
    continuous_visualHeight.continuousOn
  rw [mem_upperBounds, forall_mem_image] at hB
  obtain ⟨a, ha, hlow⟩ : ∃ a, 0 < a ∧ ∀ q : UpperHalfSpace × IdealSphere,
      q ∈ K ×ˢ (univ : Set IdealSphere) → a ≤ visualHeight q.1 q.2 := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨q, -, hq⟩ := (hK.prod isCompact_univ).exists_isMinOn
        (hne.prod ⟨⟨EuclideanSpace.single 0 1, by simp⟩, mem_univ _⟩)
        continuous_visualHeight.continuousOn
      exact ⟨visualHeight q.1 q.2, visualHeight_pos _ _, fun q' hq' => hq hq'⟩
  refine ⟨1 / (2 * max B 1), 1 / (2 * a),
    div_pos one_pos (mul_pos two_pos (lt_max_of_lt_right one_pos)),
    div_pos one_pos (mul_pos two_pos ha), fun x hx ξ η => ?_⟩
  have hmem : ∀ ζ : IdealSphere, (x, ζ) ∈ K ×ˢ (univ : Set IdealSphere) := fun ζ => ⟨hx, mem_univ ζ⟩
  have l1 : a ≤ visualHeight x ξ := hlow (x, ξ) (hmem ξ)
  have l2 : a ≤ visualHeight x η := hlow (x, η) (hmem η)
  have u1 : visualHeight x ξ ≤ max B 1 := (hB (x := (x, ξ)) (hmem ξ)).trans (le_max_left _ _)
  have u2 : visualHeight x η ≤ max B 1 := (hB (x := (x, η)) (hmem η)).trans (le_max_left _ _)
  have hs1 : a ≤ √(visualHeight x ξ * visualHeight x η) :=
    le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul l1 l2 ha.le (ha.le.trans l1))
  have hs2 : √(visualHeight x ξ * visualHeight x η) ≤ max B 1 :=
    sqrt_le_iff.2 ⟨(ha.le.trans l1).trans u1,
      by rw [sq]; exact mul_le_mul u1 u2 (ha.le.trans l2) ((ha.le.trans l1).trans u1)⟩
  constructor
  · rw [visualDist, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left dist_nonneg (by linarith) (by linarith)
  · rw [visualDist, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left dist_nonneg (by linarith) (by linarith)

/-- For a radius `r ≤ 1` about `ξ` some point sees every pair of points of the ball of radius
`2 r` about `ξ` at the visual distance of at least their chord divided by `4 r`. -/
theorem exists_le_visualDist_of_dist_le (ξ : IdealSphere) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ x, ∀ a b, dist a ξ ≤ 2 * r → dist b ξ ≤ 2 * r →
      dist a b / (4 * r) ≤ visualDist x a b := by
  set X : Fin 4 → ℝ := ![(1 + r ^ 2) / (2 * r), (1 - r ^ 2) / (2 * r) * sphereNullVector ξ 1,
    (1 - r ^ 2) / (2 * r) * sphereNullVector ξ 2, (1 - r ^ 2) / (2 * r) * sphereNullVector ξ 3]
        with hX
  have hX1 : lorentz X X = -1 := by
    have := ξ.sum_sq
    simp only [hX, lorentz_apply, sphereNullVector, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp
    linear_combination (1 - r ^ 2) ^ 2 * ξ.sum_sq
  obtain ⟨x, hx⟩ := exists_toHyperboloid_eq hX1 (by rw [hX]; simp; positivity)
  have key : ∀ a, dist a ξ ≤ 2 * r → visualHeight x a ≤ 2 * r := by
    intro a ha
    have e : visualHeight x a = r + (1 - r ^ 2) / (2 * r) * (dist a ξ ^ 2 / 2) := by
      have hl := lorentz_sphereNullVector a ξ
      rw [lorentz_apply] at hl
      rw [visualHeight, hx, lorentz_apply]
      simp only [hX, sphereNullVector, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hl ⊢
      field_simp
      linear_combination (2 * (r ^ 2 - 1)) * hl
    have h2 : dist a ξ ^ 2 ≤ (2 * r) ^ 2 := by
      exact pow_le_pow_left₀ dist_nonneg ha 2
    have h3 : (1 - r ^ 2) / (2 * r) * (dist a ξ ^ 2 / 2) ≤ (1 - r ^ 2) / (2 * r) * (2 * r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by nlinarith) (by linarith))
    have h4 : (1 - r ^ 2) / (2 * r) * (2 * r ^ 2) = (1 - r ^ 2) * r := by field_simp
    rw [e]
    nlinarith [mul_pos (mul_pos hr hr) hr]
  refine ⟨x, fun a b ha hb => ?_⟩
  have hs : √(visualHeight x a * visualHeight x b) ≤ 2 * r :=
    sqrt_le_iff.2 ⟨by linarith, by
      rw [sq]; exact mul_le_mul (key a ha) (key b hb) (visualHeight_pos x b).le (by linarith)⟩
  have := visualHeight_pos x a
  have := visualHeight_pos x b
  exact div_le_div_of_nonneg_left dist_nonneg (by positivity) (by linarith)

/-- The vector `2 P X - n` of the other end of the geodesic from a null vector `n` through the
point `X`. -/
def antipodeVector (x : UpperHalfSpace) (ξ : IdealSphere) : Fin 4 → ℝ :=
  (2 * visualHeight x ξ) • toHyperboloid x - sphereNullVector ξ

/-- The vector of the other end is null. -/
theorem lorentz_antipodeVector (x : UpperHalfSpace) (ξ : IdealSphere) :
    lorentz (antipodeVector x ξ) (antipodeVector x ξ) = 0 := by
  have hX := lorentz_toHyperboloid_self x
  have hn := lorentz_sphereNullVector_self ξ
  have hP : lorentz (toHyperboloid x) (sphereNullVector ξ) = -visualHeight x ξ := (neg_neg _).symm
  have hP' : lorentz (sphereNullVector ξ) (toHyperboloid x) = -visualHeight x ξ := by
    rw [← hP, lorentz_apply, lorentz_apply]; ring
  simp only [antipodeVector, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hX, hn, hP, hP']
  ring

/-- The Lorentz product of the vector of the other end with the point is minus the visual height
of the first end. -/
theorem lorentz_toHyperboloid_antipodeVector (x : UpperHalfSpace) (ξ : IdealSphere) :
    lorentz (toHyperboloid x) (antipodeVector x ξ) = -visualHeight x ξ := by
  simp only [antipodeVector, map_sub, map_smul, smul_eq_mul, lorentz_toHyperboloid_self]
  rw [visualHeight]
  ring

/-- The vector of the other end has positive time coordinate. -/
theorem antipodeVector_zero_pos (x : UpperHalfSpace) (ξ : IdealSphere) :
    0 < antipodeVector x ξ 0 := by
  set u := antipodeVector x ξ
  have hu : lorentz u u = 0 := lorentz_antipodeVector x ξ
  have hneg : lorentz (toHyperboloid x) u < 0 := by
    rw [lorentz_toHyperboloid_antipodeVector]
    exact neg_neg_of_pos (visualHeight_pos x ξ)
  by_contra h
  rcases lt_or_eq_of_le (not_lt.1 h) with h | h
  · have := lorentz_toHyperboloid_neg (x := x) (u := -u) (by simpa using hu) (by simpa using h)
    simp only [map_neg] at this
    linarith
  · rw [lorentz_apply, h] at hu
    have e1 : u 1 = 0 := by nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
    have e2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 3)]
    have e3 : u 3 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    rw [lorentz_apply, h, e1, e2, e3] at hneg
    simp at hneg

/-- The other end of the geodesic from `ξ` through `x`. -/
def visualAntipode (x : UpperHalfSpace) (ξ : IdealSphere) : IdealSphere :=
  ofNullVector (antipodeVector x ξ) (lorentz_antipodeVector x ξ) (antipodeVector_zero_pos x ξ)

/-- The null vector of the other end. -/
theorem sphereNullVector_visualAntipode (x : UpperHalfSpace) (ξ : IdealSphere) :
    sphereNullVector (visualAntipode x ξ) = (antipodeVector x ξ 0)⁻¹ • antipodeVector x ξ :=
  sphereNullVector_ofNullVector _ _

/-- The other end depends continuously on the point and the first end. -/
theorem continuous_visualAntipode :
    Continuous fun q : UpperHalfSpace × IdealSphere => visualAntipode q.1 q.2 := by
  have hc : ∀ i, Continuous fun q : UpperHalfSpace × IdealSphere => antipodeVector q.1 q.2 i := by
    intro i
    simp only [antipodeVector, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact ((continuous_const.mul continuous_visualHeight).mul
      ((continuous_apply i).comp (continuous_toHyperboloid.comp continuous_fst))).sub
      ((continuous_apply i).comp (continuous_sphereNullVector.comp continuous_snd))
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hne := fun q : UpperHalfSpace × IdealSphere => (antipodeVector_zero_pos q.1 q.2).ne'
  fin_cases i <;> simpa [Pi.div_def] using (hc _).div (hc 0) hne

/-- The two ends of a geodesic through `x` and any third point form a right angle at `x`. -/
theorem visualDist_sq_add_visualDist_antipode_sq (x : UpperHalfSpace) (ξ b : IdealSphere) :
    visualDist x ξ b ^ 2 + visualDist x (visualAntipode x ξ) b ^ 2 = 1 := by
  have h0 := antipodeVector_zero_pos x ξ
  have := visualHeight_pos x ξ
  have hb := visualHeight_pos x b
  have e1 : visualHeight x (visualAntipode x ξ) = visualHeight x ξ / antipodeVector x ξ 0 := by
    rw [visualHeight, sphereNullVector_visualAntipode, map_smul, smul_eq_mul,
      lorentz_toHyperboloid_antipodeVector]
    ring
  have e2 : lorentz (sphereNullVector (visualAntipode x ξ)) (sphereNullVector b) =
      (-(2 * visualHeight x ξ * visualHeight x b) - lorentz (sphereNullVector ξ) (sphereNullVector
          b)) /
        antipodeVector x ξ 0 := by
    rw [sphereNullVector_visualAntipode]
    simp only [antipodeVector, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul]
    rw [visualHeight, visualHeight]
    ring
  rw [visualDist_sq, visualDist_sq, e1, e2]
  field_simp
  ring

/-- A point at infinity and the other end of its geodesic are at visual distance one. -/
theorem visualDist_visualAntipode (x : UpperHalfSpace) (ξ : IdealSphere) :
    visualDist x ξ (visualAntipode x ξ) = 1 := by
  have h := visualDist_sq_add_visualDist_antipode_sq x ξ (visualAntipode x ξ)
  have h0 : visualDist x (visualAntipode x ξ) (visualAntipode x ξ) = 0 := by simp [visualDist]
  rw [h0] at h
  nlinarith [visualDist_nonneg x ξ (visualAntipode x ξ)]

/-- A point at infinity and the other end of its geodesic differ. -/
theorem visualAntipode_ne (x : UpperHalfSpace) (ξ : IdealSphere) : visualAntipode x ξ ≠ ξ := by
  intro h
  have := visualDist_visualAntipode x ξ
  rw [h] at this
  simp [visualDist] at this

/-- Every pair of distinct points at infinity are the ends of a geodesic through some point. -/
theorem exists_visualAntipode_eq {ξ η : IdealSphere} (h : ξ ≠ η) :
    ∃ x, visualAntipode x ξ = η := by
  set d := dist ξ η with hd
  have hd0 : 0 < d := dist_pos.2 h
  have hln : lorentz (sphereNullVector ξ) (sphereNullVector η) = -(d ^ 2 / 2) :=
      lorentz_sphereNullVector ξ η
  have hln' : lorentz (sphereNullVector η) (sphereNullVector ξ) = -(d ^ 2 / 2) := by
    rw [lorentz_sphereNullVector, dist_comm]
  set X := d⁻¹ • (sphereNullVector ξ + sphereNullVector η)
  have hX : lorentz X X = -1 := by
    simp only [X, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      lorentz_sphereNullVector_self, hln, hln']
    field_simp
    ring
  obtain ⟨x, hx⟩ := exists_toHyperboloid_eq hX (by simp [X, sphereNullVector]; positivity)
  have hP : visualHeight x ξ = d / 2 := by
    rw [visualHeight, hx]
    simp only [X, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      lorentz_sphereNullVector_self, hln']
    field_simp
    ring
  have e : antipodeVector x ξ = sphereNullVector η := by
    funext i
    simp only [antipodeVector, hx, hP, X, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  refine ⟨x, eq_of_sphereNullVector_eq_smul (c := 1) ?_⟩
  rw [sphereNullVector_visualAntipode, e]
  simp [sphereNullVector]

/-- The sphere at infinity is preconnected. -/
theorem isPreconnected_univ_idealSphere : IsPreconnected (univ : Set IdealSphere) := by
  have : PreconnectedSpace IdealSphere := Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  exact isPreconnected_univ

/-- Two sets that both look smaller than one half from a point do not cover the sphere. -/
theorem exists_notMem_of_visualDist_lt (x : UpperHalfSpace) {A B : Set IdealSphere}
    (hA : ∀ a ∈ A, ∀ b ∈ A, visualDist x a b < 1 / 2)
    (hB : ∀ a ∈ B, ∀ b ∈ B, visualDist x a b < 1 / 2) :
    ∃ p, p ∉ A ∧ p ∉ B := by
  by_contra hcon
  push Not at hcon
  have hcov : ∀ p, p ∈ A ∨ p ∈ B := fun p => or_iff_not_imp_left.2 (hcon p)
  obtain ⟨ξ₀⟩ : Nonempty IdealSphere := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  set η₀ := visualAntipode x ξ₀
  have h1 : visualDist x ξ₀ η₀ = 1 := visualDist_visualAntipode x ξ₀
  have hv : ∀ p : IdealSphere, Continuous fun b : IdealSphere => visualDist x p b := fun p =>
    Continuous.comp (g := fun q : UpperHalfSpace × IdealSphere × IdealSphere =>
      visualDist q.1 q.2.1 q.2.2) (f := fun b : IdealSphere => (x, p, b))
      continuous_visualDist (by fun_prop)
  have hf : ContinuousOn (fun b => visualDist x ξ₀ b - visualDist x η₀ b) univ :=
    ((hv ξ₀).sub (hv η₀)).continuousOn
  obtain ⟨b, -, hb⟩ := isPreconnected_univ_idealSphere.intermediate_value (mem_univ ξ₀)
    (mem_univ η₀) hf (show (0 : ℝ) ∈ Icc _ _ by
      have e1 : visualDist x η₀ ξ₀ = 1 := by rw [visualDist_comm, h1]
      have e2 : ∀ p, visualDist x p p = 0 := fun p => by simp [visualDist]
      simp [h1, e1, e2])
  have hsum := visualDist_sq_add_visualDist_antipode_sq x ξ₀ b
  have hb1 : visualDist x ξ₀ b = visualDist x η₀ b := sub_eq_zero.1 hb
  have hbig : 1 / 2 < visualDist x ξ₀ b := by
    rw [← hb1] at hsum
    nlinarith [visualDist_nonneg x ξ₀ b]
  rcases hcov ξ₀ with hξ | hξ <;> rcases hcov η₀ with hη | hη <;> rcases hcov b with hb' | hb'
  all_goals first
    | linarith [hA _ hξ _ hη] | linarith [hB _ hξ _ hη] | linarith [hA _ hξ _ hb']
    | linarith [hB _ hξ _ hb'] | linarith [hA _ hη _ hb'] | linarith [hB _ hη _ hb']

/-- The point of the projective model of a point of hyperbolic space. -/
def ballPoint (x : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  (toHyperboloid x 0)⁻¹ • !₂[toHyperboloid x 1, toHyperboloid x 2, toHyperboloid x 3]

/-- The visual height in terms of the projective model. -/
theorem visualHeight_eq (x : UpperHalfSpace) (a : IdealSphere) :
    visualHeight x a =
      toHyperboloid x 0 * (1 - ⟪ballPoint x, (a : EuclideanSpace ℝ (Fin 3))⟫) := by
  have := toHyperboloid_zero_pos x
  rw [visualHeight, lorentz_apply, ballPoint, real_inner_smul_left]
  simp [PiLp.inner_apply, Fin.sum_univ_three, sphereNullVector]
  field_simp
  ring

/-- The time coordinate is the inverse of `√(1 - ‖u‖²)`. -/
theorem toHyperboloid_zero_sq_mul (x : UpperHalfSpace) :
    toHyperboloid x 0 ^ 2 * (1 - ‖ballPoint x‖ ^ 2) = 1 := by
  have h := lorentz_toHyperboloid_self x
  have h0 := toHyperboloid_zero_pos x
  rw [lorentz_apply] at h
  rw [ballPoint, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp
  field_simp
  linarith

/-- Near the point `ξ` at infinity all points away from `ξ` look small. -/
theorem eventually_visualDist_lt {ι : Type*} {l : Filter ι} {x : ι → UpperHalfSpace}
    {ξ : IdealSphere} (hx : Tendsto (fun i => ballPoint (x i)) l (𝓝 (ξ : EuclideanSpace ℝ (Fin 3))))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a b, δ ≤ dist a ξ → δ ≤ dist b ξ → visualDist (x i) a b < ε := by
  set c := δ ^ 2 / 2 with hc
  have hcpos : 0 < c := by positivity
  have hη : 0 < min (c / 2) (ε * c / 4) := lt_min (by positivity) (by positivity)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hx).eventually (gt_mem_nhds hη),
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx.norm.pow 2)).eventually
      (gt_mem_nhds (show (1 : ℝ) - ‖(ξ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < (ε * c / 4) ^ 2 by
        rw [mem_sphere_zero_iff_norm.1 ξ.2]; ring_nf; positivity))] with i hi hn
  intro a b ha hb
  have h0 := toHyperboloid_zero_pos (x i)
  have hlow : ∀ p : IdealSphere, δ ≤ dist p ξ →
      toHyperboloid (x i) 0 * (c / 2) ≤ visualHeight (x i) p := by
    intro p hp
    rw [visualHeight_eq]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have hip : ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫ ≤ 1 - c := by
      have h := norm_sub_sq_real (p : EuclideanSpace ℝ (Fin 3)) (ξ : EuclideanSpace ℝ (Fin 3))
      rw [mem_sphere_zero_iff_norm.1 p.2, mem_sphere_zero_iff_norm.1 ξ.2,
        ← dist_eq_norm, ← Subtype.dist_eq, real_inner_comm] at h
      have := pow_le_pow_left₀ hδ.le hp 2
      rw [hc]
      linarith
    have hd : ⟪ballPoint (x i) - (ξ : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫ ≤
        c / 2 := by
      refine ((real_inner_le_norm _ _).trans ?_)
      rw [mem_sphere_zero_iff_norm.1 p.2, mul_one]
      exact hi.le.trans (min_le_left _ _)
    rw [inner_sub_left] at hd
    linarith
  have hbig : 1 < toHyperboloid (x i) 0 * (ε * c / 4) := by
    have := toHyperboloid_zero_sq_mul (x i)
    by_contra hle
    rw [not_lt] at hle
    have h2 : (toHyperboloid (x i) 0 * (ε * c / 4)) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) hle
    have h3 := mul_lt_mul_of_pos_left hn (pow_pos h0 2)
    nlinarith
  have hab : dist a b ≤ 2 := by
    rw [Subtype.dist_eq]
    refine (dist_le_norm_add_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.1 a.2, mem_sphere_zero_iff_norm.1 b.2]
    norm_num
  have hs : toHyperboloid (x i) 0 * (c / 2) ≤
      √(visualHeight (x i) a * visualHeight (x i) b) :=
    le_sqrt_of_sq_le (by
      rw [sq]
      exact mul_le_mul (hlow a ha) (hlow b hb) (by positivity) (visualHeight_pos _ _).le)
  rw [visualDist, div_lt_iff₀ (mul_pos two_pos (lt_of_lt_of_le (by positivity) hs))]
  nlinarith

/-- A sequence that leaves every compact set has a subsequence converging to a point at
infinity. -/
theorem exists_subseq_tendsto_ballPoint {x : ℕ → UpperHalfSpace}
    (h : ∀ K : Set UpperHalfSpace, IsCompact K → ∀ᶠ n in atTop, x n ∉ K) :
    ∃ (φ : ℕ → ℕ) (ξ : IdealSphere), StrictMono φ ∧
      Tendsto (fun n => ballPoint (x (φ n))) atTop (𝓝 (ξ : EuclideanSpace ℝ (Fin 3))) := by
  have hle : ∀ n, ballPoint (x n) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun n => by
    rw [mem_closedBall_zero_iff]
    have h1 := toHyperboloid_zero_sq_mul (x n)
    by_contra h2
    rw [not_le] at h2
    have h3 : 1 - ‖ballPoint (x n)‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (ballPoint (x n))]
    nlinarith [mul_nonpos_iff.2 (Or.inl ⟨sq_nonneg (toHyperboloid (x n) 0), h3⟩)]
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hle
  suffices hnorm : ‖u‖ = 1 from ⟨φ, ⟨u, mem_sphere_zero_iff_norm.2 hnorm⟩, hφ, hlim⟩
  rw [mem_closedBall_zero_iff] at hu
  by_contra hne
  have hlt : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, lt_of_le_of_ne hu hne]
  set R := √(2 / (1 - ‖u‖ ^ 2))
  have hev1 : ∀ᶠ n in atTop, toHyperboloid (x (φ n)) 0 ≤ R := by
    filter_upwards [((tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.norm.pow 2)).eventually
      (lt_mem_nhds (show (1 - ‖u‖ ^ 2) / 2 < 1 - ‖u‖ ^ 2 by linarith))] with n hn
    refine le_sqrt_of_sq_le ?_
    have := toHyperboloid_zero_sq_mul (x (φ n))
    rw [le_div_iff₀ hlt]
    have := mul_lt_mul_of_pos_left hn (pow_pos (toHyperboloid_zero_pos (x (φ n))) 2)
    simp only [Function.comp_apply] at this ⊢
    nlinarith
  have hcoord : ∀ p : UpperHalfSpace, toHyperboloid p 0 = cosh (dist basePoint p) := fun p => by
    have := lorentz_toHyperboloid basePoint p
    rw [toHyperboloid_basePoint, lorentz_apply] at this
    simp at this
    linarith
  have hK : IsCompact {p : UpperHalfSpace | toHyperboloid p 0 ≤ R} := by
    refine (isCompact_closedBall basePoint (max R 1)).of_isClosed_subset
      (isClosed_le ((continuous_apply 0).comp continuous_toHyperboloid) continuous_const)
      fun p hp => ?_
    rw [mem_closedBall, dist_comm]
    have h1 : dist basePoint p ≤ cosh (dist basePoint p) := by
      rw [cosh_eq]
      nlinarith [add_one_le_exp (-dist basePoint p), sq_nonneg (dist basePoint p / 2 - 1),
        quadratic_le_exp_of_nonneg (dist_nonneg (x := basePoint) (y := p))]
    refine h1.trans ?_
    rw [← hcoord]
    exact hp.trans (le_max_left _ _)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and (hφ.tendsto_atTop.eventually (h _ hK))).exists
  exact hn2 hn1

/-- The complement of a closed ball of the sphere at infinity is connected. -/
theorem isPreconnected_setOf_lt_dist (a : IdealSphere) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {b : IdealSphere | r < dist a b} := by
  rcases ({b : IdealSphere | r < dist a b}).eq_empty_or_nonempty with he | ⟨b₀, hb₀⟩
  · rw [he]; exact isPreconnected_empty
  have hna : ‖(a : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 a.2
  have hd : ∀ p : IdealSphere, dist a p ^ 2 = 2 - 2 * ⟪(a : EuclideanSpace ℝ (Fin 3)),
      (p : EuclideanSpace ℝ (Fin 3))⟫ := fun p => by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hna, mem_sphere_zero_iff_norm.1 p.2]
    ring
  have hle2 : ∀ p : IdealSphere, dist a p ≤ 2 := fun p => by
    have := abs_real_inner_le_norm (a : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3))
    rw [hna, mem_sphere_zero_iff_norm.1 p.2, one_mul, abs_le] at this
    nlinarith [hd p, dist_nonneg (x := a) (y := p)]
  have hr2 : r < 2 := lt_of_lt_of_le hb₀ (hle2 b₀)
  set na : IdealSphere := ⟨-(a : EuclideanSpace ℝ (Fin 3)), by simp [hna]⟩
  refine isPreconnected_of_forall na fun b hb => ?_
  have hbd : r < dist a b := hb
  set c := ⟪(a : EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫ with hcdef
  have hc1 : c < 1 := by nlinarith [hd b, dist_nonneg (x := a) (y := b)]
  have hc2 : -1 ≤ c := by
    have := abs_real_inner_le_norm (a : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 3))
    rw [hna, mem_sphere_zero_iff_norm.1 b.2, one_mul, abs_le] at this
    exact this.1
  set m : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => -((1 - s) • (a : EuclideanSpace ℝ (Fin 3))) +
    s • (b : EuclideanSpace ℝ (Fin 3)) with hm
  have hnorm : ∀ s, ‖m s‖ ^ 2 = (1 - s) ^ 2 + s ^ 2 - 2 * s * (1 - s) * c := by
    intro s
    rw [hm, norm_add_sq_real, norm_neg, norm_smul, norm_smul, hna,
      mem_sphere_zero_iff_norm.1 b.2, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hm0 : ∀ s ∈ Icc (0 : ℝ) 1, m s ≠ 0 := by
    intro s hs h0
    have h := hnorm s
    rw [h0, norm_zero] at h
    rcases eq_or_lt_of_le hs.1 with h' | h'
    · subst h'; norm_num at h
    rcases eq_or_lt_of_le hs.2 with h'' | h''
    · subst h''; norm_num at h
    nlinarith [mul_pos (mul_pos h' (sub_pos.2 h'')) (sub_pos.2 hc1), sq_nonneg (1 - 2 * s)]
  set f : Icc (0 : ℝ) 1 → IdealSphere := fun s => ⟨‖m s‖⁻¹ • m s, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hm0 s s.2))]⟩
  have hfc : Continuous f := by
    have hmc : Continuous fun s : Icc (0 : ℝ) 1 => m s := by simp only [hm]; fun_prop
    exact ((hmc.norm.inv₀ fun s => norm_ne_zero_iff.2 (hm0 s s.2)).smul hmc).subtype_mk _
  refine ⟨range f, ?_, ⟨⟨0, by simp⟩, ?_⟩, ⟨⟨1, by simp⟩, ?_⟩, isPreconnected_range hfc⟩
  · rintro _ ⟨⟨s, hs⟩, rfl⟩
    refine hbd.trans_le ?_
    suffices hi : ⟪(a : EuclideanSpace ℝ (Fin 3)), (f ⟨s, hs⟩ : EuclideanSpace ℝ (Fin 3))⟫ ≤ c by
      refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
      rw [hd, hd]
      linarith
    change ⟪(a : EuclideanSpace ℝ (Fin 3)), ‖m s‖⁻¹ • m s⟫ ≤ c
    rw [real_inner_smul_right, inv_mul_le_iff₀ (norm_pos_iff.2 (hm0 s hs))]
    have hN : ⟪(a : EuclideanSpace ℝ (Fin 3)), m s⟫ = -(1 - s) + s * c := by
      rw [hm, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hna, hcdef]
      ring
    rw [hN]
    have hD := hnorm s
    have hD0 := norm_nonneg (m s)
    set D := ‖m s‖
    have e : D ^ 2 * c ^ 2 - (-(1 - s) + s * c) ^ 2 =
        (1 - s) * (1 - c ^ 2) * (2 * s * c - (1 - s)) := by rw [hD]; ring
    have hfac : 0 ≤ (1 - s) * (1 - c ^ 2) :=
      mul_nonneg (by linarith [hs.2]) (by nlinarith)
    rcases le_or_gt 0 c with hc0 | hc0
    · rcases le_or_gt (-(1 - s) + s * c) 0 with hN0 | hN0
      · exact hN0.trans (mul_nonneg hD0 hc0)
      · refine (sq_le_sq₀ hN0.le (mul_nonneg hD0 hc0)).1 ?_
        nlinarith [mul_nonneg hfac (show (0 : ℝ) ≤ 2 * s * c - (1 - s) by nlinarith [hs.1])]
    · have hDc : 0 ≤ -(D * c) := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hD0 hc0.le)
      have hN0 : 0 ≤ -(-(1 - s) + s * c) := by nlinarith [hs.1, hs.2]
      refine neg_le_neg_iff.1 ((sq_le_sq₀ hDc hN0).1 ?_)
      nlinarith [mul_nonneg hfac (show (0 : ℝ) ≤ (1 - s) - 2 * s * c by nlinarith [hs.1, hs.2])]
  · exact Subtype.ext (by simp [f, hm, hna, na])
  · exact Subtype.ext (by simp [f, hm, mem_sphere_zero_iff_norm.1 b.2])

end Hyperbolic
