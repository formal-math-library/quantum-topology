/-
Convex regions of hyperbolic 3-space: path connectedness and infinite volume.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.HalfSpaceRegions

/-!
# Convex regions of hyperbolic 3-space

A convex region of `H³` is path connected.  One that contains a plane and has an interior point
contains the segments from that point to the plane, and these fill a set of infinite volume.

## Main results

* `Hyperbolic.UpperHalfSpace.isPathConnected_of_convex`: a convex region is path connected.
* `Hyperbolic.UpperHalfSpace.volume_eq_top_of_convex`: a convex region with a plane and an interior
  point has infinite volume.
-/

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace
open Matrix Geodesic

/-- A region that contains the geodesic segment of any two of its points is path connected. -/
theorem isPathConnected_of_convex {D : Set UpperHalfSpace} (hne : D.Nonempty)
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D) :
    IsPathConnected D := by
  refine isPathConnected_iff.2 ⟨hne, fun p hp q hq => ?_⟩
  obtain ⟨g, ⟨p₀, hp₀, rfl⟩, ⟨q₀, hq₀, rfl⟩⟩ := exists_image_axis_mem_mem p q
  obtain ⟨a, rfl⟩ : p₀ ∈ range axisPoint := by rw [range_axisPoint]; exact hp₀
  obtain ⟨b, rfl⟩ : q₀ ∈ range axisPoint := by rw [range_axisPoint]; exact hq₀
  have hγ : Isometry fun s => g • axisPoint s :=
    Isometry.of_dist_eq fun s s' => by rw [dist_smul, dist_axisPoint, Real.dist_eq]
  refine JoinedIn.ofLine (f := fun t : ℝ => g • axisPoint (a + t * (b - a)))
    (hγ.continuous.comp (by fun_prop)).continuousOn (by simp) (by simp) ?_
  rintro _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  refine hconv _ hp _ hq _ ?_
  simp only [dist_smul, dist_axisPoint]
  rw [show a - (a + t * (b - a)) = t * (a - b) by ring,
    show a + t * (b - a) - b = (1 - t) * (a - b) by ring, abs_mul, abs_mul, abs_of_nonneg ht₀,
    abs_of_nonneg (sub_nonneg.2 ht₁)]
  ring

/-- The hyperbolic cosine of the distance, over a common denominator. -/
theorem cosh_dist_eq_div (p q : UpperHalfSpace) :
    Real.cosh (dist p q) =
      (Complex.normSq (p.z - q.z) + p.t ^ 2 + q.t ^ 2) / (2 * p.t * q.t) := by
  rw [cosh_dist]
  have := p.t_pos
  have := q.t_pos
  field_simp
  ring

/-- A convex region that contains the plane `Re z = 0` and a point `q` contains every point `p`
for which the extension of the segment from `q` to `p` meets the plane: the ratio `α` of the
normalised first coordinates `Re z / t` of `p` and `q` is nonnegative and small. -/
theorem mem_of_convex_of_ratio {D : Set UpperHalfSpace}
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    (hplane : {p : UpperHalfSpace | p.z.re = 0} ⊆ D) {p q : UpperHalfSpace} (hq : q ∈ D) {α : ℝ}
    (hα : 0 ≤ α) (hx : p.z.re * q.t = α * q.z.re * p.t) (ht : α * p.t < q.t)
    (hC : 2 * α * Real.cosh (dist p q) < 1) : p ∈ D := by
  set C := Real.cosh (dist p q) with hCdef
  have hp := p.t_pos
  have hs := q.t_pos
  have hN2 : 0 < 1 + α ^ 2 - 2 * α * C := by nlinarith
  set N := √(1 + α ^ 2 - 2 * α * C)
  have hN : 0 < N := Real.sqrt_pos.2 hN2
  have hNsq : N ^ 2 = 1 + α ^ 2 - 2 * α * C := Real.sq_sqrt hN2.le
  set W := q.t - p.t * α with hW
  have hWpos : 0 < W := by linarith
  set r : UpperHalfSpace := mk ⟨0, (p.z.im * q.t - α * q.z.im * p.t) / W⟩ (N * (p.t * q.t) / W)
    (div_pos (mul_pos hN (mul_pos hp hs)) hWpos) with hr
  have hCeq : C = ((p.z.re - q.z.re) ^ 2 + (p.z.im - q.z.im) ^ 2 + p.t ^ 2 + q.t ^ 2) /
      (2 * p.t * q.t) := by
    rw [hCdef, cosh_dist_eq_div, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hxre : p.z.re = α * q.z.re * p.t / q.t := eq_div_of_mul_eq hs.ne' hx
  have e₁ : Real.cosh (dist p r) = (1 - α * C) / N := by
    rw [cosh_dist_eq_div, hr, Complex.normSq_apply]
    simp only [mk_z, mk_t, Complex.sub_re, Complex.sub_im]
    rw [hCeq, hxre]
    field_simp
    rw [hNsq, hCeq, hxre, hW]
    field_simp
    ring
  have e₂ : Real.cosh (dist q r) = (C - α) / N := by
    rw [cosh_dist_eq_div, hr, Complex.normSq_apply]
    simp only [mk_z, mk_t, Complex.sub_re, Complex.sub_im]
    rw [hCeq, hxre]
    field_simp
    rw [hNsq, hCeq, hxre, hW]
    field_simp
    ring
  refine hconv q hq r (hplane (show r.z.re = 0 from rfl)) p ?_
  rw [dist_comm q p]
  refine Real.cosh_strictMonoOn.injOn (add_nonneg dist_nonneg dist_nonneg) dist_nonneg ?_
  have hs₁ : 0 ≤ Real.sinh (dist p q) := Real.sinh_nonneg_iff.2 dist_nonneg
  have hs₂ : Real.sinh (dist p r) = α * Real.sinh (dist p q) / N := by
    refine (sq_eq_sq₀ (Real.sinh_nonneg_iff.2 dist_nonneg) (by positivity)).1 ?_
    rw [Real.sinh_sq, e₁, div_pow, div_pow, mul_pow, Real.sinh_sq, ← hCdef]
    field_simp
    rw [hNsq]
    ring
  rw [Real.cosh_add, e₁, e₂, hs₂, ← hCdef]
  have hsq : Real.sinh (dist p q) ^ 2 = C ^ 2 - 1 := Real.sinh_sq _
  field_simp
  linear_combination α * hsq

/-- A convex region that contains the plane `Re z = 0` and has an interior point has infinite
volume. -/
theorem volume_eq_top_of_convex {D : Set UpperHalfSpace}
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    (hplane : {p : UpperHalfSpace | p.z.re = 0} ⊆ D) (hint : (interior D).Nonempty) :
    volume D = ⊤ := by
  obtain ⟨q, hq, ha⟩ : ∃ q ∈ interior D, q.z.re ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨q, hq⟩ := hint
    have hq' : q ∈ interior {p : UpperHalfSpace | p.z.re = 0} :=
      interior_maximal (fun x hx => h x hx) isOpen_interior hq
    rwa [interior_re_eq 0] at hq'
  set a := q.z.re
  set b := q.z.im
  set s := q.t with hsdef
  have hs : 0 < s := q.t_pos
  set K := 4 * a ^ 2 + 2 + s ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set κ := min 1 (min (s / 2) (s / K)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκs : κ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκK : κ * K ≤ s :=
    (le_div_iff₀ hK0).1 ((min_le_right _ _).trans (min_le_right _ _))
  set h : ℕ → ℝ := fun n => (1 / 2) ^ (n + 1) with hh
  have h0 : ∀ n, 0 < h n := fun n => by positivity
  have hhalf : ∀ n, h n ≤ 1 / 2 := fun n => by
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [hh, pow_succ]
    linarith
  set J : ℕ → Set ℝ := fun n => Ioo (min 0 (a * (κ * h n ^ 2 / s))) (max 0 (a * (κ * h n ^ 2 / s)))
    with hJ
  set E : ℕ → Set (ℂ × ℝ) := fun n =>
    (Complex.measurableEquivRealProd ⁻¹' (J n ×ˢ Ioo b (b + 1))) ×ˢ Ioo (h n) (2 * h n) with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    (Complex.measurableEquivRealProd.measurable
      (measurableSet_Ioo.prod measurableSet_Ioo)).prod measurableSet_Ioo
  set B : ℕ → Set UpperHalfSpace := fun n => coords ⁻¹' E n with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => continuous_coords.measurable (hEm n)
  have hBD : ∀ n, B n ⊆ D := by
    intro n p hp
    obtain ⟨⟨hx, hy₁, hy₂⟩, ht₁, ht₂⟩ := hp
    simp only [coords_fst, coords_snd, Complex.measurableEquivRealProd_apply] at hx hy₁ hy₂ ht₁ ht₂
    simp only [hJ, mem_Ioo] at hx
    obtain ⟨u, hu₀, hu₁, hxu⟩ : ∃ u, 0 < u ∧ u < κ * h n ^ 2 / s ∧ p.z.re = a * u := by
      refine ⟨p.z.re / a, ?_, ?_, by field_simp⟩ <;>
      rcases lt_or_gt_of_ne ha with ha' | ha'
      · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg ha'.le (by positivity)),
          max_eq_left (mul_nonpos_of_nonpos_of_nonneg ha'.le (by positivity))] at hx
        exact div_pos_of_neg_of_neg hx.2 ha'
      · rw [min_eq_left (by positivity), max_eq_right (by positivity)] at hx
        exact div_pos hx.1 ha'
      · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg ha'.le (by positivity))] at hx
        rw [div_lt_iff_of_neg ha']
        linarith [hx.1]
      · rw [max_eq_right (by positivity)] at hx
        rw [div_lt_iff₀ ha']
        linarith [hx.2]
    have hpt := p.t_pos
    have h1 := h0 n
    have h2 := hhalf n
    have hus : u * s < κ * h n ^ 2 := (lt_div_iff₀ hs).1 hu₁
    have hα : u * s < κ * p.t ^ 2 := hus.trans_le (by gcongr)
    have hpt1 : p.t ≤ 1 := by linarith
    have hu1 : u < 1 := by
      refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
      calc u * s < κ * h n ^ 2 := hus
        _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h1.le (by linarith)) hκ0.le
        _ ≤ 1 * s := by linarith
    have hus' : u * s < s := mul_lt_of_lt_one_left hs hu1
    refine mem_of_convex_of_ratio hconv hplane (interior_subset hq) (α := u * s / p.t)
      (by positivity) ?_ ?_ ?_
    · rw [hxu]
      field_simp
      ring
    · rw [div_mul_cancel₀ _ hpt.ne']
      linarith
    · have hnum : Complex.normSq (p.z - q.z) + p.t ^ 2 + q.t ^ 2 ≤ K := by
        rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hxu, hK, ← hsdef]
        nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 4 - (u - 1) ^ 2 by nlinarith)]
      rw [cosh_dist_eq_div, ← hsdef]
      calc 2 * (u * s / p.t) *
            ((Complex.normSq (p.z - q.z) + p.t ^ 2 + s ^ 2) / (2 * p.t * s))
          = u * (Complex.normSq (p.z - q.z) + p.t ^ 2 + s ^ 2) / p.t ^ 2 := by
            field_simp
        _ ≤ u * K / p.t ^ 2 := by gcongr
        _ < 1 := by
            rw [div_lt_one (by positivity)]
            have := mul_lt_mul_of_pos_right hα hK0
            nlinarith
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    refine (pairwise_disjoint_on B).2 fun m n hmn => ?_
    refine Set.disjoint_left.2 fun p hpm hpn => ?_
    have h3 : 2 * h n ≤ h m := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (show m + 1 ≤ n from hmn)
      simp only [hh] at *
      rw [pow_succ _ n]
      linarith
    linarith [hpm.2.1, hpn.2.2]
  have hvol : ∀ n, ENNReal.ofReal (|a| * κ / (8 * s)) ≤ volume (B n) := by
    intro n
    have hn := h0 n
    have himg : coords '' B n = E n := image_preimage_eq_of_subset fun e he => by
      rw [range_coords]
      exact hn.trans he.2.1
    have hJlen : max 0 (a * (κ * h n ^ 2 / s)) - min 0 (a * (κ * h n ^ 2 / s)) =
        |a| * (κ * h n ^ 2 / s) := by
      rw [max_sub_min_eq_abs, sub_zero, abs_mul, abs_of_pos (show 0 < κ *
          h n ^ 2 / s by positivity)]
    have hEvol : volume (E n) = ENNReal.ofReal (|a| * (κ * h n ^ 2 / s) * h n) := by
      rw [hE, Measure.volume_eq_prod, Measure.prod_prod,
        Complex.volume_preserving_equiv_real_prod.measure_preimage
          (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        Real.volume_Ioo, hJlen, add_sub_cancel_left, ENNReal.ofReal_one, mul_one,
        show 2 * h n - h n = h n by ring, ← ENNReal.ofReal_mul (by positivity)]
    rw [volume_eq_lintegral (hBm n), himg]
    calc ENNReal.ofReal (|a| * κ / (8 * s))
        = ENNReal.ofReal (1 / (2 * h n) ^ 3) * volume (E n) := by
          rw [hEvol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
      _ = ∫⁻ _ in E n, ENNReal.ofReal (1 / (2 * h n) ^ 3) := (setLIntegral_const _ _).symm
      _ ≤ _ := by
          refine setLIntegral_mono' (hEm n) fun e he => ENNReal.ofReal_le_ofReal ?_
          have h4 : 0 < e.2 := hn.trans he.2.1
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h4.le he.2.2.le 3)
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (|a| * κ / (8 * s)) := by
        refine (ENNReal.tsum_const_eq_top_of_ne_zero ?_).symm
        have : 0 < |a| * κ / (8 * s) := by have := abs_pos.2 ha; positivity
        exact (ENNReal.ofReal_pos.2 this).ne'
    _ ≤ ∑' n, volume (B n) := ENNReal.tsum_le_tsum hvol
    _ = volume (⋃ n, B n) := (measure_iUnion hdisj hBm).symm
    _ ≤ volume D := measure_mono (iUnion_subset hBD)

/-- The closed half-space `Re z ≤ c` is simply connected. -/
theorem simplyConnectedSpace_re_le (c : ℝ) :
    SimplyConnectedSpace {p : UpperHalfSpace | p.z.re ≤ c} := by
  set A : Set (ℂ × ℝ) := {q | q.1.re ≤ c} ∩ {q | 0 < q.2}
  have hA : Convex ℝ A :=
    ((convex_halfSpace_re_le c).linear_preimage (LinearMap.fst ℝ ℂ ℝ)).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℂ ℝ))
  have : ContractibleSpace A :=
      hA.contractibleSpace ⟨((c : ℂ), 1), le_of_eq (α := ℝ) (Complex.ofReal_re c),
      (one_pos : (0 : ℝ) < 1)⟩
  let e : {p : UpperHalfSpace | p.z.re ≤ c} ≃ₜ A :=
    { toFun := fun p => ⟨coords p.1, p.2, p.1.t_pos⟩
      invFun := fun q => ⟨mk q.1.1 q.1.2 q.2.2, q.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_coords.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

end UpperHalfSpace

end Hyperbolic
