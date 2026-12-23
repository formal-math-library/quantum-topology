/-
The circles of latitude on the projective plane are moved into each other.
-/
import Canon.Lemmas.Manifold.SupportedPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeCoord
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Monomial

/-!
# The motion of the circles of latitude

The projective plane has a family of diffeomorphisms which carry the middle circle of latitude to
the others, with the coordinates of their tubes.  They multiply the homogeneous coordinates by
positive numbers which depend on the point.

Linear maps carry the circles into each other, but with the coordinates of the tubes only up to
terms of second order.  These are cut off near the circle: on the parts of the three coordinates in
the squared length, which vary in a plane, this is a small perturbation of the identity.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.latitudeRate`: the logarithms of the linear factors.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_latitudeMotion`: the family.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function Manifold
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (mk mk_eq_mk_iff pairing)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- A positive function which is `1 + u` for small `u`. -/
private def succPos (u : ℝ) : ℝ := 1 + u * Real.smoothTransition ((49 - 64 * u ^ 2) / 13)

private theorem contDiff_succPos : ContDiff ℝ ∞ succPos :=
  contDiff_const.add (contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const _)))

private theorem succPos_pos (u : ℝ) : 0 < succPos u := by
  have h0 := Real.smoothTransition.nonneg ((49 - 64 * u ^ 2) / 13)
  have h1 := Real.smoothTransition.le_one ((49 - 64 * u ^ 2) / 13)
  rcases le_or_gt u (-(7 / 8)) with h | h
  · rw [succPos, Real.smoothTransition.zero_of_nonpos, mul_zero, add_zero]
    · exact one_pos
    · nlinarith
  · rw [succPos]
    nlinarith

private theorem succPos_eq {u : ℝ} (h : |u| ≤ 3 / 4) : succPos u = 1 + u := by
  rw [succPos, Real.smoothTransition.one_of_one_le, mul_one]
  have h1 := abs_le.1 h
  nlinarith

private theorem succPos_zero : succPos 0 = 1 := by
  rw [succPos, zero_mul, add_zero]

/-- A cut-off function of the plane. -/
private def cut (y : ℝ × ℝ) : ℝ := Real.smoothTransition ((9 - (y.1 ^ 2 + y.2 ^ 2)) / 5)

private theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub ((contDiff_fst.pow 2).add
    (contDiff_snd.pow 2))).div_const _)

private theorem cut_mem (y : ℝ × ℝ) : 0 ≤ cut y ∧ cut y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem abs_lt_of_cut_ne_zero {y : ℝ × ℝ} (h : cut y ≠ 0) : |y.1| < 3 ∧ |y.2| < 3 := by
  have h1 : y.1 ^ 2 + y.2 ^ 2 < 9 := by
    by_contra h2
    exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
  constructor <;> refine abs_lt_of_sq_lt_sq ?_ (by norm_num) <;>
    nlinarith [sq_nonneg y.1, sq_nonneg y.2]

private theorem cut_eq_one {y : ℝ × ℝ} (h : y.1 ^ 2 + y.2 ^ 2 ≤ 4) : cut y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The divisor of the motion of the parts. -/
private def den (q y : ℝ × ℝ) : ℝ := succPos (cut y * (q.1 * (q.2 * y.2 - 2 * y.1)))

/-- The motion of the parts of the coordinates, less the identity. -/
private def shift (q y : ℝ × ℝ) : ℝ × ℝ :=
  ((y.1 + q.1 * cut y * y.2 / 2) / den q y - y.1, y.2 / den q y - y.2)

private theorem contDiff_den : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ℝ × ℝ) => den z.1 z.2 := by
  refine contDiff_succPos.comp ((contDiff_cut.comp contDiff_snd).mul ?_)
  fun_prop

private theorem contDiff_shift : ContDiff ℝ ∞ (uncurry shift) := by
  have h1 := contDiff_cut.comp (contDiff_snd (E := ℝ × ℝ) (F := ℝ × ℝ))
  have h0 (z : (ℝ × ℝ) × (ℝ × ℝ)) : den z.1 z.2 ≠ 0 := (succPos_pos _).ne'
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1 + z.1.1 * cut z.2 * z.2.2 / 2 := by
    have h3 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ℝ × ℝ) => cut z.2 := h1
    fun_prop
  exact ((h2.div contDiff_den h0).sub (by fun_prop)).prodMk
    (((by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2).div contDiff_den h0).sub
      (by fun_prop))

private theorem shift_zero (r : ℝ) (y : ℝ × ℝ) : shift (0, r) y = 0 := by
  simp [shift, den, succPos_zero]

private theorem shift_eq_zero (q : ℝ × ℝ) {y : ℝ × ℝ} (h : y ∉ Metric.closedBall (0 : ℝ × ℝ) 3) :
    shift q y = 0 := by
  have h1 : cut y = 0 := by
    by_contra h2
    obtain ⟨h3, h4⟩ := abs_lt_of_cut_ne_zero h2
    refine h (mem_closedBall_zero_iff.2 ?_)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le h3.le h4.le
  simp [shift, den, succPos_zero, h1]

/-- The motion of the parts is a family of diffeomorphisms. -/
private theorem exists_isSupportedFamily : ∃ R > 0, R ≤ 1 / 48 ∧ ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ →
    σ 0 = 0 → (∀ t, |σ t| ≤ 2) →
      IsSupportedFamily univ fun t y => y + shift (σ t * R, R) y := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nnnorm_fderiv_le contDiff_shift
    (shift_zero 0) (isCompact_closedBall (0 : ℝ × ℝ) 3) (fun q y hy => shift_eq_zero q hy)
    (η := 1 / 2) (by norm_num))
  have hR : 0 < min (δ / 3) (1 / 48) := by positivity
  refine ⟨min (δ / 3) (1 / 48), hR, min_le_right _ _, fun σ hσ hσ0 hσ1 => ?_⟩
  set R := min (δ / 3) (1 / 48)
  refine isSupportedFamily_add (contDiff_shift.comp
    ((((hσ.comp contDiff_fst).mul contDiff_const).prodMk contDiff_const).prodMk contDiff_snd))
    (fun y => ?_) (isCompact_closedBall (0 : ℝ × ℝ) 3) (subset_univ _)
    (fun t y hy => shift_eq_zero _ hy) fun t y => h ?_ y
  · rw [hσ0, zero_mul, shift_zero]
  · rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hR]
    have h1 : R ≤ δ / 3 := min_le_left _ _
    exact max_lt (by nlinarith [hσ1 t]) (by linarith)


/-- The parts of the coordinates at a place of the plane. -/
private def parts (R : ℝ) (y : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1 / 2 + R * y.1 - R ^ 2 * y.2, 1 / 2 - R * y.1, R ^ 2 * y.2]

private theorem parts_zero (R : ℝ) (y : ℝ × ℝ) :
    parts R y 0 = 1 / 2 + R * y.1 - R ^ 2 * y.2 := rfl

private theorem parts_one (R : ℝ) (y : ℝ × ℝ) : parts R y 1 = 1 / 2 - R * y.1 := rfl

/-- The logarithms of the factors of the motion. -/
private def rates (R s : ℝ) (y : ℝ × ℝ) : Fin 3 → ℝ :=
  ![Real.log (succPos (-(s * cut y * ((parts R y 0 - 1 / 2) / succPos (parts R y 0 - 1))))) / 2,
    Real.log (succPos (s * cut y * ((parts R y 1 - 1 / 2) / succPos (parts R y 1 - 1)))) / 2, 0]

private theorem contDiff_rates (R : ℝ) : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => rates R z.1 z.2 := by
  have h1 (j : Fin 3) : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => parts R z.2 j := by
    fin_cases j <;> simp [parts] <;> fun_prop
  have h2 (j : Fin 3) : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) =>
      z.1 * cut z.2 * ((parts R z.2 j - 1 / 2) / succPos (parts R z.2 j - 1)) :=
    (contDiff_fst.mul (contDiff_cut.comp contDiff_snd)).mul (((h1 j).sub contDiff_const).div
      (contDiff_succPos.comp ((h1 j).sub contDiff_const)) fun _ => (succPos_pos _).ne')
  refine contDiff_pi.2 fun j => ?_
  fin_cases j
  · exact ((contDiff_succPos.comp (h2 0).neg).log fun _ => (succPos_pos _).ne').div_const 2
  · exact ((contDiff_succPos.comp (h2 1)).log fun _ => (succPos_pos _).ne').div_const 2
  · exact contDiff_const

variable {R s : ℝ} {y : ℝ × ℝ}

private theorem exp_log_half {m : ℝ} (hm : 0 < m) : Real.exp (Real.log m / 2) ^ 2 = m := by
  rw [sq, ← Real.exp_add, add_halves, Real.exp_log hm]

/-- The factors of the motion. -/
private theorem exp_log_succPos_mul {c e : ℝ} (he : |e| ≤ 2) (h : e = 0 ∨ |c - 1 / 2| ≤ 1 / 10) :
    Real.exp (Real.log (succPos (e * ((c - 1 / 2) / succPos (c - 1)))) / 2) ^ 2 * c =
      c + e * (c - 1 / 2) ∧
    |Real.log (succPos (e * ((c - 1 / 2) / succPos (c - 1)))) / 2| ≤ 1 := by
  rcases h with rfl | h
  · simp [succPos_zero]
  · have h1 := abs_le.1 h
    have hc : 0 < c := by linarith
    have h2 : succPos (c - 1) = c := by
      rw [succPos_eq (abs_le.2 ⟨by linarith, by linarith⟩)]
      ring
    have h3 : |e * ((c - 1 / 2) / c)| ≤ 1 / 2 := by
      rw [abs_mul, abs_div, abs_of_pos hc]
      have h4 : |c - 1 / 2| / c ≤ 1 / 4 := by
        rw [div_le_iff₀ hc]
        linarith
      nlinarith [abs_nonneg e, div_nonneg (abs_nonneg (c - 1 / 2)) hc.le]
    have h4 := abs_le.1 h3
    rw [exp_log_half (succPos_pos _), h2, succPos_eq (h3.trans (by norm_num))]
    have h5 : 0 < 1 + e * ((c - 1 / 2) / c) := by linarith
    refine ⟨?_, ?_⟩
    · field_simp
    · have h6 := Real.log_le_sub_one_of_pos h5
      have h7 := Real.one_sub_inv_le_log_of_pos h5
      have h8 : (1 + e * ((c - 1 / 2) / c))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h5 two_pos]
        linarith
      rw [abs_le]
      constructor <;> linarith

private theorem abs_parts_sub_le (hR : 0 < R) (hR' : R ≤ 1 / 48) (h : cut y ≠ 0) :
    |parts R y 0 - 1 / 2| ≤ 1 / 10 ∧ |parts R y 1 - 1 / 2| ≤ 1 / 10 := by
  obtain ⟨h1, h2⟩ := abs_lt_of_cut_ne_zero h
  obtain ⟨h3, h4⟩ := abs_lt.1 h1
  obtain ⟨h5, h6⟩ := abs_lt.1 h2
  have h7 : R ^ 2 ≤ 1 / 48 * (1 / 48) := by nlinarith
  rw [parts_zero, parts_one, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg R]

/-- The parts after the motion, not yet divided by their sum. -/
private theorem exp_rates_mul_parts (hR : 0 < R) (hR' : R ≤ 1 / 48) (hs : |s| ≤ 2) :
    (Real.exp (rates R s y 0) ^ 2 * parts R y 0 =
      parts R y 0 - s * cut y * (parts R y 0 - 1 / 2) ∧ |rates R s y 0| ≤ 1) ∧
    Real.exp (rates R s y 1) ^ 2 * parts R y 1 =
      parts R y 1 + s * cut y * (parts R y 1 - 1 / 2) ∧ |rates R s y 1| ≤ 1 := by
  have he : |s * cut y| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (cut_mem y).1]
    exact (mul_le_of_le_one_right (abs_nonneg s) (cut_mem y).2).trans hs
  have h (j : Fin 3) (hj : cut y ≠ 0 → |parts R y j - 1 / 2| ≤ 1 / 10) :
      s * cut y = 0 ∨ |parts R y j - 1 / 2| ≤ 1 / 10 := by
    by_cases h1 : cut y = 0
    · exact Or.inl (by rw [h1, mul_zero])
    · exact Or.inr (hj h1)
  have h0 := exp_log_succPos_mul (c := parts R y 0) (e := -(s * cut y)) (by rwa [abs_neg])
    ((h 0 fun h1 => (abs_parts_sub_le hR hR' h1).1).imp_left neg_eq_zero.2)
  have h1 := exp_log_succPos_mul he (h 1 fun h1 => (abs_parts_sub_le hR hR' h1).2)
  refine ⟨?_, h1⟩
  rw [neg_mul, neg_mul, ← sub_eq_add_neg] at h0
  exact h0

private theorem sum_parts (R : ℝ) (y : ℝ × ℝ) : ∑ j, parts R y j = 1 := by
  rw [Fin.sum_univ_three]
  simp [parts]
  ring

private theorem den_eq (hR : 0 < R) (hR' : R ≤ 1 / 48) (hs : |s| ≤ 2) :
    den (s * R, R) y = 1 + s * cut y * (R ^ 2 * y.2 - 2 * R * y.1) := by
  have h0 : cut y * (s * R * (R * y.2 - 2 * y.1)) = s * cut y * (R ^ 2 * y.2 - 2 * R * y.1) := by
    ring
  rw [den, h0, succPos_eq]
  rcases eq_or_ne (cut y) 0 with h | h
  · rw [h]
    norm_num
  · obtain ⟨h1, h2⟩ := abs_parts_sub_le hR hR' h
    have h3 : R ^ 2 * y.2 - 2 * R * y.1 = (parts R y 1 - 1 / 2) - (parts R y 0 - 1 / 2) := by
      rw [parts_zero, parts_one]
      ring
    rw [h3, abs_mul, abs_mul, abs_of_nonneg (cut_mem y).1]
    have h4 := abs_sub (parts R y 1 - 1 / 2) (parts R y 0 - 1 / 2)
    have h5 : |s| * cut y ≤ 2 := (mul_le_of_le_one_right (abs_nonneg s) (cut_mem y).2).trans hs
    have h6 : 0 ≤ |s| * cut y := mul_nonneg (abs_nonneg s) (cut_mem y).1
    nlinarith [abs_nonneg (parts R y 1 - 1 / 2 - (parts R y 0 - 1 / 2))]

/-- **The parts move along the family of diffeomorphisms of the plane.** -/
private theorem parts_add_shift (hR : 0 < R) (hR' : R ≤ 1 / 48) (hs : |s| ≤ 2) (j : Fin 3) :
    parts R (y + shift (s * R, R) y) j =
      Real.exp (rates R s y j) ^ 2 * parts R y j / den (s * R, R) y := by
  have hd := den_eq (y := y) hR hR' hs
  have h0 : den (s * R, R) y ≠ 0 := (succPos_pos _).ne'
  obtain ⟨⟨h1, -⟩, h2, -⟩ := exp_rates_mul_parts (y := y) hR hR' hs
  have h3 : Real.exp (rates R s y 2) ^ 2 * parts R y 2 = parts R y 2 := by
    simp [rates]
  set d := den (s * R, R) y with hdd
  have h4 : y + shift (s * R, R) y = ((y.1 + s * R * cut y * y.2 / 2) / d, y.2 / d) := by
    rw [shift, ← hdd]
    ext <;> simp
  rw [h4]
  fin_cases j
  · refine Eq.trans (b := parts R _ 0) rfl (Eq.trans ?_ (congrArg (· / d) h1.symm))
    rw [parts_zero, parts_zero]
    field_simp
    rw [hd]
    ring
  · refine Eq.trans (b := parts R _ 1) rfl (Eq.trans ?_ (congrArg (· / d) h2.symm))
    rw [parts_one, parts_one]
    field_simp
    rw [hd]
    ring
  · exact (mul_div_assoc (R ^ 2) y.2 d).symm.trans (congrArg (· / d) h3.symm)

private theorem sum_exp_rates_mul_parts (hR : 0 < R) (hR' : R ≤ 1 / 48) (hs : |s| ≤ 2) :
    ∑ j, Real.exp (rates R s y j) ^ 2 * parts R y j = den (s * R, R) y := by
  have h0 : den (s * R, R) y ≠ 0 := (succPos_pos _).ne'
  have h1 := sum_parts R (y + shift (s * R, R) y)
  simp only [parts_add_shift hR hR' hs, ← Finset.sum_div] at h1
  exact (div_eq_one_iff_eq h0).1 h1

/-- The place in the plane of a point of the projective plane. -/
private def place (R : ℝ) (p : ProjectivePlane) : ℝ × ℝ :=
  ((1 / 2 - share 1 p) / R, share 2 p / R ^ 2)

private theorem contMDiff_place (R : ℝ) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ × ℝ) ∞ (place R) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((1 / 2 - x.1) / R, x.2 / R ^ 2) := by fun_prop
  exact h1.contMDiff.comp ((contMDiff_share 1).prodMk_space (contMDiff_share 2))

private theorem parts_place (hR : R ≠ 0) (p : ProjectivePlane) (j : Fin 3) :
    parts R (place R p) j = share j p := by
  have h1 := sum_parts R (place R p)
  have h2 := sum_share p
  rw [Fin.sum_univ_three] at h1 h2
  have h3 : parts R (place R p) 1 = share 1 p := by
    rw [parts_one, place]
    field_simp
    ring
  have h4 : parts R (place R p) 2 = share 2 p := by
    show R ^ 2 * (share 2 p / R ^ 2) = _
    field_simp
  have h5 : parts R (place R p) 0 = share 0 p := by linarith
  fin_cases j
  exacts [h5, h3, h4]

private theorem eq_of_parts_eq (hR : R ≠ 0) {y y' : ℝ × ℝ} (h : ∀ j, parts R y j = parts R y' j) :
    y = y' := by
  have h1 := h 1
  have h2 : R ^ 2 * y.2 = R ^ 2 * y'.2 := h 2
  rw [parts_one, parts_one, sub_right_inj] at h1
  exact Prod.ext (mul_left_cancel₀ hR h1) (mul_left_cancel₀ (pow_ne_zero 2 hR) h2)

/-- The motion of the projective plane over the motion of the parts. -/
private theorem place_monomial_rates (hR : 0 < R) (hR' : R ≤ 1 / 48) (hs : |s| ≤ 2)
    (p : ProjectivePlane) : place R (monomial (Equiv.refl _) (rates R s (place R p)) p) =
      place R p + shift (s * R, R) (place R p) := by
  refine eq_of_parts_eq hR.ne' fun j => ?_
  rw [parts_place hR.ne', parts_add_shift hR hR' hs, share_monomial]
  simp only [Equiv.refl_apply, ← parts_place hR.ne' p, sum_exp_rates_mul_parts hR hR' hs]

/-- The inverse of the motion. -/
private theorem place_monomial_neg_rates (hR : 0 < R) (hR' : R ≤ 1 / 48) (hs : |s| ≤ 2)
    {p : ProjectivePlane} (h : place R p = y + shift (s * R, R) y) :
    place R (monomial (Equiv.refl _) (fun j => -rates R s y j) p) = y := by
  have h0 : den (s * R, R) y ≠ 0 := (succPos_pos _).ne'
  have h1 (j : Fin 3) : Real.exp (-rates R s y j) ^ 2 * share j p =
      parts R y j / den (s * R, R) y := by
    rw [← parts_place hR.ne', h, parts_add_shift hR hR' hs, Real.exp_neg]
    field_simp
  refine eq_of_parts_eq hR.ne' fun j => ?_
  rw [parts_place hR.ne', share_monomial]
  simp only [Equiv.refl_apply, h1, ← Finset.sum_div, sum_parts]
  field_simp

/-- A smooth bounded function which is the identity between `-1` and `1`. -/
private def clamp (s : ℝ) : ℝ := s * Real.smoothTransition ((4 - s ^ 2) / 3)

private theorem contDiff_clamp : ContDiff ℝ ∞ clamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

private theorem abs_clamp_le (s : ℝ) : |clamp s| ≤ 2 := by
  rw [clamp, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  rcases le_or_gt |s| 2 with h | h
  · exact (mul_le_of_le_one_right (abs_nonneg s) (Real.smoothTransition.le_one _)).trans h
  · rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    · exact two_pos.le
    · rw [← sq_abs]
      nlinarith

private theorem clamp_eq (h : |s| ≤ 1) : clamp s = s := by
  rw [clamp, Real.smoothTransition.one_of_one_le, mul_one]
  rw [← sq_abs]
  nlinarith [abs_nonneg s]


private theorem contMDiff_monomial_place {f : ℝ × (ℝ × ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (R : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun q : ℝ × ProjectivePlane =>
      monomial (Equiv.refl _) (f (q.1, place R q.2)) q.2 := by
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞
      fun q : ℝ × ProjectivePlane => (q.1, place R q.2) :=
    contMDiff_fst.prodMk_space ((contMDiff_place R).comp contMDiff_snd)
  have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun q : ℝ × ProjectivePlane => f (q.1, place R q.2) := hf.contMDiff.comp h4
  exact (contMDiff_monomial _).comp (h5.prodMk contMDiff_snd)

/-- Two families of maps which are inverse to each other are diffeomorphisms. -/
private theorem exists_diffeomorph {f g : ℝ → ProjectivePlane → ProjectivePlane}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry f))
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry g)) (h : ∀ s p, g s (f s p) = p)
    (h' : ∀ s p, f s (g s p) = p) : ∃ κ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane,
      ∀ s p, κ s p = f s p ∧ (κ s).symm p = g s p :=
  ⟨fun s => ⟨⟨f s, g s, h s, h' s⟩, hf.comp (contMDiff_const.prodMk contMDiff_id),
    hg.comp (contMDiff_const.prodMk contMDiff_id)⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The motion of the projective plane near the middle circle of latitude. -/
private theorem exists_motion : ∃ R > 0, R ≤ 1 / 48 ∧
    ∃ κ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun q : ℝ × ProjectivePlane => κ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
        (fun q : ℝ × ProjectivePlane => (κ q.1).symm q.2) ∧
      ∀ s p, κ s p = monomial (Equiv.refl _) (rates R (clamp s) (place R p)) p := by
  obtain ⟨R, hR, hR', h⟩ := exists_isSupportedFamily
  obtain ⟨h1, -, ⟨Θ, h2, h3⟩, -⟩ := h clamp contDiff_clamp (zero_mul _) abs_clamp_le
  let f (s : ℝ) (p : ProjectivePlane) : ProjectivePlane :=
    monomial (Equiv.refl _) (rates R (clamp s) (place R p)) p
  let g (s : ℝ) (p : ProjectivePlane) : ProjectivePlane :=
    monomial (Equiv.refl _) (fun j => -rates R (clamp s) (Θ s (place R p)) j) p
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry f) :=
    contMDiff_monomial_place (f := fun z => rates R (clamp z.1) z.2) ((contDiff_rates R).comp
      ((contDiff_clamp.comp contDiff_fst).prodMk contDiff_snd)) R
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry g) :=
    contMDiff_monomial_place (f := fun z => -rates R (clamp z.1) (Θ z.1 z.2))
      ((contDiff_rates R).comp ((contDiff_clamp.comp contDiff_fst).prodMk h2)).neg R
  have h4 (s : ℝ) (p : ProjectivePlane) : g s (f s p) = p := by
    show monomial _ (fun j => -rates R (clamp s) (Θ s (place R (monomial _ _ p))) j)
      (monomial _ _ p) = p
    rw [place_monomial_rates hR hR' (abs_clamp_le s), (h3 s _).1, monomial_monomial]
    simp only [Equiv.refl_apply, neg_add_cancel, Equiv.refl_trans]
    exact monomial_refl
  have h5 (s : ℝ) (p : ProjectivePlane) : f s (g s p) = p := by
    show monomial _ (rates R (clamp s) (place R (monomial _ _ p))) (monomial _ _ p) = p
    rw [place_monomial_neg_rates hR hR' (abs_clamp_le s) (h3 s _).2.symm, monomial_monomial]
    simp only [Equiv.refl_apply, add_neg_cancel, Equiv.refl_trans]
    exact monomial_refl
  obtain ⟨κ, hκ⟩ := exists_diffeomorph hf hg h4 h5
  exact ⟨R, hR, hR', κ, hf.congr fun q => (hκ q.1 q.2).1, hg.congr fun q => (hκ q.1 q.2).2,
    fun s p => (hκ s p).1⟩

/-- The logarithms of the factors which carry the middle circle of latitude to the circle `t`. -/
def latitudeRate (t : ℝ) : Fin 3 → ℝ :=
  ![Real.log (1 - t) / 2, Real.log t / 2, Real.log (2 * t * (1 - t)) / 2]

private theorem contDiffOn_latitudeRate : ContDiffOn ℝ ∞ latitudeRate (Ioo 0 1) := by
  intro t ht
  have h1 : (1 - t) ≠ 0 := (sub_pos.2 ht.2).ne'
  have h2 : 2 * t * (1 - t) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ht.1.ne') h1
  refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.2 fun j => ?_)
  fin_cases j
  · exact ((contDiffAt_const.sub contDiffAt_id).log h1).div_const 2
  · exact (contDiffAt_id.log ht.1.ne').div_const 2
  · exact (((contDiffAt_const.mul contDiffAt_id).mul (contDiffAt_const.sub contDiffAt_id)).log
      h2).div_const 2

section Latitude

variable {t : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The homogeneous coordinates of a point near a circle of latitude. -/
private theorem exists_latitudeMap_eq (ht : t ∈ Ioo 0 1) (hv : ‖v.2‖ < 1 / 8) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ a = t - latitudeScale t * v.2 0 ∧
      c = 1 - a - latitudeScale t * (v.2 1 ^ 2 + v.2 2 ^ 2) ∧
      ∃ h, latitudeMap t v = mk ⟨![(√c : ℂ), √a * Complex.exp (2 * v.1 * Complex.I),
        √(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I)], h⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := exists_latitudeMap_eq_mk ht hv v.1 rfl rfl rfl
  refine ⟨_, _, h1, h2, rfl, rfl, ?_⟩
  have h5 := (Real.sqrt_pos.2 (add_pos h1 h2)).ne'
  have h6 (ρ b : ℝ) (hρ : ρ ≠ 0) : (ρ * (b / ρ : ℝ) : ℂ) = b := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hρ]
  simp only [h6 _ _ h5] at h3 h4
  exact ⟨h3, h4⟩

/-- The parts of the coordinates near a circle of latitude. -/
private theorem share_latitudeMap (ht : t ∈ Ioo 0 1) (hv : ‖v.2‖ < 1 / 8) :
    share 1 (latitudeMap t v) = t - latitudeScale t * v.2 0 ∧
      share 2 (latitudeMap t v) = latitudeScale t * (v.2 1 ^ 2 + v.2 2 ^ 2) := by
  obtain ⟨a, c, ha, hc, ha', hc', h, h1⟩ := exists_latitudeMap_eq ht hv
  have hl : 0 < latitudeScale t := mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)
  have e1 : ‖Complex.exp (2 * v.1 * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have e2 : ‖(√a * Complex.exp (2 * v.1 * Complex.I) : ℂ)‖ ^ 2 = a := by
    rw [norm_mul, e1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha.le]
  have e3 : ‖(√(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I) : ℂ)‖ ^ 2 =
      latitudeScale t * (v.2 1 ^ 2 + v.2 2 ^ 2) := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hl.le,
      Complex.sq_norm, Complex.normSq_add_mul_I]
    ring
  have e4 : ‖(√c : ℂ)‖ ^ 2 = c := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc.le]
  have h2 : ∑ j, ‖![(√c : ℂ), √a * Complex.exp (2 * v.1 * Complex.I),
      √(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I)] j‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) e4 e2) e3).trans ?_
    rw [hc']
    ring
  rw [h1, share_mk h h2, share_mk h h2]
  exact ⟨e2.trans ha', e3⟩

/-- The phases of the coordinates do not depend on the latitude. -/
private theorem exists_latitudeMap_eq_monomial (ht : t ∈ Ioo 0 1) (hv : ‖v.2‖ < 1 / 8) :
    ∃ r, latitudeMap t v = monomial (Equiv.refl _) r (latitudeMap (1 / 2) v) := by
  obtain ⟨a, c, ha, hc, -, -, h, h1⟩ := exists_latitudeMap_eq ht hv
  obtain ⟨a', c', ha', hc', -, -, h', h1'⟩ :=
    exists_latitudeMap_eq (t := 1 / 2) (by norm_num) hv
  have hl : 0 < latitudeScale t := mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)
  have hl' : 0 < latitudeScale (1 / 2) := by norm_num [latitudeScale]
  have e (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (Real.exp (Real.log (√x / √y)) : ℂ) * √y = √x := by
    have h2 := Real.sqrt_pos.2 hy
    rw [Real.exp_log (div_pos (Real.sqrt_pos.2 hx) h2), ← Complex.ofReal_mul,
      div_mul_cancel₀ _ h2.ne']
  refine ⟨![Real.log (√c / √c'), Real.log (√a / √a'),
    Real.log (√(latitudeScale t) / √(latitudeScale (1 / 2)))], ?_⟩
  rw [h1, h1']
  refine congrArg mk (Subtype.ext (funext fun j => ?_))
  fin_cases j
  · exact (e c c' hc hc').symm
  · exact (congrArg (· * Complex.exp (2 * v.1 * Complex.I)) (e a a' ha ha').symm).trans
      (mul_assoc _ _ _)
  · exact (congrArg (· * (v.2 2 + v.2 1 * Complex.I : ℂ)) (e _ _ hl hl').symm).trans
      (mul_assoc _ _ _)

/-- The angle along a circle of latitude. -/
theorem direction_pairing_latitudeMap (ht : t ∈ Ioo 0 1) (hv : ‖v.2‖ < 1 / 8) :
    direction (pairing (latitudeMap t v) (1, 0)) = Circle.exp (2 * v.1) := by
  obtain ⟨a, c, ha, hc, -, -, h, h1⟩ := exists_latitudeMap_eq ht hv
  rw [h1]
  generalize hx : ![(√c : ℂ), √a * Complex.exp (2 * v.1 * Complex.I),
    √(latitudeScale t) * (v.2 2 + v.2 1 * Complex.I)] = x at h ⊢
  have h0 : x 0 = √c := hx ▸ rfl
  have h2 : x 1 = √a * Complex.exp (2 * v.1 * Complex.I) := hx ▸ rfl
  have h3 : pairing (mk ⟨x, h⟩) (1, 0) = x 1 * conj (x 0) / ∑ l, x l * conj (x l) := rfl
  have h4 : ∑ l, x l * conj (x l) = (∑ l, ‖x l‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Complex.mul_conj', Complex.ofReal_pow]
  have h5 : 0 < ∑ l, ‖x l‖ ^ 2 := Finset.sum_pos' (fun l _ => by positivity) ⟨0, Finset.mem_univ _,
    pow_pos (norm_pos_iff.2 (h0 ▸ Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne')) 2⟩
  rw [h3, h4, h2, h0, Complex.conj_ofReal, ← direction_real_mul (r := √a * √c / ∑ l, ‖x l‖ ^ 2)
    (by positivity) (Circle.exp (2 * v.1)), Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The distance from the middle circle of latitude. -/
theorem norm_sq_eq_share (hv : ‖v.2‖ < 1 / 8) : ‖v.2‖ ^ 2 =
    (1 / 2 - share 1 (latitudeMap (1 / 2) v)) ^ 2 + share 2 (latitudeMap (1 / 2) v) := by
  obtain ⟨h1, h2⟩ := share_latitudeMap (t := 1 / 2) (by norm_num) hv
  rw [h1, h2, show latitudeScale (1 / 2) = 1 by norm_num [latitudeScale],
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

/-- **The tube about the middle circle of latitude** in homogeneous coordinates. -/
theorem latitudeMap_image_eq {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1 / 8) :
    latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r} =
      {p | (1 / 2 - share 1 p) ^ 2 + share 2 p ≤ r ^ 2} := by
  have hl : latitudeScale (1 / 2) = 1 := by norm_num [latitudeScale]
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (norm_sq_eq_share (lt_of_le_of_lt hv hr)).ge.trans (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  · intro hp
    obtain ⟨x, hx, rfl, h1⟩ := exists_unit p
    rw [mem_ofPred_eq, share_mk hx h1, share_mk hx h1] at hp
    have h2 : r ^ 2 < 1 / 64 := by nlinarith
    rw [Fin.sum_univ_three] at h1
    have h3 := abs_lt_of_sq_lt_sq (a := 1 / 2 - ‖x 1‖ ^ 2) (b := 1 / 8)
      (by nlinarith [sq_nonneg ‖x 2‖]) (by norm_num)
    have h4 := abs_lt.1 h3
    have h5 : 0 < ‖x 0‖ := by
      refine (norm_nonneg _).lt_of_ne' fun h5 => ?_
      rw [h5] at h1
      nlinarith [sq_nonneg (1 / 2 - ‖x 1‖ ^ 2)]
    have h0' : x 0 ≠ 0 := norm_pos_iff.1 h5
    set ζ := ‖x 0‖ / x 0 * x 2 with hζ
    have h6 : ‖ζ‖ = ‖x 2‖ := by
      rw [hζ, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self h5.ne', one_mul]
    have h7 : ζ.im ^ 2 + ζ.re ^ 2 = ‖x 2‖ ^ 2 := by
      rw [← h6, Complex.sq_norm, Complex.normSq_apply]
      ring
    let v : ℝ × EuclideanSpace ℝ (Fin 3) := ((x 1 / x 0).arg / 2, !₂[1 / 2 - ‖x 1‖ ^ 2, ζ.im, ζ.re])
    have h8 : ‖v.2‖ ≤ r := by
      refine le_of_sq_le_sq ?_ h0
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]
      exact (congrArg (_ + ·) h7).trans_le hp
    refine ⟨v, h8, ?_⟩
    obtain ⟨a, c, -, -, ha, hc, h9, h10⟩ := exists_latitudeMap_eq (t := 1 / 2) (by norm_num)
      (h8.trans_lt hr)
    have ha' : a = ‖x 1‖ ^ 2 := by
      rw [ha, hl, one_mul]
      exact sub_sub_cancel _ _
    have hc' : √c = ‖x 0‖ := by
      rw [hc, ha', hl, one_mul, ← Real.sqrt_sq h5.le]
      exact congrArg Real.sqrt ((congrArg (1 - ‖x 1‖ ^ 2 - ·) h7).trans (by linarith))
    refine h10.trans (mk_eq_mk_iff.2 ⟨‖x 0‖ / x 0, funext fun j => ?_⟩)
    fin_cases j
    · exact (div_mul_cancel₀ _ h0').trans (congrArg _ hc'.symm)
    · have h11 := Complex.norm_mul_exp_arg_mul_I (x 1 / x 0)
      have h12 : (2 : ℂ) * v.1 * Complex.I = (x 1 / x 0).arg * Complex.I := by
        push_cast [v]
        ring
      have h13 : √a = ‖x 1‖ := by rw [ha', Real.sqrt_sq (norm_nonneg _)]
      have h14 : ‖x 0‖ * ‖x 1 / x 0‖ = ‖x 1‖ := by rw [norm_div, mul_div_cancel₀ _ h5.ne']
      refine Eq.trans (b := ‖x 0‖ * (x 1 / x 0)) ((div_mul_eq_mul_div _ _ _).trans
        (mul_div_assoc _ _ _)) (((congrArg ((‖x 0‖ : ℂ) * ·) h11.symm).trans ?_).trans
          (congrArg₂ (fun (s : ℝ) z => (s : ℂ) * z) h13.symm (congrArg Complex.exp h12.symm)))
      rw [← mul_assoc, ← Complex.ofReal_mul, h14]
    · refine Eq.trans (b := ζ) rfl (Eq.trans ?_ (congrArg (fun r : ℝ => (√r : ℂ) * _) hl.symm))
      simp [v]

end Latitude

/-- **The circles of latitude are moved into each other**, with the coordinates of their tubes.  The
maps `κ` do not depend much on the circle. -/
theorem exists_latitudeMotion : ∃ R > 0, R < 1 / 8 ∧
    ∃ ψ κ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun q : ℝ × ProjectivePlane => ψ q.1 q.2)
        (Ioo 0 1 ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
        (fun q : ℝ × ProjectivePlane => (ψ q.1).symm q.2) (Ioo 0 1 ×ˢ univ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), ‖v.2‖ ≤ R →
        ψ t (latitudeMap (1 / 2) v) = latitudeMap t v) ∧
      (∀ t p, ψ t p = monomial (Equiv.refl _) (latitudeRate t) (κ t p)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun q : ℝ × ProjectivePlane => κ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
        (fun q : ℝ × ProjectivePlane => (κ q.1).symm q.2) ∧
      ∃ r : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ, (∀ t x j, |r t x j| ≤ 1) ∧
        ∀ t p, κ t p = monomial (Equiv.refl _) (r t fun j => share j p) p := by
  obtain ⟨R, hR, hR', κ, h1, h2, h3⟩ := exists_motion
  have h4 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q : ℝ × ProjectivePlane => latitudeRate q.1) (Ioo 0 1 ×ˢ univ) :=
    contDiffOn_latitudeRate.contMDiffOn.comp contMDiffOn_fst fun q hq => hq.1
  have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × ProjectivePlane => 1 - 2 * q.1 :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
  have h6 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
      fun q : ℝ × ProjectivePlane => κ (1 - 2 * q.1) q.2 := h1.comp (h5.prodMk contMDiff_snd)
  refine ⟨R, hR, hR'.trans_lt (by norm_num), fun t =>
    (κ (1 - 2 * t)).trans (monomialDiffeomorph (Equiv.refl _) (latitudeRate t)),
    fun t => κ (1 - 2 * t), ?_, ?_, ?_, fun t p => rfl, h6, h2.comp (h5.prodMk contMDiff_snd), ?_⟩
  · exact (contMDiff_monomial (Equiv.refl _)).comp_contMDiffOn (h4.prodMk h6.contMDiffOn)
  · have h6 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
        (fun q : ℝ × ProjectivePlane => monomial (Equiv.refl _) (-latitudeRate q.1) q.2)
        (Ioo 0 1 ×ˢ univ) :=
      (contMDiff_monomial (Equiv.refl _)).comp_contMDiffOn
        ((contDiff_neg.contMDiff.comp_contMDiffOn h4).prodMk contMDiffOn_snd)
    exact h2.comp_contMDiffOn (h5.contMDiffOn.prodMk h6)
  · intro t ht v hv
    have hs : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv' : ‖v.2‖ < 1 / 8 := hv.trans_lt (hR'.trans_lt (by norm_num))
    obtain ⟨h6, h7⟩ := share_latitudeMap ht hv'
    obtain ⟨h8, h9⟩ := share_latitudeMap (t := 1 / 2) (by norm_num) hv'
    obtain ⟨r, h10⟩ := exists_latitudeMap_eq_monomial ht hv'
    set p := latitudeMap (1 / 2) v
    have hl : latitudeScale (1 / 2) = 1 := by norm_num [latitudeScale]
    rw [hl, one_mul] at h8 h9
    have hp : place R p = (v.2 0 / R, (v.2 1 ^ 2 + v.2 2 ^ 2) / R ^ 2) := by
      rw [place, h8, h9, sub_sub_cancel]
    have hc : cut (place R p) = 1 := by
      have h11 : ‖v.2‖ ^ 2 = v.2 0 ^ 2 + v.2 1 ^ 2 + v.2 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h12 : v.2 0 ^ 2 + (v.2 1 ^ 2 + v.2 2 ^ 2) ≤ R ^ 2 := by
        nlinarith [norm_nonneg v.2]
      have h13 : (v.2 0 / R) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        nlinarith [sq_nonneg (v.2 1), sq_nonneg (v.2 2)]
      have h14 : (v.2 1 ^ 2 + v.2 2 ^ 2) / R ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (v.2 0)]
      have h15 : 0 ≤ (v.2 1 ^ 2 + v.2 2 ^ 2) / R ^ 2 := by positivity
      refine cut_eq_one ?_
      rw [hp]
      nlinarith
    obtain ⟨⟨h11, -⟩, h12, -⟩ := exp_rates_mul_parts (y := place R p) hR hR'
      (abs_clamp_le (1 - 2 * t))
    rw [hc, mul_one, clamp_eq hs] at h11 h12
    simp only [parts_place hR.ne'] at h11 h12
    have h13 := sum_share p
    have h14 := sum_share (latitudeMap t v)
    rw [Fin.sum_univ_three] at h13 h14
    have key (j : Fin 3) : Real.exp ((latitudeRate t + rates R (1 - 2 * t) (place R p)) j) ^ 2 *
        share j p = share j (latitudeMap t v) / 2 := by
      have ht' := sub_pos.2 ht.2
      rw [Pi.add_apply, Real.exp_add, mul_pow, mul_assoc]
      fin_cases j
      · refine (congrArg₂ (· * ·) (exp_log_half ht') h11).trans ?_
        have h15 : share 0 (latitudeMap t v) = 1 - (t - latitudeScale t * v.2 0) -
          latitudeScale t * (v.2 1 ^ 2 + v.2 2 ^ 2) := by linarith
        have h16 : share 0 p = 1 - (1 / 2 - v.2 0) - (v.2 1 ^ 2 + v.2 2 ^ 2) := by linarith
        refine Eq.trans ?_ (congrArg (· / 2) h15.symm)
        rw [h16, latitudeScale]
        ring
      · refine (congrArg₂ (· * ·) (exp_log_half ht.1) h12).trans ?_
        refine Eq.trans ?_ (congrArg (· / 2) h6.symm)
        rw [h8, latitudeScale]
        ring
      · refine (congrArg₂ (· * ·) (exp_log_half (mul_pos (mul_pos two_pos ht.1) ht'))
          (congrArg₂ (· * ·) (by simp [rates] : _ = (1 : ℝ)) h9)).trans ?_
        refine Eq.trans ?_ (congrArg (· / 2) h7.symm)
        rw [latitudeScale]
        ring
    show monomial _ _ (κ _ p) = _
    rw [h3, clamp_eq hs, h10]
    refine monomial_monomial.trans (monomial_eq_of_share_eq (e := Equiv.refl _)
      (r := latitudeRate t + rates R (1 - 2 * t) (place R p)) fun j => ?_)
    rw [← h10, share_monomial]
    refine (congrArg₂ (· / ·) (key j) (Finset.sum_congr rfl fun l _ => key l)).trans ?_
    rw [← Finset.sum_div, sum_share]
    field_simp
  · refine ⟨fun t x => rates R (clamp (1 - 2 * t)) ((1 / 2 - x 1) / R, x 2 / R ^ 2),
      fun t x j => ?_, fun t p => h3 _ p⟩
    obtain ⟨⟨-, h6⟩, -, h7⟩ := exp_rates_mul_parts (y := ((1 / 2 - x 1) / R, x 2 / R ^ 2)) hR hR'
      (abs_clamp_le (1 - 2 * t))
    fin_cases j
    exacts [h6, h7, abs_zero.trans_le zero_le_one]

end FurtherProofs.InstantonKnot.Circuit
