/-
The Lobachevsky identity at a truncated vertex of a tetrahedron with one ideal vertex.
-/
import Canon.Lemmas.Hyperbolic.RadialPolygon
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.OneIdealVertexVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The terms of one truncated vertex

In the vertical projection from the ideal vertex, a truncated vertex with polar point `A`,
`R = |A| > 1`, contributes for each of its two sides three right triangle terms.  Each of these
halves has derivative `¼ φ' log (R² - 1)` in `R`, `φ` being the angle between `A` and the side,
and the sum of the two agrees with the expression of the vertical edge with dihedral angle
`φ + φ'`.

* `Hyperbolic.halfCornerTerm`: the three terms of one half.
* `Hyperbolic.halfCornerTerm_add`: two halves make `Hyperbolic.verticalEdgeTerm`.
-/

noncomputable section

open Real Filter Set Topology

namespace Hyperbolic

/-- The angle at the vertex `A`, `|A| = R`, between the line through the centre and a side at
signed distance `cos b` from the centre. -/
def sideAngle (b R : ℝ) : ℝ := arctan (cos b / √(R ^ 2 - cos b ^ 2))

/-- The three terms of one half of a truncated vertex: the triangles on the radical line seen from
`A` and from the centre, and the triangle on the side seen from the centre. -/
def halfCornerTerm (b R : ℝ) : ℝ :=
  rightTriangleTerm (π / 2 - arctan √(R ^ 2 - 1)) (sideAngle b R) +
    rightTriangleTerm (arctan √(R ^ 2 - 1))
      (arctan (cos b * (R ^ 2 - 1) / √(R ^ 2 - cos b ^ 2))) +
    rightTriangleTerm b (arctan (sin b ^ 2 / (√(R ^ 2 - cos b ^ 2) * cos b)))

namespace CornerAngles

/-- The product of the two sines in a right triangle term. -/
theorem sin_add_mul_sin_sub {d φ : ℝ} (hφ : cos φ ≠ 0) :
    sin (d + φ) * sin (d - φ) = cos φ ^ 2 * (1 - cos d ^ 2 * (1 + tan φ ^ 2)) := by
  rw [sin_add, sin_sub, tan_eq_sin_div_cos]
  field_simp
  linear_combination (cos φ ^ 2) * sin_sq_add_cos_sq d

/-- The derivative of a right triangle term. -/
theorem hasDerivAt_rightTriangleTerm {d φ : ℝ → ℝ} {d' φ' x t k X : ℝ} (hd : HasDerivAt d d' x)
    (hφ : HasDerivAt φ φ' x) (hc : cos (φ x) ≠ 0) (ht : tan (φ x) = t) (hk : cos (d x) = k)
    (hX : 1 - k ^ 2 * (1 + t ^ 2) = X) (hX0 : X ≠ 0) :
    sin (d x + φ x) ≠ 0 ∧ sin (d x - φ x) ≠ 0 ∧
    HasDerivAt (fun y => rightTriangleTerm (d y) (φ y)) ((-(φ' * log X) +
      d' * (log (2 * sin (d x - φ x)) - log (2 * sin (d x + φ x)))) / 4) x := by
  have hprod : sin (d x + φ x) * sin (d x - φ x) = cos (φ x) ^ 2 * X := by
    rw [sin_add_mul_sin_sub hc, ht, hk, hX]
  have hne : sin (d x + φ x) * sin (d x - φ x) ≠ 0 :=
    hprod ▸ mul_ne_zero (pow_ne_zero 2 hc) hX0
  obtain ⟨hp, hm⟩ := mul_ne_zero_iff.1 hne
  refine ⟨hp, hm, ?_⟩
  have h1 : HasDerivAt (fun y => lobachevsky (d y + φ y))
      (-log (2 * sin (d x + φ x)) * (d' + φ')) x :=
    HasDerivAt.comp (h₂ := lobachevsky) x (hasDerivAt_lobachevsky_log hp) (hd.add hφ)
  have h2 : HasDerivAt (fun y => lobachevsky (d y - φ y))
      (-log (2 * sin (d x - φ x)) * (d' - φ')) x :=
    HasDerivAt.comp (h₂ := lobachevsky) x (hasDerivAt_lobachevsky_log hm) (hd.sub hφ)
  have h3 : HasDerivAt (fun y => lobachevsky (π / 2 - φ y))
      (-log (2 * sin (π / 2 - φ x)) * -φ') x :=
    HasDerivAt.comp (h₂ := lobachevsky) x (hasDerivAt_lobachevsky_log (by rwa [sin_pi_div_two_sub]))
      (hφ.const_sub (π / 2))
  refine (((h1.sub h2).add (h3.const_mul 2)).div_const 4).congr_deriv ?_
  have hlog : log X = log (2 * sin (d x + φ x)) + log (2 * sin (d x - φ x)) -
      2 * log (2 * sin (π / 2 - φ x)) := by
    have hX' : X = sin (d x + φ x) * sin (d x - φ x) / cos (φ x) ^ 2 := by
      rw [hprod, mul_div_cancel_left₀ X (pow_ne_zero 2 hc)]
    rw [hX', sin_pi_div_two_sub, log_div hne (pow_ne_zero 2 hc), log_mul hp hm,
      log_mul two_ne_zero hp, log_mul two_ne_zero hm, log_mul two_ne_zero hc, log_pow]
    push_cast
    ring
  rw [hlog]
  ring

/-- The logarithm of the ratio of the two sines in a right triangle term. -/
theorem log_sub_log_eq {d φ : ℝ} (hd : cos d ≠ 0) (hφ : cos φ ≠ 0)
    (hp : sin (d + φ) ≠ 0) (hm : sin (d - φ) ≠ 0) :
    log (2 * sin (d - φ)) - log (2 * sin (d + φ)) =
      log (tan d - tan φ) - log (tan d + tan φ) := by
  have e1 : tan d + tan φ = sin (d + φ) / (cos d * cos φ) := by
    rw [sin_add, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    field_simp
  have e2 : tan d - tan φ = sin (d - φ) / (cos d * cos φ) := by
    rw [sin_sub, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    field_simp
  rw [e1, e2, log_div hp (mul_ne_zero hd hφ), log_div hm (mul_ne_zero hd hφ),
    log_mul two_ne_zero hp, log_mul two_ne_zero hm]
  ring

/-- A vertex lies further from the centre than every side. -/
theorem sq_sub_cos_sq_pos {R : ℝ} (hR : 1 < R) (b : ℝ) : 0 < R ^ 2 - cos b ^ 2 := by
  nlinarith [cos_sq_le_one b]

/-- The derivative of the side angle. -/
theorem hasDerivAt_sideAngle (b : ℝ) {R : ℝ} (hR : 1 < R) :
    HasDerivAt (sideAngle b) (-(cos b / (√(R ^ 2 - cos b ^ 2) * R))) R := by
  have h0 := sq_sub_cos_sq_pos hR b
  have hp : √(R ^ 2 - cos b ^ 2) ≠ 0 := (sqrt_pos.2 h0).ne'
  have hs := ((hasDerivAt_pow 2 R).sub_const (cos b ^ 2)).sqrt h0.ne'
  refine (((hasDerivAt_const R (cos b)).div hs hp).arctan).congr_deriv ?_
  simp only [Pi.div_apply]
  have hR0 : R ≠ 0 := by linarith
  have hsq := Real.sq_sqrt h0.le
  field_simp
  rw [hsq]
  ring

/-- The derivative of one half. -/
theorem hasDerivAt_halfCornerTerm {b R : ℝ} (hb0 : 0 ≤ b) (hb : b < π) (hR : 1 < R) :
    HasDerivAt (halfCornerTerm b)
      (-(cos b / (√(R ^ 2 - cos b ^ 2) * R)) * log (R ^ 2 - 1) / 4) R := by
  have hR0 : 0 < R := by linarith
  have hr2 : 0 < R ^ 2 - 1 := by nlinarith
  have hfη := (((hasDerivAt_pow 2 R).sub_const 1).sqrt hr2.ne').arctan
  have hφ := hasDerivAt_sideAngle b hR
  rcases eq_or_ne (cos b) 0 with hh | hh
  · have h : halfCornerTerm b = fun _ => 0 := by
      funext y
      simp [halfCornerTerm, sideAngle, hh, rightTriangleTerm_zero]
    rw [h, hh]
    simpa using hasDerivAt_const R (0 : ℝ)
  rcases hb0.eq_or_lt with rfl | hb0
  · simp only [cos_zero, one_pow] at hφ ⊢
    have hs0 : sideAngle 0 R = arctan (√(R ^ 2 - 1))⁻¹ := by simp [sideAngle, one_div]
    have heq : ∀ y ∈ Ioi (1 : ℝ), halfCornerTerm 0 y =
        (lobachevsky (π / 2 - sideAngle 0 y) + lobachevsky (sideAngle 0 y)) / 2 := by
      intro y hy
      have hr : 0 < √(y ^ 2 - 1) := sqrt_pos.2 (by nlinarith [mem_Ioi.1 hy])
      have e1 : sideAngle 0 y = π / 2 - arctan √(y ^ 2 - 1) := by
        rw [sideAngle, cos_zero, one_pow, one_div, arctan_inv_of_pos hr]
      have e2 : (1 : ℝ) * (y ^ 2 - 1) / √(y ^ 2 - 1) = √(y ^ 2 - 1) := by
        rw [one_mul, div_eq_iff hr.ne', ← sq, Real.sq_sqrt (by nlinarith [mem_Ioi.1 hy])]
      simp only [halfCornerTerm, cos_zero, one_pow, sin_zero, e2, e1, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, arctan_zero,
        add_zero, rightTriangleTerm, sub_self, lobachevsky_zero,
        sub_sub_cancel, sub_zero]
      set η := arctan √(y ^ 2 - 1)
      rw [show π / 2 - η + (π / 2 - η) = π - (η + η) by ring, lobachevsky_pi_sub]
      linear_combination (1 / 2 : ℝ) * lobachevsky_pi_div_two
    have hsx : 0 < sideAngle 0 R := by
      rw [hs0, arctan_pos]
      exact inv_pos.2 (sqrt_pos.2 hr2)
    have hsx' : sideAngle 0 R < π / 2 := arctan_lt_pi_div_two _
    have hsin : 0 < sin (sideAngle 0 R) := sin_pos_of_pos_of_lt_pi hsx (by linarith [pi_pos])
    have hcos : 0 < cos (sideAngle 0 R) := cos_arctan_pos _
    have hd1 := (hasDerivAt_lobachevsky_log (θ := π / 2 - sideAngle 0 R)
      (by rw [sin_pi_div_two_sub]; exact hcos.ne')).comp R (hφ.const_sub (π / 2))
    have hd2 := (hasDerivAt_lobachevsky_log hsin.ne').comp R hφ
    refine (((hd1.add hd2).div_const 2).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hR] with y hy using heq y hy
    · have e : log (2 * cos (sideAngle 0 R)) - log (2 * sin (sideAngle 0 R)) =
          log (R ^ 2 - 1) / 2 := by
        have ht : sin (sideAngle 0 R) = (√(R ^ 2 - 1))⁻¹ * cos (sideAngle 0 R) := by
          rw [← div_eq_iff hcos.ne', ← tan_eq_sin_div_cos, hs0, tan_arctan]
        rw [ht, log_mul two_ne_zero hcos.ne', log_mul two_ne_zero (by positivity),
          log_mul (by positivity) hcos.ne', log_inv, log_sqrt hr2.le]
        ring
      rw [sin_pi_div_two_sub]
      linear_combination (-(1 : ℝ) / (√(R ^ 2 - 1) * R) / 2) * e
  have hS : 0 < sin b ^ 2 := by
    have := sin_pos_of_pos_of_lt_pi hb0 hb
    positivity
  set h := cos b with hh_def
  set S := sin b ^ 2 with hS_def
  have hhS : S = 1 - h ^ 2 := sin_sq b
  set φ : ℝ → ℝ := sideAngle b
  set η : ℝ → ℝ := fun y => arctan √(y ^ 2 - 1)
  set ψ : ℝ → ℝ := fun y => arctan (h * (y ^ 2 - 1) / √(y ^ 2 - h ^ 2))
  set χ : ℝ → ℝ := fun y => arctan (S / (√(y ^ 2 - h ^ 2) * h))
  set K : ℝ := if 0 < h then π / 2 else -(π / 2)
  have hsum : ∀ y ∈ Ioi (1 : ℝ), χ y = K - φ y - ψ y := by
    intro y hy
    have hp0 : 0 < y ^ 2 - h ^ 2 := sq_sub_cos_sq_pos hy b
    have hp := sqrt_pos.2 hp0
    have hpsq := Real.sq_sqrt hp0.le
    simp only [χ, ψ, φ, sideAngle, ← hh_def]
    set p := √(y ^ 2 - h ^ 2)
    have hy0 : 0 < y := lt_trans one_pos hy
    have hkey : p ^ 2 - h ^ 2 * (y ^ 2 - 1) = S * y ^ 2 := by rw [hpsq, hhS]; ring
    have hlt : h / p * (h * (y ^ 2 - 1) / p) < 1 := by
      rw [div_mul_div_comm, div_lt_one (by positivity)]
      nlinarith [mul_pos hS (pow_pos hy0 2)]
    have hadd : arctan (h / p) + arctan (h * (y ^ 2 - 1) / p) = arctan (h * p / S) := by
      rw [arctan_add hlt]
      congr 1
      have eN : h / p + h * (y ^ 2 - 1) / p = h * y ^ 2 / p := by ring
      have eD : 1 - h / p * (h * (y ^ 2 - 1) / p) = S * y ^ 2 / p ^ 2 := by
        field_simp
        linear_combination hkey
      rw [eN, eD]
      field_simp
    have hinv : S / (p * h) = (h * p / S)⁻¹ := by rw [inv_div, mul_comm]
    rw [sub_sub, hadd, hinv]
    rcases lt_or_gt_of_ne hh with hn | hpos
    · rw [arctan_inv_of_neg (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hp) hS)]
      simp [K, not_lt.2 hn.le]
    · rw [arctan_inv_of_pos (by positivity)]
      simp [K, hpos]
  have hp0 : 0 < R ^ 2 - h ^ 2 := sq_sub_cos_sq_pos hR b
  have hp := sqrt_pos.2 hp0
  have hpsq := Real.sq_sqrt hp0.le
  have hrsq := Real.sq_sqrt hr2.le
  have hr := sqrt_pos.2 hr2
  set p := √(R ^ 2 - h ^ 2)
  set r := √(R ^ 2 - 1)
  obtain ⟨ψ', hψ⟩ : ∃ ψ', HasDerivAt ψ ψ' R :=
    ⟨_, ((((hasDerivAt_pow 2 R).sub_const 1).const_mul h).div
      (((hasDerivAt_pow 2 R).sub_const (h ^ 2)).sqrt hp0.ne') hp.ne').arctan⟩
  set φ' := -(h / (p * R))
  have hφd : HasDerivAt φ φ' R := hφ
  have hχ : HasDerivAt χ (-φ' - ψ') R := by
    refine (((hφd.const_sub K).sub hψ).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hR] with y hy using hsum y hy
  have hsqR : √(1 + r ^ 2) = R := by
    rw [hrsq, show 1 + (R ^ 2 - 1) = R ^ 2 by ring, sqrt_sq hR0.le]
  have hcη : cos (η R) = 1 / R := by
    show cos (arctan r) = _
    rw [cos_arctan, hsqR]
  have hsη : sin (η R) = r / R := by
    show sin (arctan r) = _
    rw [sin_arctan, hsqR]
  have hpr : p ^ 2 - h ^ 2 * (R ^ 2 - 1) = S * R ^ 2 := by rw [hpsq, hhS]; ring
  have hp2 : p ^ 2 = R ^ 2 - h ^ 2 := hpsq
  obtain ⟨hA1, hA2, hA⟩ := hasDerivAt_rightTriangleTerm (hfη.const_sub (π / 2)) hφd
    (cos_arctan_pos _).ne' (t := h / p) (tan_arctan _) (k := r / R)
    (by rw [cos_pi_div_two_sub]; exact hsη) (X := S / p ^ 2)
    (by rw [div_pow r R, hrsq]; field_simp; rw [hp2, hhS]; ring) (by positivity)
  obtain ⟨hB1, hB2, hB⟩ := hasDerivAt_rightTriangleTerm hfη hψ
    (cos_arctan_pos _).ne' (t := h * (R ^ 2 - 1) / p) (tan_arctan _) (k := 1 / R)
    hcη (X := (R ^ 2 - 1) * S / p ^ 2)
    (by field_simp; rw [hp2, hhS]; ring) (by positivity)
  obtain ⟨hC1, hC2, hC⟩ := hasDerivAt_rightTriangleTerm (hasDerivAt_const R b) hχ
    (cos_arctan_pos _).ne' (t := S / (p * h)) (tan_arctan _) (k := h) rfl
    (X := (R ^ 2 - 1) * S / p ^ 2)
    (by field_simp; rw [hp2, hhS]; ring) (by positivity)
  refine ((hA.add hB).add hC).congr_deriv ?_
  have hratio : log (2 * sin (π / 2 - η R - φ R)) - log (2 * sin (π / 2 - η R + φ R)) =
      log (2 * sin (η R - ψ R)) - log (2 * sin (η R + ψ R)) := by
    have hc1 : cos (π / 2 - η R) ≠ 0 := by rw [cos_pi_div_two_sub, hsη]; positivity
    have hc2 : cos (η R) ≠ 0 := (cos_arctan_pos _).ne'
    rw [log_sub_log_eq (φ := φ R) hc1 (cos_arctan_pos _).ne' hA1 hA2,
      log_sub_log_eq (φ := ψ R) hc2 (cos_arctan_pos _).ne' hB1 hB2, tan_pi_div_two_sub]
    simp only [η, ψ, φ, sideAngle, tan_arctan, ← hh_def]
    have hne : r⁻¹ - h / p ≠ 0 ∧ r⁻¹ + h / p ≠ 0 := by
      have : (r⁻¹ - h / p) * (r⁻¹ + h / p) = S * R ^ 2 / ((R ^ 2 - 1) * p ^ 2) := by
        rw [← hpr, ← hrsq]
        field_simp
        ring
      exact mul_ne_zero_iff.1 (this ▸ (by positivity))
    rw [show r - h * (R ^ 2 - 1) / p = r ^ 2 * (r⁻¹ - h / p) by rw [← hrsq]; field_simp,
      show r + h * (R ^ 2 - 1) / p = r ^ 2 * (r⁻¹ + h / p) by rw [← hrsq]; field_simp,
      log_mul (by positivity) hne.1, log_mul (by positivity) hne.2]
    ring
  rw [hratio, log_div (mul_ne_zero hr2.ne' hS.ne') (by positivity), log_mul hr2.ne' hS.ne',
    log_div hS.ne' (by positivity)]
  ring

/-- The product of the four cosines at a vertex. -/
theorem four_cos_mul (a b c : ℝ) :
    2 * cos ((a + b + c) / 2) * (2 * cos ((a + b - c) / 2)) * (2 * cos ((a - b + c) / 2)) *
        (2 * cos ((a - b - c) / 2)) =
      4 * ((cos a + cos b * cos c) ^ 2 - sin b ^ 2 * sin c ^ 2) := by
  have h1 : 2 * cos ((a + b + c) / 2) * cos ((a - b - c) / 2) = cos a + cos (b + c) := by
    rw [two_mul_cos_mul_cos, add_comm]
    ring_nf
  have h2 : 2 * cos ((a + b - c) / 2) * cos ((a - b + c) / 2) = cos a + cos (b - c) := by
    rw [two_mul_cos_mul_cos, add_comm]
    ring_nf
  calc _ = 4 * ((2 * cos ((a + b + c) / 2) * cos ((a - b - c) / 2)) *
        (2 * cos ((a + b - c) / 2) * cos ((a - b + c) / 2))) := by ring
    _ = _ := by rw [h1, h2, cos_add, cos_sub]; ring

/-- The derivative of the expression of a vertical edge in its angle. -/
theorem hasDerivAt_verticalEdgeTerm {a b c X : ℝ} (hs : sin a ≠ 0) (hX : 0 < X)
    (h : 2 * cos ((a + b + c) / 2) * (2 * cos ((a + b - c) / 2)) * (2 * cos ((a - b + c) / 2)) *
        (2 * cos ((a - b - c) / 2)) = X * (2 * sin a) ^ 2) :
    HasDerivAt (fun y => verticalEdgeTerm y b c) (log X / 4) a := by
  have hne : X * (2 * sin a) ^ 2 ≠ 0 :=
    mul_ne_zero hX.ne' (pow_ne_zero 2 (mul_ne_zero two_ne_zero hs))
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ : ((2 * cos ((a + b + c) / 2) ≠ 0 ∧
      2 * cos ((a + b - c) / 2) ≠ 0) ∧ 2 * cos ((a - b + c) / 2) ≠ 0) ∧
      2 * cos ((a - b - c) / 2) ≠ 0 := by
    rw [← h] at hne
    simpa only [mul_ne_zero_iff] using hne
  have key : ∀ u, cos ((a + u) / 2) ≠ 0 →
      HasDerivAt (fun y => lobachevsky ((π - y - u) / 2))
        (log (2 * cos ((a + u) / 2)) / 2) a := fun u hu => by
    have hl : HasDerivAt (fun y : ℝ => (π - y - u) / 2) (-1 / 2) a := by
      simpa using (((hasDerivAt_id a).const_sub π).sub_const u).div_const 2
    have hcs : sin ((π - a - u) / 2) = cos ((a + u) / 2) := by
      rw [← sin_pi_div_two_sub]
      ring_nf
    refine ((hasDerivAt_lobachevsky_log (by rwa [hcs])).comp a hl).congr_deriv ?_
    rw [hcs]
    ring
  have e : (fun y => verticalEdgeTerm y b c) = fun y =>
      (lobachevsky y + (lobachevsky ((π - y - (-b - c)) / 2) +
        lobachevsky ((π - y - (-b + c)) / 2) + lobachevsky ((π - y - (b - c)) / 2) +
        lobachevsky ((π - y - (b + c)) / 2))) / 2 := by
    funext y
    simp only [verticalEdgeTerm]
    ring_nf
  have g1 := key (b + c) (by rw [← add_assoc]; exact right_ne_zero_of_mul h1)
  have g2 := key (b - c) (by rw [add_sub_assoc] at h2; exact right_ne_zero_of_mul h2)
  have g3 := key (-b + c) (by
    rw [show a + (-b + c) = a - b + c by ring]; exact right_ne_zero_of_mul h3)
  have g4 := key (-b - c) (by
    rw [show a + (-b - c) = a - b - c by ring]; exact right_ne_zero_of_mul h4)
  rw [e]
  refine (((hasDerivAt_lobachevsky_log hs).add
    (((g4.add g3).add g2).add g1)).div_const 2).congr_deriv ?_
  have hlog := congrArg log h
  rw [log_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) h4, log_mul (mul_ne_zero h1 h2) h3,
    log_mul h1 h2, log_mul hX.ne' (pow_ne_zero 2 (mul_ne_zero two_ne_zero hs)), log_pow] at hlog
  rw [show a + (b + c) = a + b + c by ring, show a + (b - c) = a + b - c by ring,
    show a + (-b + c) = a - b + c by ring, show a + (-b - c) = a - b - c by ring]
  push_cast at hlog
  linarith

/-- The sine and cosine of a side angle. -/
theorem sin_cos_sideAngle (b : ℝ) {R : ℝ} (hR : 1 < R) :
    sin (sideAngle b R) = cos b / R ∧ cos (sideAngle b R) = √(R ^ 2 - cos b ^ 2) / R := by
  have h0 := sq_sub_cos_sq_pos hR b
  have hp := sqrt_pos.2 h0
  have hR0 : 0 < R := by linarith
  have hsq : √(1 + (cos b / √(R ^ 2 - cos b ^ 2)) ^ 2) = R / √(R ^ 2 - cos b ^ 2) := by
    rw [← sqrt_sq (by positivity : 0 ≤ R / √(R ^ 2 - cos b ^ 2))]
    congr 1
    rw [div_pow, div_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  rw [sideAngle, sin_arctan, cos_arctan, hsq]
  constructor <;> field_simp

/-- The sine of the sum of two side angles is positive. -/
theorem sin_sideAngle_add_pos {b c R : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c < π)
    (hR : 1 < R) : 0 < sin (sideAngle b R + sideAngle c R) := by
  have hlt : 0 < cos b + cos c := by
    have := cos_lt_cos_of_nonneg_of_le_pi hb (by linarith : π - c ≤ π) (by linarith)
    rw [cos_pi_sub] at this
    linarith
  obtain ⟨hs1, hc1⟩ := sin_cos_sideAngle b hR
  obtain ⟨hs2, hc2⟩ := sin_cos_sideAngle c hR
  rw [sin_add, hs1, hc1, hs2, hc2]
  have h1 := sq_sub_cos_sq_pos hR b
  have h2 := sq_sub_cos_sq_pos hR c
  have e1 := Real.sq_sqrt h1.le
  have e2 := Real.sq_sqrt h2.le
  have p1 := sqrt_pos.2 h1
  have p2 := sqrt_pos.2 h2
  set p := √(R ^ 2 - cos b ^ 2)
  set q := √(R ^ 2 - cos c ^ 2)
  have key : 0 < cos b * q + p * cos c := by
    by_contra hle
    push Not at hle
    rcases le_or_gt 0 (cos b) with hb' | hb'
    · rcases le_or_gt 0 (cos c) with hc' | hc'
      · rcases hb'.eq_or_lt with h | h
        · rw [← h, zero_mul, zero_add] at hle
          nlinarith [mul_pos p1 (show 0 < cos c by linarith)]
        · nlinarith [mul_pos h p2, mul_nonneg p1.le hc']
      · have h3 : (cos b * q) ^ 2 ≤ (p * -cos c) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hb' p2.le) (by linarith) 2
        rw [mul_pow, mul_pow, e1, e2] at h3
        nlinarith [mul_pos (mul_pos hlt (show 0 < cos b - cos c by linarith))
          (pow_pos (show 0 < R by linarith) 2)]
    · have hc' : 0 ≤ cos c := by linarith
      have h3 : (p * cos c) ^ 2 ≤ (-cos b * q) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg p1.le hc') (by linarith) 2
      rw [mul_pow, mul_pow, e1, e2] at h3
      nlinarith [mul_pos (mul_pos hlt (show 0 < cos c - cos b by linarith))
        (pow_pos (show 0 < R by linarith) 2)]
  rw [show cos b / R * (q / R) + p / R * (cos c / R) = (cos b * q + p * cos c) / (R * R) by ring]
  positivity

/-- The difference between two halves and the edge expression is constant in `R`. -/
theorem hasDerivAt_difference {b c R : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c < π)
    (hR : 1 < R) :
    HasDerivAt (fun y => halfCornerTerm b y + halfCornerTerm c y -
      verticalEdgeTerm (sideAngle b y + sideAngle c y) b c) 0 R := by
  set a := sideAngle b R + sideAngle c R
  obtain ⟨hs1, hc1⟩ := sin_cos_sideAngle b hR
  obtain ⟨hs2, hc2⟩ := sin_cos_sideAngle c hR
  have e1 := Real.sq_sqrt (sq_sub_cos_sq_pos hR b).le
  have e2 := Real.sq_sqrt (sq_sub_cos_sq_pos hR c).le
  have hR0 : R ≠ 0 := by linarith
  have hX : 0 < R ^ 2 - 1 := by nlinarith
  have hprod : 2 * cos ((a + b + c) / 2) * (2 * cos ((a + b - c) / 2)) *
      (2 * cos ((a - b + c) / 2)) * (2 * cos ((a - b - c) / 2)) =
      (R ^ 2 - 1) * (2 * sin a) ^ 2 := by
    rw [four_cos_mul, sin_add, cos_add, hs1, hc1, hs2, hc2, sin_sq b, sin_sq c]
    set p := √(R ^ 2 - cos b ^ 2)
    set q := √(R ^ 2 - cos c ^ 2)
    field_simp
    linear_combination 4 * q ^ 2 * e1 - 4 * (R ^ 2 - 1) * cos c ^ 2 * e1 +
      4 * (R ^ 2 - cos b ^ 2) * e2 - 4 * (R ^ 2 - 1) * cos b ^ 2 * e2
  have hV := (hasDerivAt_verticalEdgeTerm (sin_sideAngle_add_pos hb hc hbc hR).ne' hX hprod).comp R
    ((hasDerivAt_sideAngle b hR).add (hasDerivAt_sideAngle c hR))
  refine (((hasDerivAt_halfCornerTerm hb (by linarith) hR).add
    (hasDerivAt_halfCornerTerm hc (by linarith) hR)).sub hV).congr_deriv ?_
  ring

/-- One half vanishes as the vertex goes to infinity. -/
theorem tendsto_halfCornerTerm (b : ℝ) : Tendsto (halfCornerTerm b) atTop (𝓝 0) := by
  rcases eq_or_ne (cos b) 0 with hh | hh
  · have h : halfCornerTerm b = fun _ => 0 := by
      funext y
      simp [halfCornerTerm, sideAngle, hh, rightTriangleTerm_zero]
    rw [h]
    exact tendsto_const_nhds
  have hΨ : Continuous fun x : ℝ × ℝ => rightTriangleTerm x.1 x.2 := by
    have := lobachevsky_continuous
    unfold rightTriangleTerm
    fun_prop
  have hpt : Tendsto (fun R => √(R ^ 2 - cos b ^ 2)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))
  have hrt : Tendsto (fun R => √(R ^ 2 - 1)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))
  have hη : Tendsto (fun R => arctan √(R ^ 2 - 1)) atTop (𝓝 (π / 2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hrt
  have hφ : Tendsto (sideAngle b) atTop (𝓝 0) := by
    rw [← arctan_zero]
    exact (continuous_arctan.tendsto 0).comp (tendsto_const_nhds.div_atTop hpt)
  have hχ : Tendsto (fun R => arctan (sin b ^ 2 / (√(R ^ 2 - cos b ^ 2) * cos b))) atTop
      (𝓝 0) := by
    rw [← arctan_zero]
    refine (continuous_arctan.tendsto 0).comp ?_
    simp only [← div_div]
    simpa using (tendsto_const_nhds.div_atTop hpt).div_const (cos b)
  have hq : Tendsto (fun R => (R ^ 2 - 1) / √(R ^ 2 - cos b ^ 2)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id)
    filter_upwards [eventually_gt_atTop 1] with R hR
    have hp := sqrt_pos.2 (sq_sub_cos_sq_pos hR b)
    have hle : √(R ^ 2 - cos b ^ 2) ≤ R :=
      (sqrt_le_left (by linarith)).2 (by nlinarith [sq_nonneg (cos b)])
    rw [le_div_iff₀ hp, id]
    nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ R + -1 by linarith)]
  obtain ⟨L, hL, hψ⟩ : ∃ L, rightTriangleTerm (π / 2) L = 0 ∧
      Tendsto (fun R => arctan (cos b * (R ^ 2 - 1) / √(R ^ 2 - cos b ^ 2))) atTop (𝓝 L) := by
    simp only [mul_div_assoc]
    rcases lt_or_gt_of_ne hh with hn | hp
    · refine ⟨-(π / 2), ?_, (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (hq.const_mul_atTop_of_neg hn)⟩
      simp [rightTriangleTerm, lobachevsky_pi, lobachevsky_zero]
    · refine ⟨π / 2, ?_, (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (hq.const_mul_atTop hp)⟩
      simp [rightTriangleTerm, lobachevsky_pi, lobachevsky_zero]
  have hsum := ((hΨ.tendsto _).comp ((hη.const_sub (π / 2)).prodMk_nhds hφ)).add
    ((hΨ.tendsto _).comp (hη.prodMk_nhds hψ)) |>.add
    ((hΨ.tendsto _).comp ((tendsto_const_nhds (x := b)).prodMk_nhds hχ))
  simp only [sub_self, rightTriangleTerm_zero, hL, add_zero] at hsum
  exact hsum

end CornerAngles

open CornerAngles in
/-- The two halves at a truncated vertex make the expression of the vertical edge there. -/
theorem halfCornerTerm_add {b c R : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c < π) (hR : 1 < R) :
    halfCornerTerm b R + halfCornerTerm c R =
      verticalEdgeTerm (sideAngle b R + sideAngle c R) b c := by
  set F := fun y => halfCornerTerm b y + halfCornerTerm c y -
    verticalEdgeTerm (sideAngle b y + sideAngle c y) b c
  have hconst : ∀ y, R ≤ y → F y = F R := by
    intro y hy
    refine constant_of_has_deriv_right_zero
      (fun z hz =>
        (hasDerivAt_difference hb hc hbc (hR.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (hasDerivAt_difference hb hc hbc (hR.trans_le hz.1)).hasDerivWithinAt) y
      ⟨hy, le_rfl⟩
  have hside : ∀ e, Tendsto (sideAngle e) atTop (𝓝 0) := fun e => by
    rw [← arctan_zero]
    exact (continuous_arctan.tendsto 0).comp (tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))))
  have hV : verticalEdgeTerm 0 b c = 0 := by
    have h1 : lobachevsky ((π + b + c) / 2) = -lobachevsky ((π - b - c) / 2) := by
      rw [← lobachevsky_pi_sub]; ring_nf
    have h2 : lobachevsky ((π + b - c) / 2) = -lobachevsky ((π - b + c) / 2) := by
      rw [← lobachevsky_pi_sub]; ring_nf
    simp only [verticalEdgeTerm, sub_zero, lobachevsky_zero, h1, h2]
    ring
  have h0 : Tendsto F atTop (𝓝 0) := by
    have := ((tendsto_halfCornerTerm b).add (tendsto_halfCornerTerm c)).sub
      (((continuous_verticalEdgeTerm (b := fun _ => b) (c := fun _ => c) continuous_id
        continuous_const continuous_const).tendsto
        (0 : ℝ)).comp (show Tendsto (fun y => sideAngle b y + sideAngle c y) atTop (𝓝 0) by
          simpa using (hside b).add (hside c)))
    simpa [hV] using this
  have := tendsto_nhds_unique (h0.congr' ((eventually_ge_atTop R).mono fun y hy => hconst y hy))
    tendsto_const_nhds
  exact sub_eq_zero.1 this.symm

end Hyperbolic
