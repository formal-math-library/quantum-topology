/-
A round unknot of the three-sphere through the Clifford torus, its isotopy to the standard unknot
and the two half discs that it bounds with an arc of the torus.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.TorusPoint

/-!
# A round unknot through the Clifford torus

The Clifford torus `|z₁| = |z₂|` cuts the unit sphere of `ℂ² = ℝ⁴` into the two solid tori
`|z₁| ≤ |z₂|` and `|z₂| ≤ |z₁|`.  The round circle

`K(t) = (1 - cos t - sin t, 1 + cos t - sin t, 1 + cos t + sin t, -1 + cos t - sin t) / (2√2)`

crosses the torus at `t = 0`, in the point `(i / √2, 1 / √2)`, and at `t = π`, in the point
`(1 / √2, -i / √2)`; it runs inside the first solid torus for `0 < t < π` and inside the second
for `π < t < 2π`.  It is joined to the great circle `t ↦ (cos t, sin t, 0, 0)`, the standard
unknot seen in the sphere, by a family of round circles.  The flat disc that `K` bounds in
`ℝ⁴`, projected from the origin onto the sphere, is cut by the torus into two half discs.

## Main definitions and results

* `Knot.roundCurve`, `Knot.Link.isotopic_of_roundCurve_family`: round circles, and the isotopy
  given by a smooth family of round circles on the three-sphere.
* `Knot.cliffordCircle`, `Knot.cliffordUnknot`: the round circle `K` and the knot it traces.
* `Knot.isotopic_unknot_toSphere_cliffordUnknot`: this knot is isotopic to the standard unknot.
* `Knot.cliffordHalfDisc`: the two half discs, with `Knot.injective_cliffordHalfDisc`,
  `Knot.cliffordHalfDisc_one_image`, `Knot.cliffordHalfDisc_neg_one_image` and the lemmas on the
  solid tori in which they lie.
-/

open Real Metric Set
open scoped Manifold ContDiff RealInnerProductSpace

namespace Knot

/-! ### Round circles -/

section RoundCurve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The round circle with centre `C` spanned by the vectors `A` and `B`. -/
noncomputable def roundCurve (C A B : E) (t : ℝ) : E := C + cos t • A + sin t • B

/-- A round circle is periodic. -/
theorem roundCurve_periodic (C A B : E) : Function.Periodic (roundCurve C A B) (2 * π) := by
  intro t
  simp only [roundCurve, cos_add_two_pi, sin_add_two_pi]

/-- The velocity of a round circle. -/
theorem hasDerivAt_roundCurve (C A B : E) (t : ℝ) :
    HasDerivAt (roundCurve C A B) (-sin t • A + cos t • B) t := by
  have h1 : HasDerivAt (fun t : ℝ => cos t • A) (-sin t • A) t :=
    (hasDerivAt_cos t).smul_const A
  have h2 : HasDerivAt (fun t : ℝ => sin t • B) (cos t • B) t := (hasDerivAt_sin t).smul_const B
  have h3 := ((hasDerivAt_const t C).add h1).add h2
  rw [zero_add] at h3
  exact h3

/-- The squared norm of a combination of two orthogonal vectors of the same length. -/
theorem norm_sq_smul_add_smul {A B : E} (hAB : ⟪A, B⟫ = 0) (hn : ‖A‖ = ‖B‖) (x y : ℝ) :
    ‖x • A + y • B‖ ^ 2 = (x ^ 2 + y ^ 2) * ‖A‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hAB, ← hn,
    mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
  simp
  ring

/-- A round circle whose centre is orthogonal to its plane lies on a sphere around the
origin. -/
theorem norm_sq_roundCurve {C A B : E} (hCA : ⟪C, A⟫ = 0) (hCB : ⟪C, B⟫ = 0) (hAB : ⟪A, B⟫ = 0)
    (hn : ‖A‖ = ‖B‖) (t : ℝ) : ‖roundCurve C A B t‖ ^ 2 = ‖C‖ ^ 2 + ‖A‖ ^ 2 := by
  have h : roundCurve C A B t = C + (cos t • A + sin t • B) := by
    rw [roundCurve, add_assoc]
  rw [h, norm_add_sq_real, norm_sq_smul_add_smul hAB hn, inner_add_right, inner_smul_right,
    inner_smul_right, hCA, hCB, cos_sq_add_sin_sq]
  ring

/-- The velocity of a round circle vanishes nowhere. -/
theorem deriv_roundCurve_ne_zero {C A B : E} (hAB : ⟪A, B⟫ = 0) (hn : ‖A‖ = ‖B‖) (hA : A ≠ 0)
    (t : ℝ) : deriv (roundCurve C A B) t ≠ 0 := by
  rw [(hasDerivAt_roundCurve C A B t).deriv]
  intro h
  have h1 := norm_sq_smul_add_smul hAB hn (-sin t) (cos t)
  rw [h, norm_zero, neg_sq, sin_sq_add_cos_sq, one_mul] at h1
  rw [zero_pow two_ne_zero] at h1
  exact hA (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1.symm))

/-- A round circle is injective modulo its period. -/
theorem exists_int_of_roundCurve_eq {C A B : E} (hAB : ⟪A, B⟫ = 0) (hn : ‖A‖ = ‖B‖) (hA : A ≠ 0)
    {s t : ℝ} (h : roundCurve C A B s = roundCurve C A B t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hA' : ⟪A, A⟫ ≠ 0 := fun h0 => hA (inner_self_eq_zero.1 h0)
  have hB' : ⟪B, B⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, ← hn, ← real_inner_self_eq_norm_sq]
    exact hA'
  have h1 : (cos s - cos t) • A + (sin s - sin t) • B = 0 := by
    have h2 : roundCurve C A B s - roundCurve C A B t = 0 := sub_eq_zero.2 h
    rw [← h2]
    simp only [roundCurve, sub_smul]
    abel
  have hc : cos s = cos t := by
    have h3 := congrArg (fun v => ⟪v, A⟫) h1
    simp only [inner_add_left, inner_smul_left, inner_zero_left, real_inner_comm A B, hAB,
      mul_zero, add_zero, conj_trivial] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hA')
  have hs : sin s = sin t := by
    have h3 := congrArg (fun v => ⟪v, B⟫) h1
    simp only [inner_add_left, inner_smul_left, inner_zero_left, hAB, mul_zero, zero_add,
      conj_trivial] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hB')
  exact cos_sin_eq_iff.1 ⟨hc, hs⟩

/-- A round circle is a smooth curve. -/
theorem contDiff_roundCurve (C A B : E) : ContDiff ℝ ∞ (roundCurve C A B) :=
  (contDiff_const.add (contDiff_cos.smul contDiff_const)).add (contDiff_sin.smul contDiff_const)

/-- A family of round circles whose centre and spanning vectors depend smoothly on a parameter
is jointly smooth. -/
theorem contDiff_roundCurve_family {C A B : ℝ → E} (hC : ContDiff ℝ ∞ C) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ fun p : ℝ × ℝ => roundCurve (C p.1) (A p.1) (B p.1) p.2 :=
  ((hC.comp contDiff_fst).add ((contDiff_cos.comp contDiff_snd).smul (hA.comp contDiff_fst))).add
    ((contDiff_sin.comp contDiff_snd).smul (hB.comp contDiff_fst))

end RoundCurve

/-- **A family of round circles on the three-sphere is an isotopy.**  Let the centre `C u` and
the spanning vectors `A u`, `B u` depend smoothly on `u`, and for `u` in `[0, 1]` let `A u` and
`B u` be orthogonal, of the same non-zero length, orthogonal to `C u`, with
`‖C u‖² + ‖A u‖² = 1`.  Then the knots traced by the round circles at `u = 0` and at `u = 1`
are isotopic in the three-sphere. -/
theorem Link.isotopic_of_roundCurve_family
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (C A B : ℝ → EuclideanSpace ℝ (Fin 4)) (hC : ContDiff ℝ ∞ C) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hCA : ∀ u ∈ Icc (0 : ℝ) 1, ⟪C u, A u⟫ = 0)
    (hCB : ∀ u ∈ Icc (0 : ℝ) 1, ⟪C u, B u⟫ = 0) (hAB : ∀ u ∈ Icc (0 : ℝ) 1, ⟪A u, B u⟫ = 0)
    (hn : ∀ u ∈ Icc (0 : ℝ) 1, ‖A u‖ = ‖B u‖) (hA0 : ∀ u ∈ Icc (0 : ℝ) 1, A u ≠ 0)
    (hsph : ∀ u ∈ Icc (0 : ℝ) 1, ‖C u‖ ^ 2 + ‖A u‖ ^ 2 = 1)
    (h0 : ∀ t, roundCurve (C 0) (A 0) (B 0) t = L 0 t)
    (h1 : ∀ t, roundCurve (C 1) (A 1) (B 1) t = L' 0 t) : L.IsotopicB L' := by
  refine Link.isotopic_of_sphereCurveFamily L L' (fun u _ t => roundCurve (C u) (A u) (B u) t)
    (fun _ => contDiff_roundCurve_family hC hA hB) (fun u hu _ t => ?_)
    (fun u _ _ => roundCurve_periodic _ _ _)
    (fun u hu _ t => deriv_roundCurve_ne_zero (hAB u hu) (hn u hu) (hA0 u hu) t)
    (fun u hu i j s t h => ⟨Subsingleton.elim i j,
      exists_int_of_roundCurve_eq (hAB u hu) (hn u hu) (hA0 u hu) h⟩)
    (fun i t => ?_) (fun i t => ?_)
  · rw [mem_sphere_zero_iff_norm]
    have h := norm_sq_roundCurve (hCA u hu) (hCB u hu) (hAB u hu) (hn u hu) t
    rw [hsph u hu] at h
    nlinarith [norm_nonneg (roundCurve (C u) (A u) (B u) t)]
  · rw [Subsingleton.elim i 0]
    exact h0 t
  · rw [Subsingleton.elim i 0]
    exact h1 t

/-! ### The family of round circles -/

/-- The inner product of `ℝ⁴` in coordinates. -/
theorem real_inner_eq_sum_four (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The centre of the round circle at the angle `θ` of the family that joins the great circle
`t ↦ (cos t, sin t, 0, 0)` to the round circle through the Clifford torus. -/
noncomputable def cliffordCentre (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[sin θ ^ 2 * cos θ, sin θ ^ 3, -(sin θ * cos θ * cos (3 * θ)),
    -(sin θ * cos θ * sin (3 * θ))]

/-- The first spanning vector of the round circle at the angle `θ`. -/
noncomputable def cliffordFirst (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos θ ^ 2 * cos (3 * θ), cos θ ^ 2 * sin (3 * θ), sin θ * cos θ ^ 2, sin θ ^ 2 * cos θ]

/-- The second spanning vector of the round circle at the angle `θ`. -/
noncomputable def cliffordSecond (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(cos θ ^ 2 * sin (3 * θ)), cos θ ^ 2 * cos (3 * θ), sin θ ^ 2 * cos θ,
    -(sin θ * cos θ ^ 2)]

/-- The centre is orthogonal to the first spanning vector. -/
theorem inner_cliffordCentre_cliffordFirst (θ : ℝ) : ⟪cliffordCentre θ, cliffordFirst θ⟫ = 0 := by
  rw [real_inner_eq_sum_four]
  simp only [cliffordCentre, cliffordFirst, Matrix.cons_val]
  ring

/-- The centre is orthogonal to the second spanning vector. -/
theorem inner_cliffordCentre_cliffordSecond (θ : ℝ) :
    ⟪cliffordCentre θ, cliffordSecond θ⟫ = 0 := by
  rw [real_inner_eq_sum_four]
  simp only [cliffordCentre, cliffordSecond, Matrix.cons_val]
  ring

/-- The two spanning vectors are orthogonal. -/
theorem inner_cliffordFirst_cliffordSecond (θ : ℝ) :
    ⟪cliffordFirst θ, cliffordSecond θ⟫ = 0 := by
  rw [real_inner_eq_sum_four]
  simp only [cliffordFirst, cliffordSecond, Matrix.cons_val]
  ring

/-- The squared length of the first spanning vector. -/
theorem norm_sq_cliffordFirst (θ : ℝ) : ‖cliffordFirst θ‖ ^ 2 = cos θ ^ 2 := by
  rw [norm_sq_eq_sum_four]
  simp only [cliffordFirst, Matrix.cons_val]
  linear_combination cos θ ^ 4 * cos_sq_add_sin_sq (3 * θ) +
    cos θ ^ 2 * (1 + sin θ ^ 2) * sin_sq_add_cos_sq θ

/-- The squared length of the second spanning vector. -/
theorem norm_sq_cliffordSecond (θ : ℝ) : ‖cliffordSecond θ‖ ^ 2 = cos θ ^ 2 := by
  rw [norm_sq_eq_sum_four]
  simp only [cliffordSecond, Matrix.cons_val]
  linear_combination cos θ ^ 4 * cos_sq_add_sin_sq (3 * θ) +
    cos θ ^ 2 * (1 + sin θ ^ 2) * sin_sq_add_cos_sq θ

/-- The squared distance of the centre from the origin. -/
theorem norm_sq_cliffordCentre (θ : ℝ) : ‖cliffordCentre θ‖ ^ 2 = sin θ ^ 2 := by
  rw [norm_sq_eq_sum_four]
  simp only [cliffordCentre, Matrix.cons_val]
  linear_combination sin θ ^ 2 * cos θ ^ 2 * cos_sq_add_sin_sq (3 * θ) +
    sin θ ^ 2 * (1 + sin θ ^ 2) * sin_sq_add_cos_sq θ

/-- The centre depends smoothly on the angle. -/
theorem contDiff_cliffordCentre : ContDiff ℝ ∞ cliffordCentre := by
  have hs : ContDiff ℝ ∞ fun θ : ℝ => sin θ := contDiff_sin
  have hc : ContDiff ℝ ∞ fun θ : ℝ => cos θ := contDiff_cos
  have hs3 : ContDiff ℝ ∞ fun θ : ℝ => sin (3 * θ) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hc3 : ContDiff ℝ ∞ fun θ : ℝ => cos (3 * θ) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hs.pow 2).mul hc
  · exact hs.pow 3
  · exact ((hs.mul hc).mul hc3).neg
  · exact ((hs.mul hc).mul hs3).neg

/-- The first spanning vector depends smoothly on the angle. -/
theorem contDiff_cliffordFirst : ContDiff ℝ ∞ cliffordFirst := by
  have hs : ContDiff ℝ ∞ fun θ : ℝ => sin θ := contDiff_sin
  have hc : ContDiff ℝ ∞ fun θ : ℝ => cos θ := contDiff_cos
  have hs3 : ContDiff ℝ ∞ fun θ : ℝ => sin (3 * θ) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hc3 : ContDiff ℝ ∞ fun θ : ℝ => cos (3 * θ) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc.pow 2).mul hc3
  · exact (hc.pow 2).mul hs3
  · exact hs.mul (hc.pow 2)
  · exact (hs.pow 2).mul hc

/-- The second spanning vector depends smoothly on the angle. -/
theorem contDiff_cliffordSecond : ContDiff ℝ ∞ cliffordSecond := by
  have hs : ContDiff ℝ ∞ fun θ : ℝ => sin θ := contDiff_sin
  have hc : ContDiff ℝ ∞ fun θ : ℝ => cos θ := contDiff_cos
  have hs3 : ContDiff ℝ ∞ fun θ : ℝ => sin (3 * θ) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hc3 : ContDiff ℝ ∞ fun θ : ℝ => cos (3 * θ) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((hc.pow 2).mul hs3).neg
  · exact (hc.pow 2).mul hc3
  · exact (hs.pow 2).mul hc
  · exact (hs.mul (hc.pow 2)).neg

/-- The two spanning vectors have the same length. -/
theorem norm_cliffordFirst_eq (θ : ℝ) : ‖cliffordFirst θ‖ = ‖cliffordSecond θ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_cliffordFirst, norm_sq_cliffordSecond]

/-- The first spanning vector does not vanish where the cosine does not. -/
theorem cliffordFirst_ne_zero {θ : ℝ} (hθ : cos θ ≠ 0) : cliffordFirst θ ≠ 0 := by
  intro h
  have h1 := norm_sq_cliffordFirst θ
  rw [h, norm_zero, zero_pow two_ne_zero] at h1
  exact hθ (pow_eq_zero_iff two_ne_zero |>.1 h1.symm)

/-! ### The round circle through the Clifford torus -/

/-- The round circle `K` of the three-sphere, of radius `1 / √2`, which crosses the Clifford
torus at `t = 0` and at `t = π`. -/
noncomputable def cliffordCircle (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (1 / (2 * √2)) •
    !₂[1 - cos t - sin t, 1 + cos t - sin t, 1 + cos t + sin t, -1 + cos t - sin t]

/-- The cosine of `3π / 4`. -/
theorem cos_three_mul_pi_div_four : cos (3 * (π / 4)) = -(√2 / 2) := by
  rw [show 3 * (π / 4) = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

/-- The sine of `3π / 4`. -/
theorem sin_three_mul_pi_div_four : sin (3 * (π / 4)) = √2 / 2 := by
  rw [show 3 * (π / 4) = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]

/-- The member at the angle `π / 4` of the family of round circles is the circle `K`. -/
theorem roundCurve_pi_div_four (t : ℝ) :
    roundCurve (cliffordCentre (π / 4)) (cliffordFirst (π / 4)) (cliffordSecond (π / 4)) t =
      cliffordCircle t := by
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  have h4 : 1 / (2 * √2) = √2 / 4 := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hr0) four_ne_zero]
    linear_combination (-2 : ℝ) * hr
  rw [euclidean_four_ext_iff]
  simp only [roundCurve, cliffordCentre, cliffordFirst, cliffordSecond, cliffordCircle,
    cos_three_mul_pi_div_four, sin_three_mul_pi_div_four, cos_pi_div_four, sin_pi_div_four, h4,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (√2 / 8) * (1 - cos t - sin t) * hr
  · linear_combination (√2 / 8) * (1 + cos t - sin t) * hr
  · linear_combination (√2 / 8) * (1 + cos t + sin t) * hr
  · linear_combination (√2 / 8) * (-1 + cos t - sin t) * hr

/-- The circle `K` as a round circle. -/
theorem cliffordCircle_eq_roundCurve :
    cliffordCircle =
      roundCurve (cliffordCentre (π / 4)) (cliffordFirst (π / 4)) (cliffordSecond (π / 4)) :=
  funext fun t => (roundCurve_pi_div_four t).symm

/-- The cosine of `π / 4` does not vanish. -/
theorem cos_pi_div_four_ne_zero : cos (π / 4) ≠ 0 := by
  rw [cos_pi_div_four]
  exact div_ne_zero (Real.sqrt_ne_zero'.2 two_pos) two_ne_zero

/-- The circle `K` is a smooth curve. -/
theorem contDiff_cliffordCircle : ContDiff ℝ ∞ cliffordCircle := by
  rw [cliffordCircle_eq_roundCurve]
  exact contDiff_roundCurve _ _ _

/-- The circle `K` lies on the unit sphere. -/
theorem cliffordCircle_mem_sphere (t : ℝ) :
    cliffordCircle t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, cliffordCircle_eq_roundCurve]
  have h := norm_sq_roundCurve (inner_cliffordCentre_cliffordFirst (π / 4))
    (inner_cliffordCentre_cliffordSecond (π / 4)) (inner_cliffordFirst_cliffordSecond (π / 4))
    (norm_cliffordFirst_eq (π / 4)) t
  rw [norm_sq_cliffordCentre, norm_sq_cliffordFirst, sin_sq_add_cos_sq] at h
  have h0 := norm_nonneg
    (roundCurve (cliffordCentre (π / 4)) (cliffordFirst (π / 4)) (cliffordSecond (π / 4)) t)
  nlinarith

/-- The circle `K` has period `2π`. -/
theorem cliffordCircle_periodic : Function.Periodic cliffordCircle (2 * π) := by
  rw [cliffordCircle_eq_roundCurve]
  exact roundCurve_periodic _ _ _

/-- The velocity of the circle `K` vanishes nowhere. -/
theorem deriv_cliffordCircle_ne_zero (t : ℝ) : deriv cliffordCircle t ≠ 0 := by
  rw [cliffordCircle_eq_roundCurve]
  exact deriv_roundCurve_ne_zero (inner_cliffordFirst_cliffordSecond (π / 4))
    (norm_cliffordFirst_eq (π / 4)) (cliffordFirst_ne_zero cos_pi_div_four_ne_zero) t

/-- Two parameters with the same point of the circle `K` differ by a multiple of `2π`. -/
theorem cliffordCircle_eq_iff {s t : ℝ} (h : cliffordCircle s = cliffordCircle t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  rw [cliffordCircle_eq_roundCurve] at h
  exact exists_int_of_roundCurve_eq (inner_cliffordFirst_cliffordSecond (π / 4))
    (norm_cliffordFirst_eq (π / 4)) (cliffordFirst_ne_zero cos_pi_div_four_ne_zero) h

/-- The knot of the three-sphere traced by the round circle `K`. -/
noncomputable def cliffordUnknot : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Link.ofSphereCurve (fun _ => cliffordCircle) (fun _ => contDiff_cliffordCircle)
    (fun _ => cliffordCircle_mem_sphere) (fun _ => cliffordCircle_periodic)
    (fun _ => deriv_cliffordCircle_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, cliffordCircle_eq_iff h⟩)

/-- The points of the knot `cliffordUnknot`. -/
theorem coe_cliffordUnknot (t : ℝ) :
    (cliffordUnknot 0 t : EuclideanSpace ℝ (Fin 4)) = cliffordCircle t := rfl

/-- **The round circle through the Clifford torus is an unknot**: the knot `cliffordUnknot` is
isotopic, in the three-sphere, to the standard unknot `t ↦ (cos t, sin t, 0)` of `ℝ³` seen in
the sphere.  The isotopy runs through the round circles of the family at the angles
`θ = π u / 4`. -/
theorem isotopic_unknot_toSphere_cliffordUnknot : unknot.toSphere.IsotopicB cliffordUnknot := by
  have hθ : ContDiff ℝ ∞ fun u : ℝ => π / 4 * u := contDiff_const.mul contDiff_id
  refine Link.isotopic_of_roundCurve_family _ _ (fun u => cliffordCentre (π / 4 * u))
    (fun u => cliffordFirst (π / 4 * u)) (fun u => cliffordSecond (π / 4 * u))
    (contDiff_cliffordCentre.comp hθ) (contDiff_cliffordFirst.comp hθ)
    (contDiff_cliffordSecond.comp hθ) (fun u _ => inner_cliffordCentre_cliffordFirst _)
    (fun u _ => inner_cliffordCentre_cliffordSecond _)
    (fun u _ => inner_cliffordFirst_cliffordSecond _) (fun u _ => norm_cliffordFirst_eq _)
    (fun u hu => cliffordFirst_ne_zero (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne')
    (fun u _ => by rw [norm_sq_cliffordCentre, norm_sq_cliffordFirst, sin_sq_add_cos_sq])
    (fun t => ?_) (fun t => ?_)
  · have := pi_pos
    nlinarith [hu.1]
  · have := pi_pos
    nlinarith [hu.2]
  · rw [Link.coe_unknot_toSphere_apply, euclidean_four_ext_iff]
    simp [roundCurve, cliffordCentre, cliffordFirst, cliffordSecond]
  · rw [mul_one, roundCurve_pi_div_four, coe_cliffordUnknot]

/-- The point of the circle `K` at `t = 0`. -/
theorem cliffordCircle_zero : cliffordCircle 0 = !₂[0, 1 / √2, 1 / √2, 0] := by
  rw [euclidean_four_ext_iff]
  simp only [cliffordCircle, cos_zero, sin_zero, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  refine ⟨by ring, ?_, ?_, by ring⟩
  · rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    ring
  · rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    ring

/-- The point of the circle `K` at `t = π`. -/
theorem cliffordCircle_pi : cliffordCircle π = !₂[1 / √2, 0, 0, -1 / √2] := by
  rw [euclidean_four_ext_iff]
  simp only [cliffordCircle, cos_pi, sin_pi, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  refine ⟨?_, by ring, by ring, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    ring
  · rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    ring

/-- Along the circle `K` the difference of the squared moduli of the two complex coordinates is
`-sin t`: the circle lies in the solid torus `|z₁| ≤ |z₂|` exactly where `sin t ≥ 0`. -/
theorem cliffordCircle_sq_sub (t : ℝ) :
    cliffordCircle t 0 ^ 2 + cliffordCircle t 1 ^ 2 -
      (cliffordCircle t 2 ^ 2 + cliffordCircle t 3 ^ 2) = -sin t := by
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  have h8 : (1 / (2 * √2)) ^ 2 = 1 / 8 := by
    rw [div_pow, mul_pow, hr]
    norm_num
  simp only [cliffordCircle, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, mul_pow, h8]
  ring

/-! ### The two half discs -/

/-- The point of the three-sphere on the ray through the point
`(1 - x + y, 1 + x + y, 1 + x - y, -1 + x + y) / 2` of the flat disc bounded by the circle `K`:
the central projection of this disc, and of its plane, onto the sphere. -/
noncomputable def cliffordDiscPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (1 / (2 * √(1 + x ^ 2 + y ^ 2))) • !₂[1 - x + y, 1 + x + y, 1 + x - y, -1 + x + y]

/-- The square root in `cliffordDiscPoint` is positive. -/
theorem sqrt_one_add_sq_add_sq_pos (x y : ℝ) : 0 < √(1 + x ^ 2 + y ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the square root in `cliffordDiscPoint`. -/
theorem sq_sqrt_one_add_sq_add_sq (x y : ℝ) : √(1 + x ^ 2 + y ^ 2) ^ 2 = 1 + x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The coordinates of `cliffordDiscPoint`. -/
theorem cliffordDiscPoint_apply (x y : ℝ) :
    cliffordDiscPoint x y 0 = (1 - x + y) / (2 * √(1 + x ^ 2 + y ^ 2)) ∧
    cliffordDiscPoint x y 1 = (1 + x + y) / (2 * √(1 + x ^ 2 + y ^ 2)) ∧
    cliffordDiscPoint x y 2 = (1 + x - y) / (2 * √(1 + x ^ 2 + y ^ 2)) ∧
    cliffordDiscPoint x y 3 = (-1 + x + y) / (2 * √(1 + x ^ 2 + y ^ 2)) := by
  simp only [cliffordDiscPoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The points `cliffordDiscPoint x y` lie on the unit sphere. -/
theorem cliffordDiscPoint_mem_sphere (x y : ℝ) :
    cliffordDiscPoint x y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hN := sqrt_one_add_sq_add_sq_pos x y
  have hN2 := sq_sqrt_one_add_sq_add_sq x y
  obtain ⟨h0, h1, h2, h3⟩ := cliffordDiscPoint_apply x y
  have h : ‖cliffordDiscPoint x y‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_four, h0, h1, h2, h3, div_pow, div_pow, div_pow, div_pow, ← add_div,
      ← add_div, ← add_div, div_eq_one_iff_eq (by positivity)]
    linear_combination (-4 : ℝ) * hN2
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (cliffordDiscPoint x y)]

/-- The difference of the squared moduli of the two complex coordinates of
`cliffordDiscPoint x y` has the sign of `y`. -/
theorem cliffordDiscPoint_sq_sub (x y : ℝ) :
    cliffordDiscPoint x y 0 ^ 2 + cliffordDiscPoint x y 1 ^ 2 -
      (cliffordDiscPoint x y 2 ^ 2 + cliffordDiscPoint x y 3 ^ 2) =
        2 * y / (1 + x ^ 2 + y ^ 2) := by
  have hN := sqrt_one_add_sq_add_sq_pos x y
  have hN2 := sq_sqrt_one_add_sq_add_sq x y
  obtain ⟨h0, h1, h2, h3⟩ := cliffordDiscPoint_apply x y
  rw [h0, h1, h2, h3, div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← sub_div,
    mul_pow, hN2, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The map `cliffordDiscPoint` is injective. -/
theorem cliffordDiscPoint_injective {x y x' y' : ℝ}
    (h : cliffordDiscPoint x y = cliffordDiscPoint x' y') : x = x' ∧ y = y' := by
  have hN := sqrt_one_add_sq_add_sq_pos x y
  have hN' := sqrt_one_add_sq_add_sq_pos x' y'
  obtain ⟨h0, h1, h2, h3⟩ := cliffordDiscPoint_apply x y
  obtain ⟨h0', h1', h2', h3'⟩ := cliffordDiscPoint_apply x' y'
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp only [h0, h1, h2, h3, h0', h1', h2', h3'] at e0 e1 e2 e3
  have hs : (1 - x + y) / (2 * √(1 + x ^ 2 + y ^ 2)) +
      (1 + x - y) / (2 * √(1 + x ^ 2 + y ^ 2)) =
      (1 - x' + y') / (2 * √(1 + x' ^ 2 + y' ^ 2)) +
        (1 + x' - y') / (2 * √(1 + x' ^ 2 + y' ^ 2)) := by
    rw [e0, e2]
  rw [← add_div, ← add_div, div_eq_div_iff (by positivity) (by positivity)] at hs
  have hNN : √(1 + x ^ 2 + y ^ 2) = √(1 + x' ^ 2 + y' ^ 2) := by linarith
  rw [← hNN] at e0 e1 e2 e3
  have hd : (2 * √(1 + x ^ 2 + y ^ 2)) ≠ 0 := by positivity
  rw [div_left_inj' hd] at e0 e1 e2 e3
  exact ⟨by linarith, by linarith⟩

/-- The map `cliffordDiscPoint` is continuous. -/
theorem continuous_cliffordDiscPoint {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => cliffordDiscPoint (f p) (g p) := by
  unfold cliffordDiscPoint
  have hden : Continuous fun p => 2 * √(1 + f p ^ 2 + g p ^ 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_const.add (hf.pow 2)).add (hg.pow 2)))
  refine (continuous_const.div hden fun p => ?_).smul ?_
  · exact mul_ne_zero two_ne_zero (sqrt_one_add_sq_add_sq_pos _ _).ne'
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_const.sub hf).add hg
    · exact (continuous_const.add hf).add hg
    · exact (continuous_const.add hf).sub hg
    · exact (continuous_const.add hf).add hg

/-- The circle `K` is the image of the unit circle under `cliffordDiscPoint`. -/
theorem cliffordCircle_eq_cliffordDiscPoint (t : ℝ) :
    cliffordCircle t = cliffordDiscPoint (cos t) (-sin t) := by
  have h : 1 + cos t ^ 2 + (-sin t) ^ 2 = 2 := by
    rw [neg_sq]
    linarith [sin_sq_add_cos_sq t]
  rw [cliffordDiscPoint, h, cliffordCircle]
  congr 2
  ext i
  fin_cases i <;> simp <;> ring

/-- The map of the complex plane to the three-sphere that sends the closed upper half of the
unit disc onto a half disc between an arc of the Clifford torus and an arc of the circle `K`:
for `ε = 1` the half disc lies in the solid torus `|z₁| ≤ |z₂|` and its round side is the arc
`0 ≤ t ≤ π`; for `ε = -1` it lies in the solid torus `|z₂| ≤ |z₁|` and its round side is the arc
`π ≤ t ≤ 2π`. -/
noncomputable def cliffordHalfDisc (ε : ℝ) (u : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨cliffordDiscPoint (-ε * u.re) (-ε * u.im), cliffordDiscPoint_mem_sphere _ _⟩

/-- The points of the half discs. -/
theorem coe_cliffordHalfDisc (ε : ℝ) (u : ℂ) :
    (cliffordHalfDisc ε u : EuclideanSpace ℝ (Fin 4)) =
      cliffordDiscPoint (-ε * u.re) (-ε * u.im) := rfl

/-- The half discs are continuous. -/
theorem continuous_cliffordHalfDisc (ε : ℝ) : Continuous (cliffordHalfDisc ε) :=
  Continuous.subtype_mk (continuous_cliffordDiscPoint (continuous_const.mul Complex.continuous_re)
    (continuous_const.mul Complex.continuous_im)) _

/-- The half discs are embedded. -/
theorem injective_cliffordHalfDisc {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (cliffordHalfDisc ε) := by
  intro u v h
  obtain ⟨h1, h2⟩ := cliffordDiscPoint_injective (congrArg Subtype.val h)
  exact Complex.ext (mul_left_cancel₀ (neg_ne_zero.2 hε) h1)
    (mul_left_cancel₀ (neg_ne_zero.2 hε) h2)

/-- The points of the first half disc. -/
theorem coe_cliffordHalfDisc_one (u : ℂ) :
    (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) = cliffordDiscPoint (-u.re) (-u.im) := by
  rw [coe_cliffordHalfDisc, neg_mul, one_mul, neg_mul, one_mul]

/-- The points of the second half disc. -/
theorem coe_cliffordHalfDisc_neg_one (u : ℂ) :
    (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) = cliffordDiscPoint u.re u.im := by
  rw [coe_cliffordHalfDisc, neg_neg, one_mul, one_mul]

/-- The first half disc lies in the solid torus `|z₁| ≤ |z₂|`. -/
theorem cliffordHalfDisc_one_mem_fst_le {u : ℂ} (hu : 0 ≤ u.im) :
    (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
      (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
  have h := cliffordDiscPoint_sq_sub (-u.re) (-u.im)
  have h2 : 2 * -u.im / (1 + (-u.re) ^ 2 + (-u.im) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [coe_cliffordHalfDisc_one]
  linarith

/-- A point of the first half disc lies in the solid torus `|z₂| ≤ |z₁|` exactly when it comes
from the straight side. -/
theorem cliffordHalfDisc_one_mem_snd_le_iff {u : ℂ} (hu : 0 ≤ u.im) :
    (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ↔ u.im = 0 := by
  have h := cliffordDiscPoint_sq_sub (-u.re) (-u.im)
  have hpos : (0 : ℝ) < 1 + (-u.re) ^ 2 + (-u.im) ^ 2 := by positivity
  rw [coe_cliffordHalfDisc_one]
  constructor
  · intro hle
    have h2 : 0 ≤ 2 * -u.im / (1 + (-u.re) ^ 2 + (-u.im) ^ 2) := by linarith
    have h3 : 0 ≤ 2 * -u.im := by
      by_contra hneg
      exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hneg) hpos))
    linarith
  · intro h0
    have hz : 2 * -u.im / (1 + (-u.re) ^ 2 + (-u.im) ^ 2) = 0 := by
      rw [h0, neg_zero, mul_zero, zero_div]
    linarith

/-- The second half disc lies in the solid torus `|z₂| ≤ |z₁|`. -/
theorem cliffordHalfDisc_neg_one_mem_snd_le {u : ℂ} (hu : 0 ≤ u.im) :
    (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
  have h := cliffordDiscPoint_sq_sub u.re u.im
  have h2 : 0 ≤ 2 * u.im / (1 + u.re ^ 2 + u.im ^ 2) := div_nonneg (by linarith) (by positivity)
  rw [coe_cliffordHalfDisc_neg_one]
  linarith

/-- A point of the second half disc lies in the solid torus `|z₁| ≤ |z₂|` exactly when it comes
from the straight side. -/
theorem cliffordHalfDisc_neg_one_mem_fst_le_iff {u : ℂ} (hu : 0 ≤ u.im) :
    (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
      (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ↔ u.im = 0 := by
  have h := cliffordDiscPoint_sq_sub u.re u.im
  have hpos : (0 : ℝ) < 1 + u.re ^ 2 + u.im ^ 2 := by positivity
  rw [coe_cliffordHalfDisc_neg_one]
  constructor
  · intro hle
    have h2 : 2 * u.im / (1 + u.re ^ 2 + u.im ^ 2) ≤ 0 := by linarith
    have h3 : 2 * u.im ≤ 0 := by
      by_contra hneg
      exact absurd h2 (not_le.2 (div_pos (not_le.1 hneg) hpos))
    linarith
  · intro h0
    have hz : 2 * u.im / (1 + u.re ^ 2 + u.im ^ 2) = 0 := by rw [h0, mul_zero, zero_div]
    linarith

/-- The first half disc starts at the point of the knot at `t = 0`. -/
theorem cliffordHalfDisc_one_neg_one : cliffordHalfDisc 1 (-1) = cliffordUnknot 0 0 := by
  refine Subtype.ext ?_
  rw [coe_cliffordHalfDisc_one, coe_cliffordUnknot, cliffordCircle_eq_cliffordDiscPoint, cos_zero,
    sin_zero]
  simp

/-- The first half disc ends at the point of the knot at `t = π`. -/
theorem cliffordHalfDisc_one_one : cliffordHalfDisc 1 1 = cliffordUnknot 0 π := by
  refine Subtype.ext ?_
  rw [coe_cliffordHalfDisc_one, coe_cliffordUnknot, cliffordCircle_eq_cliffordDiscPoint, cos_pi,
    sin_pi]
  simp

/-- The second half disc starts at the point of the knot at `t = π`. -/
theorem cliffordHalfDisc_neg_one_neg_one : cliffordHalfDisc (-1) (-1) = cliffordUnknot 0 π := by
  refine Subtype.ext ?_
  rw [coe_cliffordHalfDisc_neg_one, coe_cliffordUnknot, cliffordCircle_eq_cliffordDiscPoint, cos_pi,
    sin_pi]
  simp

/-- The second half disc ends at the point of the knot at `t = 0`. -/
theorem cliffordHalfDisc_neg_one_one : cliffordHalfDisc (-1) 1 = cliffordUnknot 0 0 := by
  refine Subtype.ext ?_
  rw [coe_cliffordHalfDisc_neg_one, coe_cliffordUnknot, cliffordCircle_eq_cliffordDiscPoint,
    cos_zero, sin_zero]
  simp

/-- The real and imaginary parts of a point of the unit circle through its argument. -/
theorem re_im_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u.re = cos u.arg ∧ u.im = sin u.arg := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  rw [Complex.cos_arg hu0, Complex.sin_arg, hu, div_one, div_one]
  exact ⟨rfl, rfl⟩

/-- The point of the complex plane with the real part `cos a` and the imaginary part `sin a`
has norm one. -/
theorem norm_mk_cos_sin (a : ℝ) : ‖(⟨cos a, sin a⟩ : ℂ)‖ = 1 := by
  have h1 : ‖(⟨cos a, sin a⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have := sin_sq_add_cos_sq a
    nlinarith
  have h2 : 0 ≤ ‖(⟨cos a, sin a⟩ : ℂ)‖ := norm_nonneg _
  nlinarith

/-- The round side of the first half disc is the arc of the knot from `t = 0` to `t = π`: the
point `e^{i(π - t)}` of the half circle is sent to the point of parameter `t`. -/
theorem cliffordHalfDisc_one_image :
    cliffordHalfDisc 1 '' {u : ℂ | ‖u‖ = 1 ∧ 0 ≤ u.im} = cliffordUnknot 0 '' Icc 0 π := by
  ext x
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    obtain ⟨hre, him⟩ := re_im_of_norm_eq_one hu1
    refine ⟨π - u.arg, ⟨by linarith [Complex.arg_le_pi u],
      by linarith [Complex.arg_nonneg_iff.2 hu2]⟩, Subtype.ext ?_⟩
    rw [coe_cliffordUnknot, coe_cliffordHalfDisc_one, cliffordCircle_eq_cliffordDiscPoint,
      cos_pi_sub, sin_pi_sub, hre, him]
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨⟨cos (π - t), sin (π - t)⟩, ⟨norm_mk_cos_sin _, ?_⟩, Subtype.ext ?_⟩
    · rw [sin_pi_sub]
      exact sin_nonneg_of_nonneg_of_le_pi ht1 ht2
    · rw [coe_cliffordUnknot, coe_cliffordHalfDisc_one, cliffordCircle_eq_cliffordDiscPoint,
        cos_pi_sub, sin_pi_sub, neg_neg]

/-- The round side of the second half disc is the arc of the knot from `t = π` to `t = 2π`:
the point `e^{i(2π - t)}` of the half circle is sent to the point of parameter `t`. -/
theorem cliffordHalfDisc_neg_one_image :
    cliffordHalfDisc (-1) '' {u : ℂ | ‖u‖ = 1 ∧ 0 ≤ u.im} =
      cliffordUnknot 0 '' Icc π (0 + 2 * π) := by
  rw [zero_add]
  ext x
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    obtain ⟨hre, him⟩ := re_im_of_norm_eq_one hu1
    refine ⟨2 * π - u.arg, ⟨by linarith [Complex.arg_le_pi u],
      by linarith [Complex.arg_nonneg_iff.2 hu2]⟩, Subtype.ext ?_⟩
    rw [coe_cliffordUnknot, coe_cliffordHalfDisc_neg_one, cliffordCircle_eq_cliffordDiscPoint,
      cos_two_pi_sub, sin_two_pi_sub, hre, him, neg_neg]
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨⟨cos (2 * π - t), sin (2 * π - t)⟩, ⟨norm_mk_cos_sin _, ?_⟩, Subtype.ext ?_⟩
    · rw [sin_two_pi_sub]
      have h := sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at h
      exact h
    · rw [coe_cliffordUnknot, coe_cliffordHalfDisc_neg_one, cliffordCircle_eq_cliffordDiscPoint,
        cos_two_pi_sub, sin_two_pi_sub]

/-- On the straight side of the first half disc the third coordinate is not negative: the
straight side misses the circle `u ↦ (u / √2, -1 / √2)`. -/
theorem cliffordHalfDisc_one_apply_two_nonneg {u : ℂ} (hu : ‖u‖ ≤ 1) (him : u.im = 0) :
    0 ≤ (cliffordHalfDisc 1 u : EuclideanSpace ℝ (Fin 4)) 2 := by
  have hre : |u.re| ≤ 1 := (Complex.abs_re_le_norm u).trans hu
  rw [coe_cliffordHalfDisc_one, (cliffordDiscPoint_apply _ _).2.2.1, him]
  have h1 := abs_le.1 hre
  exact div_nonneg (by linarith) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))

/-- On the straight side of the second half disc the first coordinate is not negative: the
straight side misses the circle `u ↦ (-1 / √2, u / √2)`. -/
theorem cliffordHalfDisc_neg_one_apply_zero_nonneg {u : ℂ} (hu : ‖u‖ ≤ 1) (him : u.im = 0) :
    0 ≤ (cliffordHalfDisc (-1) u : EuclideanSpace ℝ (Fin 4)) 0 := by
  have hre : |u.re| ≤ 1 := (Complex.abs_re_le_norm u).trans hu
  rw [coe_cliffordHalfDisc_neg_one, (cliffordDiscPoint_apply _ _).1, him]
  have h1 := abs_le.1 hre
  exact div_nonneg (by linarith) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))

end Knot
