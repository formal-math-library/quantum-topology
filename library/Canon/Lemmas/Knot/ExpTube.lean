/-
An explicit tubular neighbourhood of the round circle in Euclidean 3-space.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.ProductCurve

/-!
# The exponential tube of the round circle

The map `(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)` of `ℝ × ℂ` into `ℝ³` wraps the plane
`ℂ` around the round circle `t ↦ (cos t, sin t, 0)`: in cylindrical coordinates `(r, t, z)` it is
`r = e^{Re w}`, `z = Im w`.  It is smooth, `2π`-periodic in `t`, injective modulo the period, has
injective differential, and restricts to the round circle on `ℝ × {0}`; its image is the
complement of the `z`-axis.  These are the clauses of a tubular neighbourhood of the unknot,
proved here for the bare map, without the structure `Knot.Tube`.

Composing with the map `w ↦ (e^{2πiw} - 1) / (2πi)` of the plane, a local diffeomorphism that
fixes `0` and is not injective, gives a map with all these properties except injectivity.

The translates of the exponential tube along the first axis are tubes of the translated circles;
those around the circles with centres `(0, 0, 0)` and `(3, 0, 0)` overlap.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace ExpTube

/-- The exponential tube of the round circle: `(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)`. -/
def tubeFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp p.2.re * Real.cos p.1, Real.exp p.2.re * Real.sin p.1, p.2.im]

theorem tubeFun_apply_zero (p : ℝ × ℂ) : tubeFun p 0 = Real.exp p.2.re * Real.cos p.1 := rfl

theorem tubeFun_apply_one (p : ℝ × ℂ) : tubeFun p 1 = Real.exp p.2.re * Real.sin p.1 := rfl

theorem tubeFun_apply_two (p : ℝ × ℂ) : tubeFun p 2 = p.2.im := rfl

/-- The exponential tube is smooth. -/
theorem contDiff_tubeFun : ContDiff ℝ ∞ tubeFun := by
  rw [contDiff_euclidean]
  intro i
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  fin_cases i
  · exact (Real.contDiff_exp.comp hre).mul (Real.contDiff_cos.comp contDiff_fst)
  · exact (Real.contDiff_exp.comp hre).mul (Real.contDiff_sin.comp contDiff_fst)
  · exact him

/-- The exponential tube has period `2π` in the circle variable. -/
theorem tubeFun_add_two_pi (t : ℝ) (w : ℂ) : tubeFun (t + 2 * Real.pi, w) = tubeFun (t, w) := by
  simp only [tubeFun, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- On `ℝ × {0}` the exponential tube is the round circle. -/
theorem tubeFun_zero (t : ℝ) : tubeFun (t, 0) = unknotCurve t := by
  simp [tubeFun, unknotCurve]

/-- The sum of the squares of the first two coordinates of a point of the tube. -/
theorem tubeFun_sq_add_sq (p : ℝ × ℂ) :
    tubeFun p 0 ^ 2 + tubeFun p 1 ^ 2 = Real.exp p.2.re ^ 2 := by
  rw [tubeFun_apply_zero, tubeFun_apply_one]
  linear_combination Real.exp p.2.re ^ 2 * Real.cos_sq_add_sin_sq p.1

/-- Two points of `ℝ × ℂ` with the same image under the exponential tube have the same disc
coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem tubeFun_injective {p q : ℝ × ℂ} (h : tubeFun p = tubeFun q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
  have h0 : Real.exp p.2.re * Real.cos p.1 = Real.exp q.2.re * Real.cos q.1 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.exp p.2.re * Real.sin p.1 = Real.exp q.2.re * Real.sin q.1 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : p.2.im = q.2.im := congrFun (congrArg WithLp.ofLp h) 2
  have hsq : Real.exp p.2.re ^ 2 = Real.exp q.2.re ^ 2 := by
    rw [← tubeFun_sq_add_sq, ← tubeFun_sq_add_sq, h]
  have hexp : Real.exp p.2.re = Real.exp q.2.re :=
    (pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).1 hsq
  have hre : p.2.re = q.2.re := Real.exp_injective hexp
  have hc : Real.cos p.1 = Real.cos q.1 := by
    rw [hexp] at h0
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h0
  have hs : Real.sin p.1 = Real.sin q.1 := by
    rw [hexp] at h1
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h1
  exact ⟨Complex.ext hre h2, exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs⟩


/-- The derivative of the exponential tube along the line through `p` with direction `v`. -/
theorem hasDerivAt_tubeFun_line (p v : ℝ × ℂ) :
    HasDerivAt (fun s : ℝ => tubeFun (p + s • v))
      !₂[Real.exp p.2.re * (v.2.re * Real.cos p.1 - v.1 * Real.sin p.1),
        Real.exp p.2.re * (v.2.re * Real.sin p.1 + v.1 * Real.cos p.1), v.2.im] 0 := by
  have ht : HasDerivAt (fun s : ℝ => (p + s • v).1) v.1 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
    simpa using h
  have hre : HasDerivAt (fun s : ℝ => (p + s • v).2.re) v.2.re 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add p.2.re
    simpa using h
  have him : HasDerivAt (fun s : ℝ => (p + s • v).2.im) v.2.im 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add p.2.im
    simpa using h
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h := hre.exp.mul ht.cos
    simp only [zero_smul, add_zero] at h
    have e : Real.exp p.2.re * v.2.re * Real.cos p.1 + Real.exp p.2.re * (-Real.sin p.1 * v.1) =
        Real.exp p.2.re * (v.2.re * Real.cos p.1 - v.1 * Real.sin p.1) := by ring
    rw [e] at h
    exact h
  · have h := hre.exp.mul ht.sin
    simp only [zero_smul, add_zero] at h
    have e : Real.exp p.2.re * v.2.re * Real.sin p.1 + Real.exp p.2.re * (Real.cos p.1 * v.1) =
        Real.exp p.2.re * (v.2.re * Real.sin p.1 + v.1 * Real.cos p.1) := by ring
    rw [e] at h
    exact h
  · exact him

/-- The derivative of the exponential tube at `p`, applied to the vector `v`. -/
theorem fderiv_tubeFun_apply (p v : ℝ × ℂ) :
    fderiv ℝ tubeFun p v =
      !₂[Real.exp p.2.re * (v.2.re * Real.cos p.1 - v.1 * Real.sin p.1),
        Real.exp p.2.re * (v.2.re * Real.sin p.1 + v.1 * Real.cos p.1), v.2.im] := by
  have hd : HasFDerivAt tubeFun (fderiv ℝ tubeFun p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (contDiff_tubeFun.differentiable (by simp) p).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    simpa using h
  have hcomp : HasDerivAt (fun s : ℝ => tubeFun (p + s • v)) (fderiv ℝ tubeFun p v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => p + s • v) (0 : ℝ) hd hline
  exact hcomp.unique (hasDerivAt_tubeFun_line p v)

/-- The derivative of the exponential tube is injective at every point. -/
theorem fderiv_tubeFun_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ tubeFun p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_tubeFun_apply] at hv
  have h0 : Real.exp p.2.re * (v.2.re * Real.cos p.1 - v.1 * Real.sin p.1) = 0 :=
    congrFun (congrArg WithLp.ofLp hv) 0
  have h1 : Real.exp p.2.re * (v.2.re * Real.sin p.1 + v.1 * Real.cos p.1) = 0 :=
    congrFun (congrArg WithLp.ofLp hv) 1
  have h2 : v.2.im = 0 := congrFun (congrArg WithLp.ofLp hv) 2
  have h0' := (mul_eq_zero.1 h0).resolve_left (Real.exp_pos _).ne'
  have h1' := (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  have hre : v.2.re = 0 := by
    linear_combination Real.cos p.1 * h0' + Real.sin p.1 * h1' -
      v.2.re * Real.cos_sq_add_sin_sq p.1
  have h1v : v.1 = 0 := by
    linear_combination Real.cos p.1 * h1' - Real.sin p.1 * h0' -
      v.1 * Real.cos_sq_add_sin_sq p.1
  exact Prod.ext h1v (Complex.ext hre h2)

/-- The exponential tube is a smooth map of manifolds. -/
theorem contMDiff_tubeFun : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tubeFun :=
  Tube.contMDiff_of_contDiff contDiff_tubeFun

/-- The differential of the exponential tube, as a map of manifolds, is injective. -/
theorem mfderiv_tubeFun_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) tubeFun p) := by
  rw [Tube.mfderiv_eq_fderiv_of_euclidean]
  exact fderiv_tubeFun_injective p

/-- The image under the exponential tube of the points whose disc coordinate lies in a set `S`
of the plane: the points `x` off the `z`-axis for which `log r + i z` lies in `S`, where
`r = √(x₀² + x₁²)` and `z = x₂`. -/
theorem tubeFun_image (S : Set ℂ) :
    tubeFun '' (Set.univ ×ˢ S) =
      {x | 0 < x 0 ^ 2 + x 1 ^ 2 ∧ (⟨Real.log (x 0 ^ 2 + x 1 ^ 2) / 2, x 2⟩ : ℂ) ∈ S} := by
  ext x
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    have hsq := tubeFun_sq_add_sq p
    have hlog : Real.log (tubeFun p 0 ^ 2 + tubeFun p 1 ^ 2) / 2 = p.2.re := by
      rw [hsq, Real.log_pow, Real.log_exp]
      push_cast
      ring
    refine ⟨by rw [hsq]; positivity, ?_⟩
    rw [hlog, tubeFun_apply_two]
    exact hp
  · rintro ⟨hpos, hS⟩
    have hexp : Real.exp (Real.log (x 0 ^ 2 + x 1 ^ 2) / 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log hpos]
    have hr : 0 < Real.exp (Real.log (x 0 ^ 2 + x 1 ^ 2) / 2) := Real.exp_pos _
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq
      (x := x 0 / Real.exp (Real.log (x 0 ^ 2 + x 1 ^ 2) / 2))
      (y := x 1 / Real.exp (Real.log (x 0 ^ 2 + x 1 ^ 2) / 2)) (by
        rw [div_pow, div_pow, ← add_div, hexp]
        exact div_self hpos.ne')
    refine ⟨(t, ⟨Real.log (x 0 ^ 2 + x 1 ^ 2) / 2, x 2⟩), ⟨trivial, hS⟩, ?_⟩
    ext j
    fin_cases j
    · show Real.exp (Real.log (x 0 ^ 2 + x 1 ^ 2) / 2) * Real.cos t = x 0
      rw [hc, mul_div_cancel₀ _ hr.ne']
    · show Real.exp (Real.log (x 0 ^ 2 + x 1 ^ 2) / 2) * Real.sin t = x 1
      rw [hs, mul_div_cancel₀ _ hr.ne']
    · rfl

/-! ### A folded variant that is not injective -/

/-- The map `w ↦ (e^{2πiw} - 1) / (2πi)` of the plane to itself: a local diffeomorphism that
fixes the origin and is not injective, since it has period `1`. -/
def fold (w : ℂ) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I * w) - 1) / (2 * Real.pi * Complex.I)

theorem fold_zero : fold 0 = 0 := by simp [fold]

theorem fold_one : fold 1 = 0 := by simp [fold, Complex.exp_two_pi_mul_I]

/-- The complex derivative of the fold at `w` is `e^{2πiw}`. -/
theorem hasDerivAt_fold (w : ℂ) :
    HasDerivAt fold (Complex.exp (2 * Real.pi * Complex.I * w)) w := by
  have h1 : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * w) (2 * Real.pi * Complex.I) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * Real.pi * Complex.I)
  have h2 := (h1.cexp.sub_const 1).div_const (2 * Real.pi * Complex.I)
  have e : Complex.exp (2 * Real.pi * Complex.I * w) * (2 * Real.pi * Complex.I) /
      (2 * Real.pi * Complex.I) = Complex.exp (2 * Real.pi * Complex.I * w) :=
    mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero
  rw [e] at h2
  exact h2

/-- The fold is smooth. -/
theorem contDiff_fold : ContDiff ℝ ∞ fold := by
  have h : ContDiff ℂ ∞ fold := by
    unfold fold
    exact ((contDiff_const.mul contDiff_id).cexp.sub contDiff_const).div_const _
  exact h.restrict_scalars ℝ

/-- The folded tube: the exponential tube composed with the fold in the disc coordinate. -/
def foldedFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := tubeFun (p.1, fold p.2)

/-- The folded tube is smooth. -/
theorem contDiff_foldedFun : ContDiff ℝ ∞ foldedFun :=
  contDiff_tubeFun.comp (contDiff_fst.prodMk (contDiff_fold.comp contDiff_snd))

/-- The folded tube has period `2π` in the circle variable. -/
theorem foldedFun_add_two_pi (t : ℝ) (w : ℂ) :
    foldedFun (t + 2 * Real.pi, w) = foldedFun (t, w) :=
  tubeFun_add_two_pi t (fold w)

/-- On `ℝ × {0}` the folded tube is the round circle. -/
theorem foldedFun_zero (t : ℝ) : foldedFun (t, 0) = unknotCurve t := by
  rw [foldedFun, fold_zero]
  exact tubeFun_zero t

/-- On `ℝ × {1}` the folded tube is the round circle again: it is not injective. -/
theorem foldedFun_one (t : ℝ) : foldedFun (t, 1) = unknotCurve t := by
  rw [foldedFun, fold_one]
  exact tubeFun_zero t

/-- The derivative of the folded tube is injective at every point. -/
theorem fderiv_foldedFun_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ foldedFun p) := by
  have hf : HasFDerivAt fold
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (2 * Real.pi * Complex.I * p.2))).restrictScalars ℝ) p.2 :=
    (hasDerivAt_fold p.2).hasFDerivAt.restrictScalars ℝ
  have hG : HasFDerivAt (fun q : ℝ × ℂ => (q.1, fold q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (Complex.exp (2 * Real.pi * Complex.I * p.2))).restrictScalars ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk (hf.comp p hasFDerivAt_snd)
  have hT : HasFDerivAt tubeFun (fderiv ℝ tubeFun (p.1, fold p.2)) (p.1, fold p.2) :=
    (contDiff_tubeFun.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt foldedFun _ p := hT.comp p hG
  rw [hcomp.fderiv]
  refine (fderiv_tubeFun_injective _).comp ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : v.1 = 0 := congrArg Prod.fst hv
  have h2 : v.2 * Complex.exp (2 * Real.pi * Complex.I * p.2) = 0 := by
    simpa using congrArg Prod.snd hv
  exact Prod.ext h1 ((mul_eq_zero.1 h2).resolve_right (Complex.exp_ne_zero _))

/-- The folded tube is a smooth map of manifolds. -/
theorem contMDiff_foldedFun : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ foldedFun :=
  Tube.contMDiff_of_contDiff contDiff_foldedFun

/-- The differential of the folded tube, as a map of manifolds, is injective. -/
theorem mfderiv_foldedFun_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) foldedFun p) := by
  rw [Tube.mfderiv_eq_fderiv_of_euclidean]
  exact fderiv_foldedFun_injective p

/-! ### Translates, and two tubes that overlap -/

/-- The exponential tube translated by `c` along the first axis. -/
def shiftFun (c : ℝ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := tubeFun p + !₂[c, 0, 0]

/-- The translated tube is smooth. -/
theorem contDiff_shiftFun (c : ℝ) : ContDiff ℝ ∞ (shiftFun c) :=
  contDiff_tubeFun.add contDiff_const

/-- The translated tube has period `2π` in the circle variable. -/
theorem shiftFun_add_two_pi (c t : ℝ) (w : ℂ) :
    shiftFun c (t + 2 * Real.pi, w) = shiftFun c (t, w) := by
  rw [shiftFun, shiftFun, tubeFun_add_two_pi]

/-- On `ℝ × {0}` the translated tube is the round circle with centre `(c, 0, 0)`. -/
theorem shiftFun_zero (c t : ℝ) : shiftFun c (t, 0) = xyCircle c t := by
  rw [shiftFun, tubeFun_zero]
  ext j
  fin_cases j <;> simp [unknotCurve, xyCircle, add_comm]

/-- The translated tube is injective modulo the period. -/
theorem shiftFun_injective {c : ℝ} {p q : ℝ × ℂ} (h : shiftFun c p = shiftFun c q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) :=
  tubeFun_injective (add_right_cancel h)

/-- The translated tube is a smooth map of manifolds. -/
theorem contMDiff_shiftFun (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (shiftFun c) :=
  Tube.contMDiff_of_contDiff (contDiff_shiftFun c)

/-- The differential of the translated tube, as a map of manifolds, is injective. -/
theorem mfderiv_shiftFun_injective (c : ℝ) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (shiftFun c) p) := by
  rw [Tube.mfderiv_eq_fderiv_of_euclidean]
  have h : fderiv ℝ (shiftFun c) p = fderiv ℝ tubeFun p := fderiv_add_const _
  rw [h]
  exact fderiv_tubeFun_injective p

/-- The exponential tubes around the unit circles with centres `(0, 0, 0)` and `(3, 0, 0)`
overlap: their boundary tori, of radius `e` about the two axes, meet at a point of the plane
`x = 3 / 2`. -/
theorem shiftFun_zero_eq_shiftFun_three :
    shiftFun 0 (Real.arccos (3 / (2 * Real.exp 1)), 1) =
      shiftFun 3 (Real.pi - Real.arccos (3 / (2 * Real.exp 1)), 1) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    exact le_trans (by norm_num) h
  have hcos : Real.cos (Real.arccos (3 / (2 * Real.exp 1))) = 3 / (2 * Real.exp 1) := by
    refine Real.cos_arccos ?_ ?_
    · have : (0 : ℝ) ≤ 3 / (2 * Real.exp 1) := by positivity
      exact le_trans (by norm_num) this
    · rw [div_le_one (by positivity)]
      linarith
  have hmul : Real.exp 1 * (3 / (2 * Real.exp 1)) = 3 / 2 := by
    field_simp
  ext j
  fin_cases j
  · show Real.exp 1 * Real.cos (Real.arccos (3 / (2 * Real.exp 1))) + 0 =
      Real.exp 1 * Real.cos (Real.pi - Real.arccos (3 / (2 * Real.exp 1))) + 3
    rw [Real.cos_pi_sub, hcos, mul_neg, hmul]
    norm_num
  · show Real.exp 1 * Real.sin (Real.arccos (3 / (2 * Real.exp 1))) + 0 =
      Real.exp 1 * Real.sin (Real.pi - Real.arccos (3 / (2 * Real.exp 1))) + 0
    rw [Real.sin_pi_sub]
  · rfl

end ExpTube

end Knot
