/-
The coordinate ball at a crossing of two straight strands of the torus.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.SurfaceChart

/-!
# The ball at a crossing of two straight strands

Two strands of slopes `p < q` in the first angle cross at the point `(θ₀, Y₀)` at the height `H₀`.
The affine map which takes the first two axes to the two strands, at the scale `c`, and the third
axis to the heights, at the scale `μ`, is an oriented coordinate ball of the thickened torus.  The
file also gives the cut-off function used to tilt and to raise the strands near the ball.

## Main definitions and results

* `Homfly.TorusLoop.crossingBall θ₀ Y₀ H₀ c p q μ`, `Homfly.TorusLoop.isOrientedBall_crossingBall`.
* `Homfly.TorusLoop.plateau R`, with `Homfly.TorusLoop.exists_radius`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Skein Set
open scoped Manifold ContDiff

/-- The affine map to the thickened torus which takes the first two axes to the strands of slopes
`p` and `q` through `(θ₀, Y₀)` at the scale `c` and the third axis to the heights about `H₀` at
the scale `μ`. -/
def crossingBall (θ₀ Y₀ H₀ c p q μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (Circle × Circle) × ℝ :=
  ((Circle.exp (θ₀ + c * (x 0 + x 1)), Circle.exp (Y₀ + c * (p * x 0 + q * x 1))), H₀ + μ * x 2)

/-- Two real numbers at distance less than `2π` with the same point on the circle are equal. -/
theorem eq_of_exp_eq {x x' : ℝ} (h : Circle.exp x = Circle.exp x')
    (hlt : |x - x'| < 2 * Real.pi) : x = x' := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h
  rw [hj, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
    mul_lt_iff_lt_one_left Real.two_pi_pos, ← Int.cast_abs] at hlt
  have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [hj, hj0, Int.cast_zero, zero_mul, add_zero]

variable {θ₀ Y₀ H₀ c p q μ : ℝ}

/-- The two plane coordinates of a point of the ball are bounded by the scale. -/
theorem abs_coord_le (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standardBall) :
    |c * (x 0 + x 1)| ≤ 6 * c ∧ |c * (p * x 0 + q * x 1)| ≤ 3 * c * (|p| + |q|) := by
  have h0 := hx 0
  have h1 := hx 1
  constructor
  · rw [abs_mul, abs_of_nonneg hc]
    nlinarith [abs_add_le (x 0) (x 1)]
  · rw [abs_mul, abs_of_nonneg hc]
    have := abs_add_le (p * x 0) (q * x 1)
    rw [abs_mul, abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg p),
      mul_le_mul_of_nonneg_left h1 (abs_nonneg q)]

/-- **The ball at a crossing** is an oriented coordinate ball, the strand of smaller slope along
the first axis. -/
theorem isOrientedBall_crossingBall (hc : 0 < c) (hμ : 0 < μ) (hpq : p < q) (hc₁ : 12 * c < 1)
    (hc₂ : 6 * c * (|p| + |q|) < 1) :
    IsOrientedBall (thickenedOrientation Surface.torusOrientation)
      (crossingBall θ₀ Y₀ H₀ c p q μ) := by
  set ψ : ℝ × ℝ → Circle × Circle := fun r =>
    (Circle.exp (θ₀ + r.1), Circle.exp (Y₀ + r.2)) with hψ
  have hψs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ ψ :=
    (contMDiff_circleExp.comp ((contDiff_const.add contDiff_id).contMDiff.comp
      contMDiff_fst)).prodMk (contMDiff_circleExp.comp
        ((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_snd))
  have hψo : (Manifold3.realLine.prod Manifold3.realLine).Preserves Surface.torusOrientation ψ := by
    intro r
    have hd : HasFDerivAt (fun r : ℝ × ℝ => (θ₀ + r.1, Y₀ + r.2))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) r :=
      ((hasFDerivAt_id r).const_add (θ₀, Y₀)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    exact Manifold.Orientation.PreservesAt.comp (g := Prod.map Circle.exp Circle.exp)
      (f := fun r : ℝ × ℝ => (θ₀ + r.1, Y₀ + r.2)) (Surface.preserves_torusCover _)
      (Manifold.Orientation.preservesAt_plane_of_det_pos rfl rfl hd (by simp))
      ((Manifold.mdifferentiableAt_circleExp _).prodMap' (Manifold.mdifferentiableAt_circleExp _))
      (Manifold.hasMFDerivAt_plane hd).mdifferentiableAt
  have hh : Manifold3.realLine.Preserves Manifold3.realLine fun z => H₀ + μ * z :=
    Height.preserves_ofModel_real _ fun z => by simpa using hμ
  have hplane : (Manifold.Orientation.euclidean 3).Preserves
      (Surface.torusOrientation.prod Manifold3.realLine)
      fun x : EuclideanSpace ℝ (Fin 3) => (ψ (c * x 0 + c * x 1, c * p * x 0 + c * q * x 1), x 2) :=
    preserves_planeChart_linear (hψs.mdifferentiable (by simp)) hψo
      (by nlinarith [mul_pos (mul_pos hc hc) (sub_pos.2 hpq)])
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      fun x : EuclideanSpace ℝ (Fin 3) =>
        (ψ (c * x 0 + c * x 1, c * p * x 0 + c * q * x 1), x 2) := by
    have hx : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    exact (hψs.comp (((contDiff_const.mul (hx 0)).add (contDiff_const.mul (hx 1))).contMDiff.prodMk
      ((contDiff_const.mul (hx 0)).add (contDiff_const.mul (hx 1))).contMDiff)).prodMk
      (hx 2).contMDiff
  have hhs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : Circle × Circle → Circle × Circle) fun z : ℝ => H₀ + μ * z) :=
    contMDiff_id.prodMap (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have heq : crossingBall θ₀ Y₀ H₀ c p q μ =
      Prod.map (id : Circle × Circle → Circle × Circle) (fun z => H₀ + μ * z) ∘
        fun x => (ψ (c * x 0 + c * x 1, c * p * x 0 + c * q * x 1), x 2) := by
    funext x
    simp [crossingBall, hψ, mul_add, mul_assoc]
  refine ⟨heq ▸ hhs.comp hsm, ?_, ?_⟩
  · rw [heq]
    intro x
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) hh
        mdifferentiable_id
        ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.mdifferentiable
          (n := ∞) (by simp)) _)
      (hplane x) (hhs.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  · intro x hx x' hx' he
    simp only [crossingBall, Prod.mk.injEq] at he
    obtain ⟨⟨e1, e2⟩, e3⟩ := he
    obtain ⟨b1, b2⟩ := abs_coord_le (p := p) (q := q) hc.le hx
    obtain ⟨b1', b2'⟩ := abs_coord_le (p := p) (q := q) hc.le hx'
    have hπ := Real.two_le_pi
    have f1 := eq_of_exp_eq e1 (by rw [abs_lt]; rw [abs_le] at b1 b1'; constructor <;> linarith)
    have f2 := eq_of_exp_eq e2 (by rw [abs_lt]; rw [abs_le] at b2 b2'; constructor <;> linarith)
    have g1 : x 0 + x 1 = x' 0 + x' 1 := mul_left_cancel₀ hc.ne' (add_left_cancel f1)
    have g2 : p * x 0 + q * x 1 = p * x' 0 + q * x' 1 :=
        mul_left_cancel₀ hc.ne' (add_left_cancel f2)
    have g3 : x 2 = x' 2 := mul_left_cancel₀ hμ.ne' (add_left_cancel e3)
    have g4 : x 1 = x' 1 := mul_left_cancel₀ (sub_pos.2 hpq).ne' (by linear_combination g2 - p * g1)
    ext i
    fin_cases i
    exacts [by simpa [g4] using g1, g4, g3]

/-- The cut-off of radius `R`: it is `1` for `|u| ≤ R` and `0` for `|u| ≥ 3/2 R`. -/
def plateau (R u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u * u / (R * R))

/-- The cut-off is smooth. -/
theorem contDiff_plateau (R : ℝ) : ContDiff ℝ ∞ (plateau R) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.mul contDiff_id).div_const _))

/-- The cut-off lies between `0` and `1`. -/
theorem plateau_mem (R u : ℝ) : plateau R u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off is `1` near the origin. -/
theorem plateau_eq_one {R u : ℝ} (h : |u| ≤ R) : plateau R u = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : u * u / (R * R) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (mul_self_nonneg R)
    rw [← abs_mul_abs_self]
    exact mul_self_le_mul_self (abs_nonneg u) h
  linarith

/-- The cut-off vanishes away from the origin. -/
theorem plateau_eq_zero {R u : ℝ} (hR : 0 < R) (h : 3 / 2 * R ≤ |u|) : plateau R u = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 3 / 2 * R * (3 / 2 * R) ≤ u * u := by
    rw [← abs_mul_abs_self u]
    exact mul_self_le_mul_self (by linarith) h
  have : 2 ≤ u * u / (R * R) := by
    rw [le_div_iff₀ (mul_pos hR hR)]
    nlinarith [mul_pos hR hR]
  linarith

/-- There is a radius, at least `12`, at which the cut-off is slowly varying. -/
theorem exists_radius : ∃ R, 12 ≤ R ∧ ∀ u, |deriv (plateau R) u| < 4 := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ u, |deriv Real.smoothTransition u| ≤ D := by
    have hc : Continuous (deriv Real.smoothTransition) :=
      Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hc.continuousOn
    refine ⟨max D 0, fun u => ?_⟩
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · exact ((Real.norm_eq_abs _).symm.le.trans (hD u hu)).trans (le_max_left _ _)
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [abs_eq_zero]
      rcases not_and_or.1 hu with h | h
      · refine Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_ |>.trans (deriv_const _ _)
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      · refine Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_ |>.trans (deriv_const _ _)
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  refine ⟨12 + D, by linarith, fun u => ?_⟩
  set R := 12 + D with hR
  have hR0 : 0 < R := by linarith
  by_cases hu : 2 * R < |u|
  · have h0 : deriv (plateau R) u = 0 := by
      refine Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_ |>.trans (deriv_const _ _)
      filter_upwards [(continuous_abs.tendsto u).eventually (Ioi_mem_nhds hu)] with x hx
      exact plateau_eq_zero hR0 (by linarith [show 2 * R < |x| from hx])
    rw [h0, abs_zero]
    norm_num
  · have hd : HasDerivAt (plateau R)
        (deriv Real.smoothTransition (2 - u * u / (R * R)) * -((u + u) / (R * R))) u := by
      have h1 : HasDerivAt (fun x : ℝ => 2 - x * x / (R * R)) (-((u + u) / (R * R))) u :=
        ((((hasDerivAt_id u).mul (hasDerivAt_id u)).congr_deriv (by simp)).div_const _).const_sub 2
      exact ((Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero)
        _).hasDerivAt.comp u h1
    rw [hd.deriv, abs_mul, abs_neg, abs_div, abs_of_pos (mul_pos hR0 hR0)]
    calc |deriv Real.smoothTransition (2 - u * u / (R * R))| * (|u + u| / (R * R))
        ≤ D * (4 * R / (R * R)) := by
          refine mul_le_mul (hD _) ?_ (by positivity) hD0
          gcongr
          linarith [abs_add_le u u]
      _ = 4 * (D / R) := by field_simp
      _ < 4 * 1 := by
          gcongr
          rw [div_lt_one hR0]
          linarith
      _ = 4 := mul_one 4

end Homfly.TorusLoop
