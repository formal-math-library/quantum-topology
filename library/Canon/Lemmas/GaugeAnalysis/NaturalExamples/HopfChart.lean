/-
A ball of the 3-sphere whose Hopf link and arc are the two great circles with their quarter circle.
-/
import Canon.InstantonFloer.Meridian
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.HopfBall
import Canon.Lemmas.Knot.SphereRotation

/-!
# The great Hopf link as the link `∅♯` of a ball

With `u = 4 p₀` and `q = 16 |p|²` the map `p ↦ (2u - q, 4 p₁, q - 1, 4 p₂)` of `ℝ³` into `ℝ⁴`,
divided by its length, is an injective immersion into the 3-sphere.  It carries the standard circle
of a Hopf ball into the great circle `x₂ = x₃ = 0`, the boundary of the standard meridian disk
into `x₀ = x₁ = 0` and the radius onto the quarter circle between them.  So the empty link has a
ball whose `∅♯` is the Hopf link with its arc on which the complex is computed.

## Main results

* `GaugeAnalysis.NaturalExamples.hopfChartBall`: the ball.
* `GaugeAnalysis.NaturalExamples.carrier_hopfChartBall`: its two circles are the great circles.
* `GaugeAnalysis.NaturalExamples.singularSet_hopfChartBall`: its arc is the quarter circle.
-/

open scoped Manifold ContDiff Quaternion
open Metric Set SingularInstanton

noncomputable section

namespace GaugeAnalysis.NaturalExamples

/-- The vector `(2u - q, 4 p₁, q - 1, 4 p₂)` for `u = 4 p₀`, `q = 16 |p|²`. -/
def chartVector (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[8 * p 0 - 16 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2), 4 * p 1,
    16 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - 1, 4 * p 2]

/-- The vector has no zero. -/
theorem chartVector_ne_zero (p : EuclideanSpace ℝ (Fin 3)) : chartVector p ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp [chartVector] at h0 h1 h2 h3
  simp only [h1, h3] at h0 h2
  nlinarith [sq_nonneg (p 0 - 1 / 8), sq_nonneg (p 0)]

/-- The vector is a smooth function. -/
theorem contDiff_chartVector : ContDiff ℝ ∞ chartVector := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have hq : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 :=
    (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.mul (h 0)).sub (contDiff_const.mul hq)
  · exact contDiff_const.mul (h 1)
  · exact (contDiff_const.mul hq).sub contDiff_const
  · exact contDiff_const.mul (h 2)

/-- The vector divided by its length. -/
def chartUnit (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  ‖chartVector p‖⁻¹ • chartVector p

/-- The vector divided by its length lies on the unit sphere. -/
theorem chartUnit_mem_sphere (p : EuclideanSpace ℝ (Fin 3)) :
    chartUnit p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, chartUnit, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (chartVector_ne_zero p))]

/-- The vector divided by its length is smooth. -/
theorem contDiff_chartUnit : ContDiff ℝ ∞ chartUnit :=
  ((contDiff_chartVector.norm ℝ chartVector_ne_zero).inv
    fun p => norm_ne_zero_iff.2 (chartVector_ne_zero p)).smul contDiff_chartVector

/-- The vector is its length times its direction. -/
theorem norm_smul_chartUnit (p : EuclideanSpace ℝ (Fin 3)) :
    ‖chartVector p‖ • chartUnit p = chartVector p := by
  rw [chartUnit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (chartVector_ne_zero p)), one_smul]

/-- The map of `ℝ³` into the 3-sphere. -/
def hopfChart (p : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨chartUnit p, chartUnit_mem_sphere p⟩

/-- The map into the sphere is smooth. -/
theorem contMDiff_hopfChart : ContMDiff (𝓡 3) (𝓡 3) ∞ hopfChart :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  contDiff_chartUnit.contMDiff.codRestrict_sphere chartUnit_mem_sphere

/-- The map is injective. -/
theorem hopfChart_injective : Function.Injective hopfChart := by
  intro p p' h
  have hu : chartUnit p = chartUnit p' := congrArg Subtype.val h
  obtain ⟨l, hl, e⟩ : ∃ l : ℝ, 0 < l ∧ chartVector p' = l • chartVector p :=
    ⟨‖chartVector p'‖ / ‖chartVector p‖,
      div_pos (norm_pos_iff.2 (chartVector_ne_zero p')) (norm_pos_iff.2 (chartVector_ne_zero p)), by
        refine (norm_smul_chartUnit p').symm.trans ?_
        rw [← hu, chartUnit, smul_smul, div_eq_mul_inv]⟩
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) e
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) e
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) e
  have e3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) e
  simp [chartVector] at e0 e1 e2 e3
  have h8 : 8 * p' 0 = l * (8 * p 0 - 1) + 1 := by linarith
  have k1 : p' 1 = l * p 1 := by linarith
  have k3 : p' 2 = l * p 2 := by linarith
  have hA : (l - 1) *
      (l * ((8 * p 0 - 1) ^ 2 / 4 + 16 * (p 1 ^ 2 + p 2 ^ 2)) + 3 / 4) = 0 := by
    have k0 : p' 0 = (l * (8 * p 0 - 1) + 1) / 8 := by linarith
    rw [k0, k1, k3] at e2
    linear_combination e2
  have hl1 : l = 1 := by
    rcases mul_eq_zero.1 hA with h' | h'
    · linarith
    · nlinarith [sq_nonneg (8 * p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2)]
  subst hl1
  ext i
  fin_cases i
  · show p 0 = p' 0
    linarith
  · show p 1 = p' 1
    linarith
  · show p 2 = p' 2
    linarith

/-- The derivative of the vector along a line. -/
theorem hasDerivAt_chartVector_line (p v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => chartVector (p + t • v))
      (!₂[8 * v 0 - 32 * (p 0 * v 0 + p 1 * v 1 + p 2 * v 2), 4 * v 1,
        32 * (p 0 * v 0 + p 1 * v 1 + p 2 * v 2), 4 * v 2] : EuclideanSpace ℝ (Fin 4)) 0 := by
  have h : ∀ i, HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have hq := (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · refine (((h 0).const_mul 8).sub (hq.const_mul 16)).congr_deriv ?_
    simp
    ring
  · exact (h 1).const_mul 4
  · refine ((hq.const_mul 16).sub_const 1).congr_deriv ?_
    simp
    ring
  · exact (h 2).const_mul 4

/-- The map is an immersion into `ℝ⁴`. -/
theorem fderiv_chartUnit_injective (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ chartUnit p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hc : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hF : HasDerivAt (fun t : ℝ => chartUnit (p + t • v)) 0 0 := by
    have h := ((contDiff_chartUnit.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hc (by simp)
    rwa [hv] at h
  have hV := hasDerivAt_chartVector_line p v
  have hN : DifferentiableAt ℝ (fun t : ℝ => ‖chartVector (p + t • v)‖) 0 :=
    hV.differentiableAt.norm ℝ (chartVector_ne_zero _)
  have hP : HasDerivAt (fun t : ℝ => chartVector (p + t • v))
      (deriv (fun t : ℝ => ‖chartVector (p + t • v)‖) 0 • chartUnit p) 0 := by
    have h := hN.hasDerivAt.smul hF
    simp only [Pi.smul_def', norm_smul_chartUnit, smul_zero, zero_add, zero_smul, add_zero] at h
    exact h
  obtain ⟨κ, e⟩ : ∃ κ : ℝ, (!₂[8 * v 0 - 32 * (p 0 * v 0 + p 1 * v 1 + p 2 * v 2), 4 * v 1,
      32 * (p 0 * v 0 + p 1 * v 1 + p 2 * v 2), 4 * v 2] : EuclideanSpace ℝ (Fin 4)) =
        κ • chartVector p :=
    ⟨deriv (fun t : ℝ => ‖chartVector (p + t • v)‖) 0 * ‖chartVector p‖⁻¹, by
      rw [hV.unique hP, chartUnit, smul_smul]⟩
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) e
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) e
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) e
  have e3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) e
  simp [chartVector] at e0 e1 e2 e3
  have k0 : v 0 = κ * (8 * p 0 - 1) / 8 := by linarith
  have k1 : v 1 = κ * p 1 := by linarith
  have k2 : v 2 = κ * p 2 := by linarith
  rw [k0, k1, k2] at e2
  have hκ : κ * (16 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - 4 * p 0 + 1) = 0 := by
    linear_combination e2
  have hκ0 : κ = 0 := (mul_eq_zero.1 hκ).resolve_right (by
    nlinarith [sq_nonneg (4 * p 0 - 1 / 2), sq_nonneg (p 1), sq_nonneg (p 2)])
  subst hκ0
  ext i
  fin_cases i
  · simpa using k0
  · simpa using k1
  · simpa using k2

/-- The map is an immersion into the sphere. -/
theorem mfderiv_hopfChart_injective (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) hopfChart p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro a b hab
  apply fderiv_chartUnit_injective p
  have h : fderiv ℝ chartUnit p =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (hopfChart p)).comp (mfderiv (𝓡 3) (𝓡 3) hopfChart p) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp p ((contMDiff_coe_sphere (n := 3) (m := 1)).mdifferentiableAt (by simp))
      (contMDiff_hopfChart.mdifferentiableAt (by simp))
  exact (congrArg (fun φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) => φ a) h).trans
    ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (hopfChart p)) hab).trans (congrArg
        (fun φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) => φ b) h).symm)

/-- The ball of the empty link given by the map, for which `∅♯` is the great Hopf link. -/
def hopfChartBall : HopfBall (Knot.trivialLink 0).toSphere where
  toFun := hopfChart
  contMDiff' := contMDiff_hopfChart
  mfderiv_injective' p _ := mfderiv_hopfChart_injective p
  injOn' := hopfChart_injective.injOn
  apply_ne' := fun _ _ j => j.elim0

/-- The vectors along the boundary of the standard meridian disk. -/
theorem chartVector_ballDisk_exp (θ : ℝ) :
    chartVector (ballDisk (Complex.exp (θ * Complex.I))) =
      !₂[0, 0, 1 + 2 * Real.cos θ, -Real.sin θ] := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [ballDisk_exp]
  ext k
  fin_cases k <;> simp [chartVector] <;> linarith

/-- The vectors along the standard circle. -/
theorem chartVector_ballCircle (θ : ℝ) :
    chartVector (ballCircle θ) = !₂[2 * Real.cos θ - 1, Real.sin θ, 0, 0] := by
  have h := Real.sin_sq_add_cos_sq θ
  ext k
  fin_cases k <;> simp [chartVector, ballCircle] <;> linarith

/-- The vectors along the radius. -/
theorem chartVector_radius (s : ℝ) :
    chartVector (ballDisk (s : ℂ)) = !₂[1 - s ^ 2, 0, s ^ 2 + 2 * s, 0] := by
  ext k
  fin_cases k <;> simp [chartVector, ballDisk] <;> ring

/-- A ray from the origin meets the circle of radius `2` and `1` around `(e, 0)`, `|e| = 1`. -/
theorem exists_ray_point {e c s : ℝ} (he : e ^ 2 = 1) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ l θ : ℝ, 0 < l ∧ e + 2 * Real.cos θ = l * c ∧ Real.sin θ = l * s := by
  have hA : 0 < c ^ 2 / 4 + s ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg c]
  set A := c ^ 2 / 4 + s ^ 2
  set D := Real.sqrt ((e * c / 2) ^ 2 + 3 * A)
  have hD : D ^ 2 = (e * c / 2) ^ 2 + 3 * A := Real.sq_sqrt (by positivity)
  have hlt : -(e * c / 2) < D := by
    rcases lt_or_ge (D + e * c / 2) 0 with h' | h'
    · nlinarith [Real.sqrt_nonneg ((e * c / 2) ^ 2 + 3 * A)]
    · rcases h'.lt_or_eq with h'' | h''
      · linarith
      · have hDe : D = -(e * c / 2) := by linarith
        rw [hDe, neg_sq] at hD
        linarith
  set l := (e * c / 2 + D) / (2 * A)
  have hl : 0 < l := div_pos (by linarith) (by positivity)
  have hl2 : 2 * A * l = e * c / 2 + D := mul_div_cancel₀ _ (by positivity)
  have hq : A * l ^ 2 - e * c / 2 * l - 3 / 4 = 0 := by
    refine mul_left_cancel₀ (a := 4 * A) (by positivity) ?_
    linear_combination (2 * A * l - e * c / 2 + D) * hl2 + hD
  have hn : ((l * c - e) / 2) ^ 2 + (l * s) ^ 2 = 1 := by
    linear_combination hq + (1 / 4 : ℝ) * he
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨(l * c - e) / 2, l * s⟩ := ⟨_, rfl⟩
  have hz1 : ‖z‖ = 1 := by
    rw [hz, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linear_combination hn
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz1]; norm_num)
  refine ⟨l, Complex.arg z, hl, ?_, ?_⟩
  · rw [Complex.cos_arg hz0, hz1, hz]
    simp
    ring
  · rw [Complex.sin_arg, hz1, hz]
    simp

/-- A unit vector proportional to the vector of a point is the image of the point. -/
theorem chartUnit_eq_of_smul {p : EuclideanSpace ℝ (Fin 3)} {l : ℝ} (hl : 0 ≤ l)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h : chartVector p = l • y) :
    chartUnit p = y := by
  have hn : ‖chartVector p‖ = l := by
    rw [h, norm_smul, hy, Real.norm_of_nonneg hl, mul_one]
  have hl0 : l ≠ 0 := hn ▸ norm_ne_zero_iff.2 (chartVector_ne_zero p)
  rw [chartUnit, hn, h, smul_smul, inv_mul_cancel₀ hl0, one_smul]

/-- The great circles consist of unit vectors. -/
theorem norm_greatCircle (i : Fin 2) (t : ℝ) : ‖greatCircle i t‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (greatCircle_mem_sphere i t)

/-- A unit vector with vanishing last two coordinates is on the first great circle. -/
theorem exists_greatCircle_zero {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h2 : y 2 = 0)
    (h3 : y 3 = 0) : ∃ t, y = greatCircle 0 t := by
  have hs : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have := Knot.norm_sq_eq_sum_four y
    rw [hy, h2, h3] at this
    linarith
  have hz : ‖(⟨y 0, y 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linear_combination hs
  refine ⟨Complex.arg ⟨y 0, y 1⟩, ?_⟩
  rw [greatCircle_zero, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; norm_num)),
    Complex.sin_arg, hz]
  ext k
  fin_cases k <;> simp [h2, h3]

/-- A unit vector with vanishing first two coordinates is on the second great circle. -/
theorem exists_greatCircle_one {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h0 : y 0 = 0)
    (h1 : y 1 = 0) : ∃ t, y = greatCircle 1 t := by
  have hs : y 2 ^ 2 + y 3 ^ 2 = 1 := by
    have := Knot.norm_sq_eq_sum_four y
    rw [hy, h0, h1] at this
    linarith
  have hz : ‖(⟨y 2, y 3⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linear_combination hs
  refine ⟨Complex.arg ⟨y 2, y 3⟩, ?_⟩
  rw [greatCircle_one, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; norm_num)),
    Complex.sin_arg, hz]
  ext k
  fin_cases k <;> simp [h0, h1]

/-- The standard circle goes onto the first great circle. -/
theorem range_chartUnit_ballCircle :
    range (fun θ => chartUnit (ballCircle θ)) = range (greatCircle 0) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨t, ht⟩ := exists_greatCircle_zero
      (mem_sphere_zero_iff_norm.1 (chartUnit_mem_sphere (ballCircle θ)))
      (by simp [chartUnit, chartVector_ballCircle]) (by simp [chartUnit, chartVector_ballCircle])
    exact ⟨t, ht.symm⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨l, θ, hl, h1, h2⟩ := exists_ray_point (e := -1) (by norm_num)
      (Real.cos_sq_add_sin_sq t)
    refine ⟨θ, chartUnit_eq_of_smul hl.le (norm_greatCircle 0 t) ?_⟩
    rw [chartVector_ballCircle, greatCircle_zero]
    ext k
    fin_cases k <;> simp <;> linarith

/-- The meridian goes onto the second great circle. -/
theorem range_chartUnit_ballDisk :
    range (fun θ : ℝ => chartUnit (ballDisk (Complex.exp (θ * Complex.I)))) =
      range (greatCircle 1) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨t, ht⟩ := exists_greatCircle_one
      (mem_sphere_zero_iff_norm.1 (chartUnit_mem_sphere (ballDisk (Complex.exp (θ * Complex.I)))))
      (by simp [chartUnit, chartVector_ballDisk_exp]) (by simp [chartUnit, chartVector_ballDisk_exp])
    exact ⟨t, ht.symm⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨l, θ, hl, h1, h2⟩ := exists_ray_point (e := 1) (c := Real.cos t) (s := -Real.sin t)
      (by norm_num) (by rw [neg_sq]; exact Real.cos_sq_add_sin_sq t)
    refine ⟨θ, chartUnit_eq_of_smul hl.le (norm_greatCircle 1 t) ?_⟩
    rw [chartVector_ballDisk_exp, greatCircle_one]
    ext k
    fin_cases k <;> simp <;> linarith

/-- The radius goes onto the quarter circle. -/
theorem image_chartUnit_radius :
    (fun s : ℝ => chartUnit (ballDisk (s : ℂ))) '' Icc 0 1 = greatArc '' Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hpi := Real.pi_pos
    have hy := mem_sphere_zero_iff_norm.1 (chartUnit_mem_sphere (ballDisk (s : ℂ)))
    have hsum := Knot.norm_sq_eq_sum_four (chartUnit (ballDisk (s : ℂ)))
    rw [hy] at hsum
    have c1 : (chartUnit (ballDisk (s : ℂ))) 1 = 0 := by simp [chartUnit, chartVector_radius]
    have c3 : (chartUnit (ballDisk (s : ℂ))) 3 = 0 := by simp [chartUnit, chartVector_radius]
    have hi : 0 ≤ ‖chartVector (ballDisk (s : ℂ))‖⁻¹ := by positivity
    have c0 : 0 ≤ (chartUnit (ballDisk (s : ℂ))) 0 := by
      have : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      simp only [chartUnit, chartVector_radius, PiLp.smul_apply, smul_eq_mul]
      simpa using mul_nonneg (by rwa [← chartVector_radius]) this
    have c2 : 0 ≤ (chartUnit (ballDisk (s : ℂ))) 2 := by
      have : 0 ≤ s ^ 2 + 2 * s := by nlinarith [hs.1, hs.2]
      simp only [chartUnit, chartVector_radius, PiLp.smul_apply, smul_eq_mul]
      simpa using mul_nonneg (by rwa [← chartVector_radius]) this
    rw [c1, c3] at hsum
    set y := chartUnit (ballDisk (s : ℂ))
    have hle : y 0 ≤ 1 := by nlinarith
    refine ⟨2 / Real.pi * Real.arccos (y 0), ⟨mul_nonneg (by positivity) (Real.arccos_nonneg _), ?_⟩,
      ?_⟩
    · rw [div_mul_eq_mul_div, div_le_one hpi]
      linarith [Real.arccos_le_pi_div_two.2 c0]
    · have ha : Real.pi / 2 * (2 / Real.pi * Real.arccos (y 0)) = Real.arccos (y 0) := by
        field_simp
      have hsin : Real.sin (Real.arccos (y 0)) = y 2 := by
        rw [Real.sin_arccos, Real.sqrt_eq_iff_eq_sq (by nlinarith) c2]
        linarith
      rw [greatArc, ha, Real.cos_arccos (by linarith) hle, hsin]
      show _ = y
      ext k
      fin_cases k <;> simp [c1, c3]
  · rintro _ ⟨u, hu, rfl⟩
    have hc : 0 ≤ Real.cos (Real.pi / 2 * u) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(greatArc_angle_mem hu).1, Real.pi_pos], (greatArc_angle_mem hu).2⟩
    have hw : 0 ≤ Real.sin (Real.pi / 2 * u) := Real.sin_nonneg_of_nonneg_of_le_pi
      (greatArc_angle_mem hu).1 (by linarith [(greatArc_angle_mem hu).2, Real.pi_pos])
    have he := Real.sin_sq_add_cos_sq (Real.pi / 2 * u)
    set c := Real.cos (Real.pi / 2 * u) with hcdef
    set w := Real.sin (Real.pi / 2 * u) with hwdef
    have hcont : ContinuousOn (fun s : ℝ => (s ^ 2 + 2 * s) * c - (1 - s ^ 2) * w) (Icc 0 1) := by
      fun_prop
    obtain ⟨s, hs, hs0⟩ : (0 : ℝ) ∈ (fun s : ℝ => (s ^ 2 + 2 * s) * c - (1 - s ^ 2) * w) '' Icc 0 1 :=
      intermediate_value_Icc zero_le_one hcont ⟨by simpa using hw, by nlinarith⟩
    refine ⟨s, hs, chartUnit_eq_of_smul (l := (1 - s ^ 2) * c + (s ^ 2 + 2 * s) * w)
      (add_nonneg (mul_nonneg (by nlinarith [hs.1, hs.2]) hc)
        (mul_nonneg (by nlinarith [hs.1, hs.2]) hw))
      (mem_sphere_zero_iff_norm.1 (greatArc_mem_sphere u)) ?_⟩
    rw [chartVector_radius, greatArc, ← hcdef, ← hwdef]
    simp only at hs0
    ext k
    fin_cases k <;> simp
    · linear_combination (-w) * hs0 - (1 - s ^ 2) * he
    · linear_combination c * hs0 - (s ^ 2 + 2 * s) * he

/-- The circle of the ball and its meridian are the two great circles. -/
theorem carrier_hopfChartBall (i : Fin 2) :
    range (fun θ => (hopfChartBall.arcLink.link i θ : EuclideanSpace ℝ (Fin 4))) =
      range (greatCircle i) := by
  fin_cases i
  · refine Eq.trans ?_ range_chartUnit_ballCircle
    congr 1
  · refine Eq.trans ?_ range_chartUnit_ballDisk
    congr 1

/-- The points of the two links agree. -/
theorem exists_eq_hopfChartBall_link_iff {q : ℍ[ℝ]} :
    (∃ i t, q = toQuaternion (hopfChartBall.arcLink.link i t)) ↔
      ∃ i t, q = toQuaternion (greatHopf.link i t) := by
  constructor <;> rintro ⟨i, t, rfl⟩
  · obtain ⟨u, hu⟩ := (carrier_hopfChartBall i).subset ⟨t, rfl⟩
    exact ⟨i, u, congrArg _ hu.symm⟩
  · obtain ⟨u, hu⟩ := (carrier_hopfChartBall i).symm.subset ⟨t, rfl⟩
    exact ⟨i, u, congrArg _ hu.symm⟩

/-- The ball's Hopf link with its arc fills the set of the great Hopf link with its arc. -/
theorem singularSet_hopfChartBall :
    hopfChartBall.arcLink.singularSet = greatHopf.singularSet := by
  ext q
  simp only [ArcLink.singularSet, Set.mem_ofPred_eq]
  refine or_congr exists_eq_hopfChartBall_link_iff ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨u, hu, h⟩ := image_chartUnit_radius.subset ⟨s, hs, rfl⟩
    exact ⟨u, hu, congrArg _ h.symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, hs, h⟩ := image_chartUnit_radius.symm.subset ⟨u, hu, rfl⟩
    exact ⟨s, hs, congrArg _ h.symm⟩

/-- The complements agree. -/
theorem complement_hopfChartBall : hopfChartBall.arcLink.complement = greatHopf.complement := by
  simp only [ArcLink.complement, singularSet_hopfChartBall]

end GaugeAnalysis.NaturalExamples
