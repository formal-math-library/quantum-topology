/-
The standard frame of `ℝ³` on a quartic surface: a circle based at a saddle.
-/
import Canon.Lemmas.Kuperberg.FramedParaboloid
import Canon.Lemmas.Kuperberg.SaddleCircle

/-!
# A circle based at a saddle, for the standard frame of `ℝ³`

A local model in which the conditions of a framed Heegaard diagram on a circle and on its base
point (`Kuperberg.IsFramedHeegaardCode`) hold together, for the standard frame `(e₀, e₁, e₂)`
of `ℝ³` and the quartic surface `x₀ = q (x₁, x₂)`,
`q (x, y) = (x² + y²) / 2 - (x² + y² + 2 x)² / 4`.

* `Kuperberg.IsAngle.rotate`: turning a vector adds to its angles.
* `Kuperberg.IsCircleRotation.congr_frameGradient`: the rotation and the twist along a circle
  depend on the function of the surface only through its differential along the circle.
* `Kuperberg.isCircleRotation_quarticSaddle`: the circle `z ↦ (1 - Re z, Re z - 1, Im z)` lies
  on the quartic surface, and its rotation and twist are those of the same circle on the
  paraboloid.
* `Kuperberg.isSurfaceChart_quarticSaddle`,
  `Kuperberg.eq_zero_of_frameGradient_quarticSaddle_eq_zero`,
  `Kuperberg.hasCombingIndex_quarticSaddle`: at the base point of the circle, the origin, the
  combing of the quartic surface has an isolated zero of index `-1`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-! ### Angles -/

/-- Turning a plane vector by the angle `β` adds `β / 2π` to its angles. -/
theorem IsAngle.rotate {x y a : ℝ} (h : IsAngle x y a) (β : ℝ) :
    IsAngle (x * Real.cos β - y * Real.sin β) (x * Real.sin β + y * Real.cos β)
      (a + β / (2 * π)) := by
  obtain ⟨h1, h2⟩ := h
  have hπ : 0 < π := Real.pi_pos
  have e : 2 * π * (a + β / (2 * π)) = 2 * π * a + β := by
    field_simp
  unfold IsAngle
  rw [e, Real.sin_add, Real.cos_add]
  constructor
  · linear_combination (Real.cos β ^ 2 + Real.sin β ^ 2) * h1
  · have e2 : (x * Real.cos β - y * Real.sin β) *
        (Real.cos (2 * π * a) * Real.cos β - Real.sin (2 * π * a) * Real.sin β) +
        (x * Real.sin β + y * Real.cos β) *
        (Real.sin (2 * π * a) * Real.cos β + Real.cos (2 * π * a) * Real.sin β) =
        x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a) := by
      linear_combination (x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a)) *
        Real.sin_sq_add_cos_sq β
    rw [e2]
    exact h2

/-! ### The function enters through its differential along the circle -/

section Congr

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The rotation and the twist of a framing along a circle depend on the function that defines
the surface only through the frame coordinates of its differential at the points of the
circle. -/
theorem IsCircleRotation.congr_frameGradient
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {f f' : M → ℝ}
    {c : Circle → M} {σ : ℝ} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ} (h : IsCircleRotation F f c σ ϑ ψ θ ψ₀)
    (hg : ∀ z i, frameGradient F f' (c z) i = frameGradient F f (c z) i) :
    IsCircleRotation F f' c σ ϑ ψ θ ψ₀ := by
  unfold IsCircleRotation
  simp only [hg]
  exact h

end Congr

/-! ### A circle based at a saddle of a quartic surface -/

/-- On `ℝ³` with its standard frame, along the circle `z ↦ (1 - Re z, Re z - 1, Im z)` the
differential of `x₀ - (x₁² + x₂²) / 2 + (x₁² + x₂² + 2 x₁)² / 4` is that of the paraboloid
function `x₀ - (x₁² + x₂²) / 2`: the quartic term vanishes to second order on the circle. -/
theorem frameGradient_quarticSaddle_circle (z : Circle) (i : Fin 3) :
    frameGradient (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun v : EuclideanSpace ℝ (Fin 3) =>
          v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2 + (v 1 ^ 2 + v 2 ^ 2 + 2 * v 1) ^ 2 / 4)
        ((fun z : Circle => (!₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im] :
          EuclideanSpace ℝ (Fin 3))) z) i =
      frameGradient (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2)
        ((fun z : Circle => (!₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im] :
          EuclideanSpace ℝ (Fin 3))) z) i := by
  have hz : ((z : ℂ).re - 1) ^ 2 + (z : ℂ).im ^ 2 + 2 * ((z : ℂ).re - 1) = 0 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    linear_combination h
  rw [frameGradient_refl, frameGradient_refl, fderiv_quarticSaddle_single,
    fderiv_paraboloid_single]
  fin_cases i <;> simp [hz]

/-- On `ℝ³` with its standard frame, the circle `z ↦ (1 - Re z, Re z - 1, Im z)` lies on the
quartic surface `x₀ = (x₁² + x₂²) / 2 - (x₁² + x₂² + 2 x₁)² / 4` and is based at the origin,
a saddle of the surface. Its rotation and its twist are those of the same circle on the
paraboloid `x₀ = (x₁² + x₂²) / 2`: the rotation ends at `1 / 2` and the twist goes from
`-1 / 4` to `1 / 4`. -/
theorem isCircleRotation_quarticSaddle :
    IsCircleRotation (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2 + (v 1 ^ 2 + v 2 ^ 2 + 2 * v 1) ^ 2 / 4)
      (fun z : Circle => !₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im]) 1
      (fun s => Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ /
        (2 * π))
      (fun s => s / (4 * π) - 1 / 4) (1 / 2) (-1 / 4) :=
  isCircleRotation_paraboloid.congr_frameGradient frameGradient_quarticSaddle_circle

/-! ### The base chart at the saddle -/

/-- The map `v ↦ (v₂ + q (v₀ / 4, v₁ / 4), v₀ / 4, v₁ / 4)`, with
`q (x, y) = (x² + y²) / 2 - (x² + y² + 2 x)² / 4`, is a chart of `ℝ³` with its standard
orientation which straightens the quartic surface `x₀ = q (x₁, x₂)`. -/
theorem isSurfaceChart_quarticSaddle :
    IsSurfaceChart (Manifold.Orientation.euclidean 3)
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2 + (v 1 ^ 2 + v 2 ^ 2 + 2 * v 1) ^ 2 / 4)
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨?_, quarticChart_injective, fun p => ?_, fun v => ?_⟩
  · rw [contMDiff_iff_contDiff]
    exact contDiff_quarticChart
  · exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_quarticChart_pos p)
  · congr 1
    simp
    ring

/-- For the standard frame of `ℝ³`, the combing of the quartic surface vanishes, in the closed
unit disc of its chart, at the origin only. -/
theorem eq_zero_of_frameGradient_quarticSaddle_eq_zero {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ unitDisc)
    (h1 : frameGradient (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2 + (v 1 ^ 2 + v 2 ^ 2 + 2 * v 1) ^ 2 / 4)
      (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3)) 1 = 0)
    (h2 : frameGradient (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2 + (v 1 ^ 2 + v 2 ^ 2 + 2 * v 1) ^ 2 / 4)
      (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3)) 2 = 0) : v = 0 := by
  rw [frameGradient_refl, fderiv_quarticSaddle_single] at h1 h2
  simp at h1 h2
  obtain ⟨hv2, hn⟩ := hv
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    have h' : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    rw [h] at h'
    simpa [Fin.sum_univ_three] using h'
  obtain ⟨e0, e1⟩ := eq_zero_of_quarticSaddle_gradient_eq_zero (x := v 0 / 4) (y := v 1 / 4)
    (by nlinarith [sq_nonneg (v 2)]) h1 h2
  ext i
  fin_cases i
  · simpa using (by linarith : v 0 = 0)
  · simpa using (by linarith : v 1 = 0)
  · simpa using hv2

/-- For the standard frame of `ℝ³`, the combing of the quartic surface has index `-1` around
the unit circle of its chart: turned back by the direction `(-cos t, sin t)` of the combing of
a saddle, it stays in the half-plane of positive first coordinate. -/
theorem hasCombingIndex_quarticSaddle :
    HasCombingIndex (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3))) (-1) := by
  have hπ : 0 < π := Real.pi_pos
  refine ⟨fun t => 1 / 2 - t / (2 * π) +
    Complex.arg ⟨-((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.cos t +
      (Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4 * Real.sin t,
      -((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.sin t -
      (Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4 * Real.cos t⟩ / (2 * π), ?_, fun t => ?_,
    fun t => ?_⟩
  · exact (by fun_prop : Continuous fun t : ℝ => 1 / 2 - t / (2 * π)).add
      (continuous_quarticChart_arg.div_const _)
  · simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast
    field_simp
    ring
  · rw [mfderiv_eq_fderiv]
    obtain ⟨e0, e1⟩ := fderiv_quarticChart_single !₂[Real.cos t, Real.sin t, 0]
    change IsAngle
      (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3)))
        !₂[Real.cos t, Real.sin t, 0] (EuclideanSpace.single 0 1) 0)
      (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2) / 2 -
          ((v 0 / 4) ^ 2 + (v 1 / 4) ^ 2 + 2 * (v 0 / 4)) ^ 2 / 4, v 0 / 4, v 1 / 4] :
        EuclideanSpace ℝ (Fin 3)))
        !₂[Real.cos t, Real.sin t, 0] (EuclideanSpace.single 1 1) 0) _
    rw [e0, e1]
    have hcs := Real.sin_sq_add_cos_sq t
    have key := (isAngle_arg
      (x := -((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.cos t +
        ((Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4) * Real.sin t)
      (y := -((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4) * Real.sin t -
        ((Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4) * Real.cos t)
      (Or.inl (quarticChart_turned_pos t).ne')).rotate (π - t)
    rw [Real.cos_pi_sub, Real.sin_pi_sub] at key
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    convert key using 1
    · linear_combination (-((Real.cos t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.cos t / 4 + 1)) / 4)) * hcs
    · linear_combination (-((Real.sin t / 4 - ((Real.cos t / 4) ^ 2 + (Real.sin t / 4) ^ 2 +
        2 * (Real.cos t / 4)) * (Real.sin t / 4)) / 4)) * hcs
    · field_simp
      ring

end Kuperberg
