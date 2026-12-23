/-
The standard frame of `ℝ³` along a circle on a paraboloid and around a saddle.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.ParaboloidCircle
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Rotation, twist and combing index of the standard frame of `ℝ³`

Explicit instances of the notions that enter framed Heegaard diagrams
(`Kuperberg.IsFramedHeegaardCode`), for the standard frame `(e₀, e₁, e₂)` of `ℝ³`. The combing
of a surface is then the projection of `e₀`; it vanishes where the surface is horizontal.

* The circle `z ↦ (1 - Re z, Re z - 1, Im z)` lies on the paraboloid `x₀ = (x₁² + x₂²) / 2` and
  is based at its vertex, where the combing vanishes. It bounds a disc on the side
  `x₀ > (x₁² + x₂²) / 2`. Its tangent turns by `1 / 2` relative to the combing and the twist
  along it is `1 / 2` (`Kuperberg.isCircleRotation_paraboloid`); with the two sides exchanged
  the numbers are `-1 / 2` and `1 / 2` (`Kuperberg.isCircleRotation_paraboloid_neg`).
* The map `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)` is a chart which straightens the saddle
  `x₀ = (x₁² - x₂²) / 2` (`Kuperberg.isSurfaceChart_saddle`); the combing vanishes on the saddle
  at the origin only, and its index around the unit circle of the chart is `-1`
  (`Kuperberg.hasCombingIndex_saddle`).
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-! ### Angles -/

/-- A nonzero plane vector has its principal argument, in units of a full turn, as an angle. -/
theorem isAngle_arg {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    IsAngle x y (Complex.arg ⟨x, y⟩ / (2 * π)) := by
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    tauto
  have e : 2 * π * (Complex.arg ⟨x, y⟩ / (2 * π)) = Complex.arg ⟨x, y⟩ := by
    field_simp
  have hx : ‖(⟨x, y⟩ : ℂ)‖ * Real.cos (Complex.arg ⟨x, y⟩) = x := Complex.norm_mul_cos_arg _
  have hy : ‖(⟨x, y⟩ : ℂ)‖ * Real.sin (Complex.arg ⟨x, y⟩) = y := Complex.norm_mul_sin_arg _
  have hn : 0 < ‖(⟨x, y⟩ : ℂ)‖ := norm_pos_iff.2 hz
  unfold IsAngle
  rw [e]
  generalize Complex.arg ⟨x, y⟩ = a at hx hy
  generalize ‖(⟨x, y⟩ : ℂ)‖ = r at hx hy hn
  constructor
  · linear_combination (-(Real.sin a)) * hx + (Real.cos a) * hy
  · have : x * Real.cos a + y * Real.sin a = r := by
      linear_combination (-(Real.cos a)) * hx - (Real.sin a) * hy + r * (Real.sin_sq_add_cos_sq a)
    rw [this]
    exact hn

/-- Reflecting a plane vector in the first axis changes the sign of its angles. -/
theorem IsAngle.neg_right {x y a : ℝ} (h : IsAngle x y a) : IsAngle x (-y) (-a) := by
  obtain ⟨h1, h2⟩ := h
  have e : 2 * π * -a = -(2 * π * a) := by ring
  unfold IsAngle
  rw [e, Real.sin_neg, Real.cos_neg]
  constructor
  · linear_combination -h1
  · linarith

/-- The opposite of a plane vector has the angles of the vector plus a half turn. -/
theorem IsAngle.neg_neg {x y a : ℝ} (h : IsAngle x y a) : IsAngle (-x) (-y) (a + 1 / 2) := by
  obtain ⟨h1, h2⟩ := h
  have e : 2 * π * (a + 1 / 2) = 2 * π * a + π := by ring
  unfold IsAngle
  rw [e, Real.sin_add_pi, Real.cos_add_pi]
  constructor
  · linear_combination h1
  · linarith

/-! ### Exchanging the two sides of the surface -/

section Neg

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The frame coordinates of the differential of `-h` are the opposites of those of `h`. -/
theorem frameGradient_neg (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (h : M → ℝ) (p : M) (i : Fin 3) :
    frameGradient F (fun q => -h q) p i = -frameGradient F h p i := by
  unfold frameGradient
  have e : (fun q => -h q) = -h := rfl
  rw [e, mfderiv_neg]
  rfl

omit [IsManifold I ∞ M] in
/-- Exchanging the two sides of the surface: if `ϑ` and `ψ` are the rotation and the twist of
the framing along a circle of the surface `h = 0` with the sign `σ`, then `-ϑ` and `ψ + 1 / 2`
are the rotation and the twist along the same circle for the function `-h` and the sign `-σ`,
as soon as the new twist `ψ₀ + 1 / 2` at the base point is not an integer. -/
theorem IsCircleRotation.neg {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {h : M → ℝ} {c : Circle → M} {σ : ℝ} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hψ : ∀ z : ℤ, ψ₀ + 1 / 2 ≠ z) :
    IsCircleRotation F (fun q => -h q) c (-σ) (fun s => -ϑ s) (fun s => ψ s + 1 / 2) (-θ)
      (ψ₀ + 1 / 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11, h12⟩ := hc
  refine ⟨h1, h2.neg, h3.add continuousOn_const, fun τ hτ => ⟨?_, ?_⟩, ?_, h6.neg,
    h7.add_const _, ?_, hψ, ?_, ?_, ?_⟩
  · have e := (h4 τ hτ).1.neg_right
    simp only [frameGradient_neg, neg_sq]
    convert e using 1
    ring
  · have e := (h4 τ hτ).2.neg_neg
    simp only [frameGradient_neg]
    exact e
  · simpa using h5.neg
  · have e := h8.add_const (1 / 2 : ℝ)
    convert e using 2
    ring
  · rw [frameGradient_neg, h10, neg_zero]
  · rw [frameGradient_neg, h11, neg_zero]
  · rw [frameGradient_neg]
    linarith

end Neg

/-! ### The standard frame of `ℝ³` -/

/-- On `ℝ³` with its standard frame, the frame coordinates of the differential of a function
are its derivatives along the coordinate directions. -/
theorem frameGradient_refl (h : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    frameGradient (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) h p i =
      fderiv ℝ h p (EuclideanSpace.single i 1) := by
  unfold frameGradient
  rw [mfderiv_eq_fderiv]
  rfl

/-- On `ℝ³` with its standard frame, the frame velocity of a closed curve is its velocity. -/
theorem frameVelocity_refl {c : Circle → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (h : HasDerivAt (fun s : ℝ => c (Circle.exp s)) v τ) :
    frameVelocity (I := 𝓡 3)
        (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
        c τ = v := by
  unfold frameVelocity
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  change (ContinuousLinearMap.toSpanSingleton ℝ v) 1 = v
  simp

/-! ### A circle through the vertex of a paraboloid -/

/-- On `ℝ³` with its standard frame, the circle `z ↦ (1 - Re z, Re z - 1, Im z)` of the
paraboloid `x₀ = (x₁² + x₂²) / 2`, based at the vertex and bounding a disc on the side
`x₀ > (x₁² + x₂²) / 2`, has the rotation
`ϑ s = arg (sin s · √(3 - 2 cos s) + i (1 - cos s)) / 2π`, which ends at `θ = 1 / 2`, and the
twist `ψ s = s / 4π - 1 / 4`, which goes from `-1 / 4` to `1 / 4`. -/
theorem isCircleRotation_paraboloid :
    IsCircleRotation (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2)
      (fun z : Circle => !₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im]) 1
      (fun s => Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ /
        (2 * π))
      (fun s => s / (4 * π) - 1 / 4) (1 / 2) (-1 / 4) := by
  have hπ : 0 < π := Real.pi_pos
  have hV : ∀ τ : ℝ, frameVelocity (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun z : Circle => !₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im]) τ =
      !₂[Real.sin τ, -Real.sin τ, Real.cos τ] :=
    fun τ => frameVelocity_refl (hasDerivAt_paraboloidCircle τ)
  have hN : ∀ (τ : ℝ) (i : Fin 3), frameGradient (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2)
      (!₂[1 - ((Circle.exp τ : Circle) : ℂ).re, ((Circle.exp τ : Circle) : ℂ).re - 1,
        ((Circle.exp τ : Circle) : ℂ).im]) i = ![1, 1 - Real.cos τ, -Real.sin τ] i := by
    intro τ i
    rw [frameGradient_refl, fderiv_paraboloid_single, paraboloidCircle_exp]
    fin_cases i <;> simp
  refine ⟨?_, continuousOn_paraboloidRotation, ?_, ?_, tendsto_paraboloidRotation_zero,
    tendsto_paraboloidRotation_two_pi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contMDiff_iff_contDiff]
    exact contDiff_paraboloidCircle
  · exact (by fun_prop : Continuous fun s : ℝ => s / (4 * π) - 1 / 4).continuousOn
  · intro τ hτ
    constructor
    · have key := isAngle_arg (x := Real.sin τ * Real.sqrt (3 - 2 * Real.cos τ))
        (y := 1 - Real.cos τ) (Or.inr (one_sub_cos_ne_zero hτ))
      have e1 : ∑ i : Fin 3, (![1, 1 - Real.cos τ, -Real.sin τ] i) ^ 2 = 3 - 2 * Real.cos τ := by
        simp [Fin.sum_univ_three]
        linear_combination Real.sin_sq_add_cos_sq τ
      have e2 : -Real.sin τ * -Real.sin τ - Real.cos τ * (1 - Real.cos τ) = 1 - Real.cos τ := by
        linear_combination Real.sin_sq_add_cos_sq τ
      simp only [hV, hN, e1]
      show IsAngle (Real.sin τ * Real.sqrt (3 - 2 * Real.cos τ))
        (-Real.sin τ * -Real.sin τ - Real.cos τ * (1 - Real.cos τ)) _
      rw [e2]
      exact key
    · simp only [hN]
      show IsAngle (1 - Real.cos τ) (-Real.sin τ) (τ / (4 * π) - 1 / 4)
      have e : 2 * π * (τ / (4 * π) - 1 / 4) = τ / 2 - π / 2 := by
        field_simp
        ring
      have hs : Real.sin τ = 2 * Real.sin (τ / 2) * Real.cos (τ / 2) := by
        rw [← Real.sin_two_mul]
        congr 1
        ring
      have hc : Real.cos τ = 2 * Real.cos (τ / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]
        congr 1
        ring
      have hpos : 0 < Real.sin (τ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2])
      unfold IsAngle
      rw [e, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, hs, hc]
      constructor
      · linear_combination (2 * Real.cos (τ / 2)) * Real.sin_sq_add_cos_sq (τ / 2)
      · have : (1 - (2 * Real.cos (τ / 2) ^ 2 - 1)) * Real.sin (τ / 2) +
            -(2 * Real.sin (τ / 2) * Real.cos (τ / 2)) * -Real.cos (τ / 2) =
            2 * Real.sin (τ / 2) := by ring
        rw [this]
        linarith
  · have h := (by fun_prop : Continuous fun s : ℝ => s / (4 * π) - 1 / 4).tendsto 0
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    convert h using 2
    norm_num
  · have h := (by fun_prop : Continuous fun s : ℝ => s / (4 * π) - 1 / 4).tendsto (2 * π)
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    convert h using 2
    field_simp
    ring
  · intro z hz
    have h4 : (4 : ℝ) * z = -1 := by linarith
    have h5 : (4 * z : ℤ) = -1 := by exact_mod_cast h4
    omega
  · rw [frameGradient_refl, fderiv_paraboloid_single]
    simp
  · rw [frameGradient_refl, fderiv_paraboloid_single]
    simp
  · rw [frameGradient_refl, fderiv_paraboloid_single]
    simp

/-- The same circle with the two sides of the paraboloid exchanged: for the function
`(x₁² + x₂²) / 2 - x₀` the disc of the circle lies on the negative side, the rotation is
`-ϑ`, which ends at `θ = -1 / 2`, and the twist is `s / 4π + 1 / 4`, which goes from `1 / 4` to
`3 / 4`. -/
theorem isCircleRotation_paraboloid_neg :
    IsCircleRotation (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) => (v 1 ^ 2 + v 2 ^ 2) / 2 - v 0)
      (fun z : Circle => !₂[1 - (z : ℂ).re, (z : ℂ).re - 1, (z : ℂ).im]) (-1)
      (fun s => -(Complex.arg ⟨Real.sin s * Real.sqrt (3 - 2 * Real.cos s), 1 - Real.cos s⟩ /
        (2 * π)))
      (fun s => s / (4 * π) + 1 / 4) (-1 / 2) (1 / 4) := by
  have h := isCircleRotation_paraboloid.neg (by
    intro z hz
    have h4 : (4 : ℝ) * z = 1 := by linarith
    have h5 : (4 * z : ℤ) = 1 := by exact_mod_cast h4
    omega)
  have e1 : (fun v : EuclideanSpace ℝ (Fin 3) => (v 1 ^ 2 + v 2 ^ 2) / 2 - v 0) =
      fun v => -(v 0 - (v 1 ^ 2 + v 2 ^ 2) / 2) := by
    funext v
    ring
  have e2 : (fun s : ℝ => s / (4 * π) + 1 / 4) = fun s => s / (4 * π) - 1 / 4 + 1 / 2 := by
    funext s
    ring
  have e3 : (-1 / 2 : ℝ) = -(1 / 2) := by ring
  rw [e1, e2, e3]
  convert h using 1
  ring

/-! ### A saddle -/

/-- The map `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)` is a chart of `ℝ³` with its standard orientation
which straightens the saddle `x₀ = (x₁² - x₂²) / 2`, the zero set of the function
`x₀ - (x₁² - x₂²) / 2`. -/
theorem isSurfaceChart_saddle :
    IsSurfaceChart (Manifold.Orientation.euclidean 3)
      (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 - v 2 ^ 2) / 2)
      (fun v : EuclideanSpace ℝ (Fin 3) => !₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1]) := by
  refine ⟨?_, saddleChart_injective, fun p => ?_, fun v => ?_⟩
  · rw [contMDiff_iff_contDiff]
    exact contDiff_saddleChart
  · exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_saddleChart_pos p)
  · congr 1
    simp

/-- For the standard frame of `ℝ³`, the combing of the saddle `x₀ = (x₁² - x₂²) / 2` vanishes, in
the chart `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)`, at the origin only. -/
theorem eq_zero_of_frameGradient_saddle_eq_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0)
    (h1 : frameGradient (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 - v 2 ^ 2) / 2)
      (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1]) 1 = 0)
    (h2 : frameGradient (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - (v 1 ^ 2 - v 2 ^ 2) / 2)
      (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1]) 2 = 0) : v = 0 := by
  rw [frameGradient_refl, fderiv_saddle_single] at h1 h2
  simp at h1 h2
  ext i
  fin_cases i
  · simpa using h1
  · simpa using h2
  · simpa using hv

/-- For the standard frame of `ℝ³`, the combing of the saddle `x₀ = (x₁² - x₂²) / 2` has index
`-1` around the unit circle of the chart `v ↦ (v₂ + (v₀² - v₁²) / 2, v₀, v₁)`: the pair of its
coordinates at the angle `s` is `(cos s, -sin s)`, with the angle `-s / 2π`. -/
theorem hasCombingIndex_saddle :
    HasCombingIndex (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun v : EuclideanSpace ℝ (Fin 3) => !₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1]) (-1) := by
  have hπ : 0 < π := Real.pi_pos
  refine ⟨fun s => -s / (2 * π), by fun_prop, fun s => ?_, fun s => ?_⟩
  · push_cast
    field_simp
    ring
  · rw [mfderiv_eq_fderiv]
    obtain ⟨e0, e1⟩ := fderiv_saddleChart_single !₂[Real.cos s, Real.sin s, 0]
    change IsAngle
      (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1] : EuclideanSpace ℝ (Fin 3)))
        !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 0 1) 0)
      (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 2 + (v 0 ^ 2 - v 1 ^ 2) / 2, v 0, v 1] : EuclideanSpace ℝ (Fin 3)))
        !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 1 1) 0) (-s / (2 * π))
    rw [e0, e1]
    have e : 2 * π * (-s / (2 * π)) = -s := by
      field_simp
    unfold IsAngle
    rw [e, Real.sin_neg, Real.cos_neg]
    constructor
    · simp
      ring
    · simp
      nlinarith [Real.sin_sq_add_cos_sq s]

end Kuperberg
