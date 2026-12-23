/-
Germ charts: two transverse curve germs at a plane are the image of the unit circle near its two
crossing points under an orientation-preserving bijection of three-space that preserves the sides
of the plane.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.Analysis.CoordinateUpdate
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.Knot.SumPrinciple.BoxChart
import Canon.Knot.Standard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Germ charts at a plane

Let `g` be a curve of `ℝ³` defined and smooth near the two parameters `π/2` and `3π/2`, which
crosses the plane `x = 0` at these parameters at two distinct points, downwards (from `x > 0` to
`x < 0`) at `π/2` and upwards at `3π/2`, with nonzero velocity across the plane.  The unit circle
`t ↦ (cos t, sin t, 0)` is such a curve.  This file shows that `g` is, near the two parameters,
the image of the unit circle under a smooth bijection `T` of `ℝ³` with positive Jacobian
determinant which preserves the sign of the coordinate `x` and is affine on the plane
(`Knot.exists_germChart`).  Its inverse straightens the two germs onto the circle: it is the germ
normalisation of the sum principle, and `T` composed with a chart of a surface is a framed chart
of a knot that crosses the surface in the two germs.

The map is a composition of an affine map that moves `(0, ±1, 0)` to the two crossing points
(`Knot.exists_affine_apply_zero_eq`) and three maps which change one coordinate each
(`CoordinateUpdate.map`): a shear of the third coordinate, a stretching of the second one, and a
reparametrisation of the lines parallel to the first axis that is the identity on the plane.  No
inverse function is needed: the two germs are written as functions of `x = cos t`.

## Main results

* `Knot.GermChart.exists_of_profiles`: the normal form, from two target curves given by smooth
  profiles.
* `Knot.GermChart.exists_of_normalised`: the germ chart for crossing points `(0, ±1, 0)`, fixing
  the plane pointwise.
* `Knot.exists_germChart`: the germ chart.
-/

open scoped ContDiff Topology
open Set

namespace Knot

namespace GermChart

/-- Updating the third coordinate of a point given by its coordinates. -/
theorem map_two_vec (f : EuclideanSpace ℝ (Fin 3) → ℝ) (a b c : ℝ) :
    CoordinateUpdate.map 2 f !₂[a, b, c] = !₂[a, b, f !₂[a, b, c]] := by
  ext i
  fin_cases i
  · simp [CoordinateUpdate.map_apply_of_ne]
  · simp [CoordinateUpdate.map_apply_of_ne]
  · simp

/-- Updating the second coordinate of a point given by its coordinates. -/
theorem map_one_vec (f : EuclideanSpace ℝ (Fin 3) → ℝ) (a b c : ℝ) :
    CoordinateUpdate.map 1 f !₂[a, b, c] = !₂[a, f !₂[a, b, c], c] := by
  ext i
  fin_cases i
  · simp [CoordinateUpdate.map_apply_of_ne]
  · simp
  · simp [CoordinateUpdate.map_apply_of_ne]

/-- Updating the first coordinate of a point given by its coordinates. -/
theorem map_zero_vec (f : EuclideanSpace ℝ (Fin 3) → ℝ) (a b c : ℝ) :
    CoordinateUpdate.map 0 f !₂[a, b, c] = !₂[f !₂[a, b, c], b, c] := by
  ext i
  fin_cases i
  · simp
  · simp [CoordinateUpdate.map_apply_of_ne]
  · simp [CoordinateUpdate.map_apply_of_ne]

/-- **The shear.**  For smooth functions `α`, `β` of one variable the map
`(x, y, z) ↦ (x, y, z + α x * y + β x)` is a smooth bijection of `ℝ³` with Jacobian determinant
`1`. -/
theorem shear_two {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (CoordinateUpdate.map (2 : Fin 3) fun q => q 2 + (α (q 0) * q 1 + β (q 0))) ∧
      Function.Bijective
        (CoordinateUpdate.map (2 : Fin 3) fun q => q 2 + (α (q 0) * q 1 + β (q 0))) ∧
      ∀ p, (fderiv ℝ
        (CoordinateUpdate.map (2 : Fin 3) fun q => q 2 + (α (q 0) * q 1 + β (q 0))) p).det = 1 := by
  have hc : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => α (q 0) * q 1 + β (q 0) := by
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
    have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 := by fun_prop
    exact ((hα.comp h0).mul h1).add (hβ.comp h0)
  have hci : ∀ (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      (fun q : EuclideanSpace ℝ (Fin 3) => α (q 0) * q 1 + β (q 0))
        (q + t • EuclideanSpace.single 2 (1 : ℝ)) =
      (fun q : EuclideanSpace ℝ (Fin 3) => α (q 0) * q 1 + β (q 0)) q := by
    intro q t
    simp
  refine ⟨CoordinateUpdate.contDiff_map 2 (by fun_prop), ⟨?_, ?_⟩, fun p => ?_⟩
  · exact CoordinateUpdate.map_add_injective (s := fun u => u) 2 Function.injective_id hci
  · exact CoordinateUpdate.map_add_surjective (s := fun u => u) 2 Function.surjective_id hci
  · have h := CoordinateUpdate.det_fderiv_map_add (s := fun u => u) (2 : Fin 3) (p := p)
      differentiableAt_id (hc.differentiable (by simp) p) hci
    rw [h, deriv_id'']

/-- **The stretching.**  For smooth functions `α > 0`, `β` of one variable the map
`(x, y, z) ↦ (x, α x * y + β x, z)` is a smooth bijection of `ℝ³` with Jacobian determinant
`α x`. -/
theorem stretch_one {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hpos : ∀ x, 0 < α x) :
    ContDiff ℝ ∞ (CoordinateUpdate.map (1 : Fin 3) fun q => α (q 0) * q 1 + β (q 0)) ∧
      Function.Bijective (CoordinateUpdate.map (1 : Fin 3) fun q => α (q 0) * q 1 + β (q 0)) ∧
      ∀ p, (fderiv ℝ
        (CoordinateUpdate.map (1 : Fin 3) fun q => α (q 0) * q 1 + β (q 0)) p).det = α (p 0) := by
  have hc : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => α (q 0) * q 1 + β (q 0) := by
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
    have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 := by fun_prop
    exact ((hα.comp h0).mul h1).add (hβ.comp h0)
  have hline : ∀ (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      (fun q : EuclideanSpace ℝ (Fin 3) => α (q 0) * q 1 + β (q 0))
        (p + t • EuclideanSpace.single 1 (1 : ℝ)) = α (p 0) * (p 1 + t) + β (p 0) := by
    intro p t
    simp
  refine ⟨CoordinateUpdate.contDiff_map 1 hc, ⟨?_, ?_⟩, fun p => ?_⟩
  · refine CoordinateUpdate.map_injective fun p t₁ t₂ h => ?_
    simp only [hline] at h
    have h1 : α (p 0) * (p 1 + t₁) = α (p 0) * (p 1 + t₂) := by linarith
    have h2 := mul_left_cancel₀ (hpos (p 0)).ne' h1
    linarith
  · refine CoordinateUpdate.map_surjective fun p y => ⟨(y - β (p 0)) / α (p 0) - p 1, ?_⟩
    simp only [hline]
    have := (hpos (p 0)).ne'
    field_simp
    ring
  · rw [CoordinateUpdate.det_fderiv_map_eq_deriv 1 (hc.differentiable (by simp) p)]
    simp only [hline]
    have h1 : HasDerivAt (fun t : ℝ => α (p 0) * (p 1 + t) + β (p 0)) (α (p 0) * 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_mul (α (p 0))).add_const (β (p 0))
    rw [h1.deriv, mul_one]

/-- **The reparametrisation of the first coordinate.**  Two smooth functions `k₁`, `k₂` of one
variable with positive derivative that are the same linear function `x ↦ C * x` where `1 ≤ |x|`,
and a smooth function `θ` with values in `[0, 1]`, give the smooth bijection
`(x, y, z) ↦ (θ y * k₁ x + (1 - θ y) * k₂ x, y, z)` of `ℝ³`, with positive Jacobian
determinant. -/
theorem reparam_zero {k₁ k₂ θ : ℝ → ℝ} {C : ℝ} (hk₁ : ContDiff ℝ ∞ k₁) (hk₂ : ContDiff ℝ ∞ k₂)
    (hθ : ContDiff ℝ ∞ θ) (hd₁ : ∀ x, 0 < deriv k₁ x) (hd₂ : ∀ x, 0 < deriv k₂ x)
    (hC : 0 < C) (hl₁ : ∀ x, 1 ≤ |x| → k₁ x = C * x) (hl₂ : ∀ x, 1 ≤ |x| → k₂ x = C * x)
    (hθ0 : ∀ y, 0 ≤ θ y) (hθ1 : ∀ y, θ y ≤ 1) :
    ContDiff ℝ ∞
        (CoordinateUpdate.map (0 : Fin 3) fun q => θ (q 1) * k₁ (q 0) + (1 - θ (q 1)) * k₂ (q 0)) ∧
      Function.Bijective
        (CoordinateUpdate.map (0 : Fin 3) fun q => θ (q 1) * k₁ (q 0) + (1 - θ (q 1)) * k₂ (q 0)) ∧
      ∀ p, 0 < (fderiv ℝ
        (CoordinateUpdate.map (0 : Fin 3)
          fun q => θ (q 1) * k₁ (q 0) + (1 - θ (q 1)) * k₂ (q 0)) p).det := by
  have hc : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      θ (q 1) * k₁ (q 0) + (1 - θ (q 1)) * k₂ (q 0) := by
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
    have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 := by fun_prop
    exact ((hθ.comp h1).mul (hk₁.comp h0)).add
      ((contDiff_const.sub (hθ.comp h1)).mul (hk₂.comp h0))
  have hline : ∀ (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      (fun q : EuclideanSpace ℝ (Fin 3) => θ (q 1) * k₁ (q 0) + (1 - θ (q 1)) * k₂ (q 0))
        (p + t • EuclideanSpace.single 0 (1 : ℝ)) =
      θ (p 1) * k₁ (p 0 + t) + (1 - θ (p 1)) * k₂ (p 0 + t) := by
    intro p t
    simp
  have hm₁ : StrictMono k₁ := strictMono_of_deriv_pos hd₁
  have hm₂ : StrictMono k₂ := strictMono_of_deriv_pos hd₂
  have hk₁d : ∀ x, HasDerivAt k₁ (deriv k₁ x) x := fun x =>
    ((hk₁.differentiable (by simp)) x).hasDerivAt
  have hk₂d : ∀ x, HasDerivAt k₂ (deriv k₂ x) x := fun x =>
    ((hk₂.differentiable (by simp)) x).hasDerivAt
  -- on each line parallel to the first axis the new first coordinate is strictly increasing
  have hmono : ∀ p : EuclideanSpace ℝ (Fin 3),
      StrictMono fun t : ℝ => θ (p 1) * k₁ (p 0 + t) + (1 - θ (p 1)) * k₂ (p 0 + t) := by
    intro p t₁ t₂ ht
    have h1 : k₁ (p 0 + t₁) < k₁ (p 0 + t₂) := hm₁ (by linarith)
    have h2 : k₂ (p 0 + t₁) < k₂ (p 0 + t₂) := hm₂ (by linarith)
    have c0 := hθ0 (p 1)
    have c1 := hθ1 (p 1)
    show θ (p 1) * k₁ (p 0 + t₁) + (1 - θ (p 1)) * k₂ (p 0 + t₁) <
      θ (p 1) * k₁ (p 0 + t₂) + (1 - θ (p 1)) * k₂ (p 0 + t₂)
    rcases eq_or_lt_of_le c1 with e | e
    · rw [e]; simpa using h1
    · have h3 : (1 - θ (p 1)) * k₂ (p 0 + t₁) < (1 - θ (p 1)) * k₂ (p 0 + t₂) :=
        mul_lt_mul_of_pos_left h2 (by linarith)
      have h4 : θ (p 1) * k₁ (p 0 + t₁) ≤ θ (p 1) * k₁ (p 0 + t₂) :=
        mul_le_mul_of_nonneg_left h1.le c0
      linarith
  refine ⟨CoordinateUpdate.contDiff_map 0 hc, ⟨?_, ?_⟩, fun p => ?_⟩
  · refine CoordinateUpdate.map_injective fun p => ?_
    simp only [hline]
    exact (hmono p).injective
  · refine CoordinateUpdate.map_surjective fun p => ?_
    simp only [hline]
    have hcont : Continuous fun t : ℝ => θ (p 1) * k₁ (p 0 + t) + (1 - θ (p 1)) * k₂ (p 0 + t) := by
      have e1 : Continuous fun t : ℝ => k₁ (p 0 + t) :=
        hk₁.continuous.comp (continuous_const.add continuous_id)
      have e2 : Continuous fun t : ℝ => k₂ (p 0 + t) :=
        hk₂.continuous.comp (continuous_const.add continuous_id)
      exact (continuous_const.mul e1).add (continuous_const.mul e2)
    have htop : Filter.Tendsto
        (fun t : ℝ => θ (p 1) * k₁ (p 0 + t) + (1 - θ (p 1)) * k₂ (p 0 + t))
        Filter.atTop Filter.atTop := by
      refine SmoothReparam.tendsto_atTop_of_eq_affine (b := 1 - p 0) (α := C) (β := C * p 0) hC
        fun t ht => ?_
      have h1 : 1 ≤ |p 0 + t| := le_abs.2 (Or.inl (by linarith))
      rw [hl₁ _ h1, hl₂ _ h1]
      ring
    have hbot : Filter.Tendsto
        (fun t : ℝ => θ (p 1) * k₁ (p 0 + t) + (1 - θ (p 1)) * k₂ (p 0 + t))
        Filter.atBot Filter.atBot := by
      refine SmoothReparam.tendsto_atBot_of_eq_affine (a := -1 - p 0) (α := C) (β := C * p 0) hC
        fun t ht => ?_
      have h1 : 1 ≤ |p 0 + t| := le_abs.2 (Or.inr (by linarith))
      rw [hl₁ _ h1, hl₂ _ h1]
      ring
    exact hcont.surjective htop hbot
  · rw [CoordinateUpdate.det_fderiv_map_eq_deriv 0 (hc.differentiable (by simp) p)]
    simp only [hline]
    have hshift : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have e1 : HasDerivAt (fun t : ℝ => k₁ (p 0 + t)) (deriv k₁ (p 0)) 0 := by
      have h' : HasDerivAt k₁ (deriv k₁ (p 0)) (p 0 + 0) := by
        rw [add_zero]
        exact hk₁d (p 0)
      have h2 : HasDerivAt (fun t : ℝ => k₁ (p 0 + t)) (deriv k₁ (p 0) * 1) 0 :=
        h'.comp 0 hshift
      rwa [mul_one] at h2
    have e2 : HasDerivAt (fun t : ℝ => k₂ (p 0 + t)) (deriv k₂ (p 0)) 0 := by
      have h' : HasDerivAt k₂ (deriv k₂ (p 0)) (p 0 + 0) := by
        rw [add_zero]
        exact hk₂d (p 0)
      have h2 : HasDerivAt (fun t : ℝ => k₂ (p 0 + t)) (deriv k₂ (p 0) * 1) 0 :=
        h'.comp 0 hshift
      rwa [mul_one] at h2
    have e3 : HasDerivAt (fun t : ℝ => θ (p 1) * k₁ (p 0 + t) + (1 - θ (p 1)) * k₂ (p 0 + t))
        (θ (p 1) * deriv k₁ (p 0) + (1 - θ (p 1)) * deriv k₂ (p 0)) 0 :=
      (e1.const_mul _).add (e2.const_mul _)
    rw [e3.deriv]
    have c0 := hθ0 (p 1)
    have c1 := hθ1 (p 1)
    rcases eq_or_lt_of_le c1 with e | e
    · rw [e]; simpa using hd₁ (p 0)
    · have h3 : 0 < (1 - θ (p 1)) * deriv k₂ (p 0) := mul_pos (by linarith) (hd₂ _)
      have h4 : 0 ≤ θ (p 1) * deriv k₁ (p 0) := mul_nonneg c0 (hd₁ _).le
      linarith

/-- **The normal form.**  Smooth profiles `ρ > 0`, `y₁ > 1/2`, `y₂ < -1/2`, `z₁`, `z₂` and two
increasing functions `k₁`, `k₂` that vanish at `0` and are the same linear function far out give
a smooth bijection `T` of `ℝ³` with positive Jacobian determinant that preserves the sign of the
first coordinate and carries the curves `x ↦ (x, ρ x, 0)` and `x ↦ (x, -ρ x, 0)` to
`x ↦ (k₁ x, y₁ x, z₁ x)` and `x ↦ (k₂ x, y₂ x, z₂ x)`.  If the two target curves start at
`(0, 1, 0)` and `(0, -1, 0)` and `ρ 0 = 1`, then `T` fixes the plane `x = 0` pointwise. -/
theorem exists_of_profiles {ρ y₁ y₂ z₁ z₂ k₁ k₂ : ℝ → ℝ} {C : ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂) (hz₁ : ContDiff ℝ ∞ z₁)
    (hz₂ : ContDiff ℝ ∞ z₂) (hk₁ : ContDiff ℝ ∞ k₁) (hk₂ : ContDiff ℝ ∞ k₂)
    (hρpos : ∀ x, 0 < ρ x) (hy₁' : ∀ x, 1 / 2 < y₁ x) (hy₂' : ∀ x, y₂ x < -(1 / 2))
    (hd₁ : ∀ x, 0 < deriv k₁ x) (hd₂ : ∀ x, 0 < deriv k₂ x) (hk₁0 : k₁ 0 = 0) (hk₂0 : k₂ 0 = 0)
    (hC : 0 < C) (hl₁ : ∀ x, 1 ≤ |x| → k₁ x = C * x) (hl₂ : ∀ x, 1 ≤ |x| → k₂ x = C * x) :
    ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ T ∧
      Function.Bijective T ∧ (∀ p, 0 < (fderiv ℝ T p).det) ∧ (∀ p, 0 < (T p) 0 ↔ 0 < p 0) ∧
      (∀ p, (T p) 0 = 0 ↔ p 0 = 0) ∧ (∀ x, T !₂[x, ρ x, 0] = !₂[k₁ x, y₁ x, z₁ x]) ∧
      (∀ x, T !₂[x, -ρ x, 0] = !₂[k₂ x, y₂ x, z₂ x]) ∧
      (ρ 0 = 1 → y₁ 0 = 1 → y₂ 0 = -1 → z₁ 0 = 0 → z₂ 0 = 0 → ∀ p, p 0 = 0 → T p = p) := by
  have hρne : ∀ x, ρ x ≠ 0 := fun x => (hρpos x).ne'
  have h2ρne : ∀ x, 2 * ρ x ≠ 0 := fun x => mul_ne_zero two_ne_zero (hρne x)
  have h2ρ : ContDiff ℝ ∞ fun x => 2 * ρ x := contDiff_const.mul hρ
  set α₂ : ℝ → ℝ := fun x => (z₁ x - z₂ x) / (2 * ρ x) with hα₂
  set β₂ : ℝ → ℝ := fun x => (z₁ x + z₂ x) / 2 with hβ₂
  set α₁ : ℝ → ℝ := fun x => (y₁ x - y₂ x) / (2 * ρ x) with hα₁
  set β₁ : ℝ → ℝ := fun x => (y₁ x + y₂ x) / 2 with hβ₁
  set θ : ℝ → ℝ := SmoothReparam.step (-(1 / 2)) (1 / 2) with hθ
  have hα₂s : ContDiff ℝ ∞ α₂ := (hz₁.sub hz₂).div h2ρ h2ρne
  have hβ₂s : ContDiff ℝ ∞ β₂ := (hz₁.add hz₂).div_const 2
  have hα₁s : ContDiff ℝ ∞ α₁ := (hy₁.sub hy₂).div h2ρ h2ρne
  have hβ₁s : ContDiff ℝ ∞ β₁ := (hy₁.add hy₂).div_const 2
  have hα₁pos : ∀ x, 0 < α₁ x := fun x =>
    div_pos (by have := hy₁' x; have := hy₂' x; linarith) (by have := hρpos x; linarith)
  have hθs : ContDiff ℝ ∞ θ := SmoothReparam.contDiff_step _ _
  have hlt : (-(1 / 2) : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hM₂s, hM₂b, hM₂d⟩ := shear_two hα₂s hβ₂s
  obtain ⟨hM₁s, hM₁b, hM₁d⟩ := stretch_one hα₁s hβ₁s hα₁pos
  obtain ⟨hRs, hRb, hRd⟩ := reparam_zero hk₁ hk₂ hθs hd₁ hd₂ hC hl₁ hl₂
    (fun y => SmoothReparam.step_nonneg _ _ y) (fun y => SmoothReparam.step_le_one _ _ y)
  set M₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    CoordinateUpdate.map (2 : Fin 3) fun q => q 2 + (α₂ (q 0) * q 1 + β₂ (q 0)) with hM₂
  set M₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    CoordinateUpdate.map (1 : Fin 3) fun q => α₁ (q 0) * q 1 + β₁ (q 0) with hM₁
  set R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    CoordinateUpdate.map (0 : Fin 3) fun q => θ (q 1) * k₁ (q 0) + (1 - θ (q 1)) * k₂ (q 0)
    with hR
  have hdiff : ∀ {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ f → ∀ x, DifferentiableAt ℝ f x := fun hf x =>
    hf.differentiable (by simp) x
  have hm₁ : StrictMono k₁ := strictMono_of_deriv_pos hd₁
  have hm₂ : StrictMono k₂ := strictMono_of_deriv_pos hd₂
  -- the first coordinate of the image
  have hzero : ∀ p, (R (M₁ (M₂ p))) 0 =
      θ ((M₁ (M₂ p)) 1) * k₁ (p 0) + (1 - θ ((M₁ (M₂ p)) 1)) * k₂ (p 0) := by
    intro p
    have h1 : (M₁ (M₂ p)) 0 = p 0 := by
      rw [hM₁, CoordinateUpdate.map_apply_of_ne (by decide), hM₂,
        CoordinateUpdate.map_apply_of_ne (by decide)]
    rw [hR, CoordinateUpdate.map_apply_self, h1]
  have hsign : ∀ p, (0 < (R (M₁ (M₂ p))) 0 ↔ 0 < p 0) ∧ ((R (M₁ (M₂ p))) 0 = 0 ↔ p 0 = 0) := by
    intro p
    rw [hzero]
    have c0 : 0 ≤ θ ((M₁ (M₂ p)) 1) := SmoothReparam.step_nonneg _ _ _
    have c1 : θ ((M₁ (M₂ p)) 1) ≤ 1 := SmoothReparam.step_le_one _ _ _
    rcases lt_trichotomy (p 0) 0 with h | h | h
    · have e1 : k₁ (p 0) < 0 := by rw [← hk₁0]; exact hm₁ h
      have e2 : k₂ (p 0) < 0 := by rw [← hk₂0]; exact hm₂ h
      have e3 : θ ((M₁ (M₂ p)) 1) * k₁ (p 0) + (1 - θ ((M₁ (M₂ p)) 1)) * k₂ (p 0) < 0 := by
        rcases eq_or_lt_of_le c1 with e | e
        · rw [e]; simpa using e1
        · nlinarith
      exact ⟨⟨fun h' => absurd h' (not_lt.2 e3.le), fun h' => absurd h' (not_lt.2 h.le)⟩,
        ⟨fun h' => absurd h' e3.ne, fun h' => absurd h' h.ne⟩⟩
    · rw [h, hk₁0, hk₂0]
      simp
    · have e1 : 0 < k₁ (p 0) := by rw [← hk₁0]; exact hm₁ h
      have e2 : 0 < k₂ (p 0) := by rw [← hk₂0]; exact hm₂ h
      have e3 : 0 < θ ((M₁ (M₂ p)) 1) * k₁ (p 0) + (1 - θ ((M₁ (M₂ p)) 1)) * k₂ (p 0) := by
        rcases eq_or_lt_of_le c1 with e | e
        · rw [e]; simpa using e1
        · nlinarith
      exact ⟨⟨fun _ => h, fun _ => e3⟩, ⟨fun h' => absurd h' e3.ne', fun h' => absurd h' h.ne'⟩⟩
  refine ⟨R ∘ M₁ ∘ M₂, hRs.comp (hM₁s.comp hM₂s), hRb.comp (hM₁b.comp hM₂b), fun p => ?_,
    fun p => (hsign p).1, fun p => (hsign p).2, fun x => ?_, fun x => ?_, ?_⟩
  · rw [CoordinateUpdate.det_fderiv_comp (hdiff hRs _) (hdiff (hM₁s.comp hM₂s) p),
      CoordinateUpdate.det_fderiv_comp (hdiff hM₁s _) (hdiff hM₂s p), hM₁d, hM₂d, mul_one]
    exact mul_pos (hRd _) (hα₁pos _)
  · have e2 : M₂ !₂[x, ρ x, 0] = !₂[x, ρ x, z₁ x] := by
      rw [hM₂, map_two_vec]
      congr 1
      simp only [hα₂, hβ₂]
      have := hρne x
      simp
      field_simp
      ring
    have e1 : M₁ !₂[x, ρ x, z₁ x] = !₂[x, y₁ x, z₁ x] := by
      rw [hM₁, map_one_vec]
      congr 1
      simp only [hα₁, hβ₁]
      have := hρne x
      simp
      field_simp
      ring
    have e0 : R !₂[x, y₁ x, z₁ x] = !₂[k₁ x, y₁ x, z₁ x] := by
      rw [hR, map_zero_vec]
      congr 1
      have h1 : θ (y₁ x) = 1 := SmoothReparam.step_of_ge hlt (hy₁' x).le
      simp [h1]
    show R (M₁ (M₂ !₂[x, ρ x, 0])) = _
    rw [e2, e1, e0]
  · have e2 : M₂ !₂[x, -ρ x, 0] = !₂[x, -ρ x, z₂ x] := by
      rw [hM₂, map_two_vec]
      congr 1
      simp only [hα₂, hβ₂]
      have := hρne x
      simp
      field_simp
      ring
    have e1 : M₁ !₂[x, -ρ x, z₂ x] = !₂[x, y₂ x, z₂ x] := by
      rw [hM₁, map_one_vec]
      congr 1
      simp only [hα₁, hβ₁]
      have := hρne x
      simp
      field_simp
      ring
    have e0 : R !₂[x, y₂ x, z₂ x] = !₂[k₂ x, y₂ x, z₂ x] := by
      rw [hR, map_zero_vec]
      congr 1
      have h1 : θ (y₂ x) = 0 := SmoothReparam.step_of_le hlt (hy₂' x).le
      simp [h1]
    show R (M₁ (M₂ !₂[x, -ρ x, 0])) = _
    rw [e2, e1, e0]
  · intro hρ0 h1 h2 h3 h4 p hp
    have e2 : M₂ p = p := by
      rw [hM₂]
      refine CoordinateUpdate.map_eq_self ?_
      simp [hα₂, hβ₂, hp, h3, h4]
    have e1 : M₁ p = p := by
      rw [hM₁]
      refine CoordinateUpdate.map_eq_self ?_
      simp [hα₁, hβ₁, hp, h1, h2, hρ0]
    have e0 : R p = p := by
      rw [hR]
      refine CoordinateUpdate.map_eq_self ?_
      simp [hp, hk₁0, hk₂0]
    show R (M₁ (M₂ p)) = p
    rw [e2, e1, e0]

/-- The germ chart for a germ through the points `(0, 1, 0)` and `(0, -1, 0)`: such a chart can
be chosen to fix the plane `x = 0` pointwise. -/
theorem exists_of_normalised {g : ℝ → EuclideanSpace ℝ (Fin 3)} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (h₁ : Real.pi / 2 ∈ U) (h₂ : 3 * Real.pi / 2 ∈ U)
    (hg₁ : g (Real.pi / 2) = !₂[0, 1, 0]) (hg₂ : g (3 * Real.pi / 2) = !₂[0, -1, 0])
    (hd₁ : deriv (fun t => g t 0) (Real.pi / 2) < 0)
    (hd₂ : 0 < deriv (fun t => g t 0) (3 * Real.pi / 2)) :
    ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ T ∧
      Function.Bijective T ∧ (∀ p, 0 < (fderiv ℝ T p).det) ∧ (∀ p, 0 < (T p) 0 ↔ 0 < p 0) ∧
      (∀ p, (T p) 0 = 0 ↔ p 0 = 0) ∧ (∀ p, p 0 = 0 → T p = p) ∧
      ∃ η > 0, ∀ t, (|t - Real.pi / 2| < η ∨ |t - 3 * Real.pi / 2| < η) →
        T (unknotCurve t) = g t := by
  have hpi := Real.pi_pos
  have h32 : 2 * Real.pi - Real.pi / 2 = 3 * Real.pi / 2 := by ring
  -- a window of the variable `x = cos t` in which the two branches stay in `U` and apart
  have hgc : ∀ t ∈ U, ContinuousAt g t := fun t ht => (hg.continuousOn).continuousAt (hU.mem_nhds ht)
  have hc1 : ContinuousAt (fun x : ℝ => Real.arccos x) 0 := Real.continuous_arccos.continuousAt
  have hc2 : ContinuousAt (fun x : ℝ => 2 * Real.pi - Real.arccos x) 0 :=
    (continuous_const.sub Real.continuous_arccos).continuousAt
  have hv1 : Real.arccos 0 = Real.pi / 2 := Real.arccos_zero
  have hv2 : 2 * Real.pi - Real.arccos 0 = 3 * Real.pi / 2 := by rw [hv1, h32]
  have ev1 : ∀ᶠ x in 𝓝 (0 : ℝ), Real.arccos x ∈ U :=
    hc1.eventually (hU.mem_nhds (by show Real.arccos 0 ∈ U; rw [hv1]; exact h₁))
  have ev2 : ∀ᶠ x in 𝓝 (0 : ℝ), 2 * Real.pi - Real.arccos x ∈ U :=
    hc2.eventually (hU.mem_nhds (by show 2 * Real.pi - Real.arccos 0 ∈ U; rw [hv2]; exact h₂))
  have hcoord : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i => by
    fun_prop
  have ev3 : ∀ᶠ x in 𝓝 (0 : ℝ), 1 / 2 < (g (Real.arccos x)) 1 := by
    have hcont : ContinuousAt (fun x : ℝ => (g (Real.arccos x)) 1) 0 := by
      have e1 : ContinuousAt g (Real.arccos 0) := by rw [hv1]; exact hgc _ h₁
      exact (hcoord 1).continuousAt.comp (e1.comp hc1)
    refine hcont.eventually (lt_mem_nhds ?_)
    show 1 / 2 < (g (Real.arccos 0)) 1
    rw [hv1, hg₁]
    norm_num
  have ev4 : ∀ᶠ x in 𝓝 (0 : ℝ), (g (2 * Real.pi - Real.arccos x)) 1 < -(1 / 2) := by
    have hcont : ContinuousAt (fun x : ℝ => (g (2 * Real.pi - Real.arccos x)) 1) 0 := by
      have e1 : ContinuousAt g (2 * Real.pi - Real.arccos 0) := by rw [hv2]; exact hgc _ h₂
      exact (hcoord 1).continuousAt.comp (ContinuousAt.comp (f := fun x : ℝ =>
        2 * Real.pi - Real.arccos x) e1 hc2)
    refine hcont.eventually (gt_mem_nhds ?_)
    show (g (2 * Real.pi - Real.arccos 0)) 1 < -(1 / 2)
    rw [hv2, hg₂]
    norm_num
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and (ev3.and ev4)))
  set δ : ℝ := min δ₀ (1 / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδle : δ ≤ 1 / 2 := min_le_right _ _
  have hwin : ∀ x : ℝ, |x| < δ → Real.arccos x ∈ U ∧ 2 * Real.pi - Real.arccos x ∈ U ∧
      1 / 2 < (g (Real.arccos x)) 1 ∧ (g (2 * Real.pi - Real.arccos x)) 1 < -(1 / 2) := by
    intro x hx
    exact hball (by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hx (min_le_left _ _))
  -- the clamp and the two branches as functions of `x`
  obtain ⟨c, hcs, hcd, hcid, hcb⟩ :=
    SmoothReparam.exists_clamp (a := δ / 2) (b := δ) (by linarith) (by linarith)
  have hc0 : c 0 = 0 := hcid 0 (by simpa using (by linarith : (0 : ℝ) ≤ δ / 2))
  have hcne : ∀ x, c x ∈ ({-1, 1}ᶜ : Set ℝ) := by
    intro x
    have h := abs_lt.1 (hcb x)
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor <;> intro h' <;> rw [h'] at h <;> linarith [h.1, h.2]
  have hφ₁ : ContDiff ℝ ∞ fun x : ℝ => Real.arccos (c x) :=
    Real.contDiffOn_arccos.comp_contDiff hcs hcne
  have hφ₂ : ContDiff ℝ ∞ fun x : ℝ => 2 * Real.pi - Real.arccos (c x) :=
    contDiff_const.sub hφ₁
  have hG₁ : ContDiff ℝ ∞ fun x : ℝ => g (Real.arccos (c x)) :=
    hg.comp_contDiff hφ₁ fun x => (hwin (c x) (hcb x)).1
  have hG₂ : ContDiff ℝ ∞ fun x : ℝ => g (2 * Real.pi - Real.arccos (c x)) :=
    hg.comp_contDiff hφ₂ fun x => (hwin (c x) (hcb x)).2.1
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i => by
    fun_prop
  have hG₁0 : g (Real.arccos (c 0)) = !₂[0, 1, 0] := by rw [hc0, hv1, hg₁]
  have hG₂0 : g (2 * Real.pi - Real.arccos (c 0)) = !₂[0, -1, 0] := by rw [hc0, hv2, hg₂]
  -- the derivatives at `0` of the first coordinates of the two branches
  have hcder : HasDerivAt c 1 0 := by
    have hev : c =ᶠ[𝓝 0] fun x => x := by
      have : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < δ / 2 := by
        have h := Metric.ball_mem_nhds (0 : ℝ) (by linarith : (0 : ℝ) < δ / 2)
        filter_upwards [h] with x hx
        simpa [Real.dist_eq] using hx
      filter_upwards [this] with x hx
      exact hcid x hx.le
    exact (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev
  have harc : HasDerivAt (fun x : ℝ => Real.arccos (c x)) (-1) 0 := by
    have h := Real.hasDerivAt_arccos (x := c 0) (by rw [hc0]; norm_num) (by rw [hc0]; norm_num)
    have h' : HasDerivAt (fun x : ℝ => Real.arccos (c x)) (-(1 / √(1 - c 0 ^ 2)) * 1) 0 :=
      h.comp 0 hcder
    convert h' using 1
    rw [hc0]
    norm_num
  have hg0₁ : HasDerivAt (fun t => g t 0) (deriv (fun t => g t 0) (Real.pi / 2)) (Real.pi / 2) :=
    (differentiableAt_of_deriv_ne_zero hd₁.ne).hasDerivAt
  have hg0₂ : HasDerivAt (fun t => g t 0) (deriv (fun t => g t 0) (3 * Real.pi / 2))
      (3 * Real.pi / 2) :=
    (differentiableAt_of_deriv_ne_zero hd₂.ne').hasDerivAt
  have hh₁d : HasDerivAt (fun x : ℝ => (g (Real.arccos (c x))) 0)
      (-deriv (fun t => g t 0) (Real.pi / 2)) 0 := by
    have e : HasDerivAt (fun t => g t 0) (deriv (fun t => g t 0) (Real.pi / 2))
        (Real.arccos (c 0)) := by rw [hc0, hv1]; exact hg0₁
    have h' : HasDerivAt ((fun t => g t 0) ∘ fun x : ℝ => Real.arccos (c x))
        (deriv (fun t => g t 0) (Real.pi / 2) * -1) 0 := e.comp 0 harc
    have h'' : HasDerivAt (fun x : ℝ => (g (Real.arccos (c x))) 0)
        (deriv (fun t => g t 0) (Real.pi / 2) * -1) 0 := h'
    convert h'' using 1
    ring
  have hh₂d : HasDerivAt (fun x : ℝ => (g (2 * Real.pi - Real.arccos (c x))) 0)
      (deriv (fun t => g t 0) (3 * Real.pi / 2)) 0 := by
    have e : HasDerivAt (fun t => g t 0) (deriv (fun t => g t 0) (3 * Real.pi / 2))
        (2 * Real.pi - Real.arccos (c 0)) := by rw [hc0, hv2]; exact hg0₂
    have harc' : HasDerivAt (fun x : ℝ => 2 * Real.pi - Real.arccos (c x)) 1 0 := by
      simpa using harc.const_sub (2 * Real.pi)
    have h' : HasDerivAt ((fun t => g t 0) ∘ fun x : ℝ => 2 * Real.pi - Real.arccos (c x))
        (deriv (fun t => g t 0) (3 * Real.pi / 2) * 1) 0 := e.comp 0 harc'
    have h'' : HasDerivAt (fun x : ℝ => (g (2 * Real.pi - Real.arccos (c x))) 0)
        (deriv (fun t => g t 0) (3 * Real.pi / 2) * 1) 0 := h'
    convert h'' using 1
    ring
  -- the two increasing functions
  set C : ℝ := max (2 * deriv (fun x : ℝ => (g (Real.arccos (c x))) 0) 0)
    (2 * deriv (fun x : ℝ => (g (2 * Real.pi - Real.arccos (c x))) 0) 0) with hC
  obtain ⟨k₁, hk₁s, hk₁d, ⟨δ₁, hδ₁, hk₁h⟩, hk₁l⟩ := SmoothReparam.exists_eq_near_zero_eq_linear
    (h := fun x : ℝ => (g (Real.arccos (c x))) 0) ((hproj 0).comp hG₁) (by rw [hG₁0]; simp)
    (by rw [hh₁d.deriv]; linarith) (C := C) (le_max_left _ _)
  obtain ⟨k₂, hk₂s, hk₂d, ⟨δ₂, hδ₂, hk₂h⟩, hk₂l⟩ := SmoothReparam.exists_eq_near_zero_eq_linear
    (h := fun x : ℝ => (g (2 * Real.pi - Real.arccos (c x))) 0) ((hproj 0).comp hG₂)
    (by rw [hG₂0]; simp) (by rw [hh₂d.deriv]; exact hd₂) (C := C) (le_max_right _ _)
  have hCpos : 0 < C := by
    have : 0 < 2 * deriv (fun x : ℝ => (g (Real.arccos (c x))) 0) 0 := by
      rw [hh₁d.deriv]; linarith
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hk₁0 : k₁ 0 = 0 := by
    rw [hk₁h 0 (by simpa using hδ₁.le), hG₁0]; simp
  have hk₂0 : k₂ 0 = 0 := by
    rw [hk₂h 0 (by simpa using hδ₂.le), hG₂0]; simp
  -- the profile of the circle
  have hsq : ∀ x, 0 < 1 - c x ^ 2 := by
    intro x
    have h := abs_lt.1 (hcb x)
    nlinarith [h.1, h.2]
  have hρs : ContDiff ℝ ∞ fun x : ℝ => Real.sqrt (1 - c x ^ 2) :=
    (contDiff_const.sub (hcs.pow 2)).sqrt fun x => (hsq x).ne'
  obtain ⟨T, hTs, hTb, hTd, hTpos, hTzero, hT₁, hT₂, hTfix⟩ := exists_of_profiles
    (ρ := fun x : ℝ => Real.sqrt (1 - c x ^ 2)) (y₁ := fun x : ℝ => (g (Real.arccos (c x))) 1)
    (y₂ := fun x : ℝ => (g (2 * Real.pi - Real.arccos (c x))) 1)
    (z₁ := fun x : ℝ => (g (Real.arccos (c x))) 2)
    (z₂ := fun x : ℝ => (g (2 * Real.pi - Real.arccos (c x))) 2) (k₁ := k₁) (k₂ := k₂) (C := C)
    hρs ((hproj 1).comp hG₁) ((hproj 1).comp hG₂) ((hproj 2).comp hG₁) ((hproj 2).comp hG₂)
    hk₁s hk₂s (fun x => Real.sqrt_pos.2 (hsq x)) (fun x => (hwin (c x) (hcb x)).2.2.1)
    (fun x => (hwin (c x) (hcb x)).2.2.2) hk₁d hk₂d hk₁0 hk₂0 hCpos hk₁l hk₂l
  refine ⟨T, hTs, hTb, hTd, hTpos, hTzero, ?_, ?_⟩
  · refine hTfix ?_ ?_ ?_ ?_ ?_
    · simp [hc0]
    · simp only; rw [hG₁0]; simp
    · simp only; rw [hG₂0]; simp
    · simp only; rw [hG₁0]; simp
    · simp only; rw [hG₂0]; simp
  · -- the size of the two windows
    set η : ℝ := min (min (δ / 2) (min δ₁ δ₂)) 1 with hη
    have hη1 : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ δ₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη3 : η ≤ δ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hη4 : η ≤ 1 := min_le_right _ _
    have hηpos : 0 < η := lt_min (lt_min (by linarith) (lt_min hδ₁ hδ₂)) one_pos
    have hpi3 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    -- the computation at a parameter `s` near `π / 2`
    have key : ∀ s : ℝ, |s - Real.pi / 2| < η → |Real.cos s| < η ∧ c (Real.cos s) = Real.cos s ∧
        Real.arccos (Real.cos s) = s ∧ Real.sin s = Real.sqrt (1 - c (Real.cos s) ^ 2) := by
      intro s hs
      have hs' := abs_lt.1 hs
      have hx : |Real.cos s| < η := by
        have e : Real.cos s = Real.sin (Real.pi / 2 - s) := (Real.sin_pi_div_two_sub s).symm
        rw [e]
        refine lt_of_le_of_lt Real.abs_sin_le_abs ?_
        rw [abs_sub_comm]
        exact hs
      have hcx : c (Real.cos s) = Real.cos s := hcid _ (by linarith)
      have harccos : Real.arccos (Real.cos s) = s :=
        Real.arccos_cos (by linarith [hs'.1]) (by linarith [hs'.2])
      refine ⟨hx, hcx, harccos, ?_⟩
      rw [hcx, ← Real.sin_arccos, harccos]
    refine ⟨η, hηpos, fun t ht => ?_⟩
    rcases ht with ht | ht
    · obtain ⟨hx, hcx, harccos, hsin⟩ := key t ht
      have e1 : unknotCurve t = !₂[Real.cos t, Real.sqrt (1 - c (Real.cos t) ^ 2), 0] := by
        show !₂[Real.cos t, Real.sin t, 0] = _
        rw [hsin]
      rw [e1, hT₁ (Real.cos t), hk₁h _ (by linarith)]
      simp only [hcx, harccos]
      ext i
      fin_cases i <;> simp
    · have ht' : |(2 * Real.pi - t) - Real.pi / 2| < η := by
        have e : 2 * Real.pi - t - Real.pi / 2 = -(t - 3 * Real.pi / 2) := by ring
        rw [e, abs_neg]
        exact ht
      obtain ⟨hx, hcx, harccos, hsin⟩ := key (2 * Real.pi - t) ht'
      have hcos : Real.cos (2 * Real.pi - t) = Real.cos t := Real.cos_two_pi_sub t
      have hsin' : Real.sin (2 * Real.pi - t) = -Real.sin t := Real.sin_two_pi_sub t
      rw [hcos] at hx hcx harccos hsin
      have e1 : unknotCurve t = !₂[Real.cos t, -Real.sqrt (1 - c (Real.cos t) ^ 2), 0] := by
        show !₂[Real.cos t, Real.sin t, 0] = _
        rw [← hsin, hsin', neg_neg]
      rw [e1, hT₂ (Real.cos t), hk₂h _ (by linarith)]
      have e2 : 2 * Real.pi - Real.arccos (c (Real.cos t)) = t := by
        rw [hcx, harccos]; ring
      simp only [e2]
      ext i
      fin_cases i <;> simp

end GermChart

/-- **Germ chart.**  Let `g` be a curve of `ℝ³`, smooth on an open set of parameters containing
`π/2` and `3π/2`, which is on the plane `x = 0` at these two parameters, at two distinct points,
and crosses it with negative velocity in the `x`-direction at `π/2` and positive velocity at
`3π/2`.  Then there is a smooth bijection `T` of `ℝ³` with positive Jacobian determinant which
preserves the sign of the coordinate `x`, carries the segment from `(0, 1, 0)` to `(0, -1, 0)`
affinely onto the segment between the two crossing points, and carries the unit circle onto `g`
near the two parameters: `T (cos t, sin t, 0) = g t` for `|t - π/2| < η` or `|t - 3π/2| < η`. -/
theorem exists_germChart {g : ℝ → EuclideanSpace ℝ (Fin 3)} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (h₁ : Real.pi / 2 ∈ U) (h₂ : 3 * Real.pi / 2 ∈ U)
    (hg₁ : g (Real.pi / 2) 0 = 0) (hg₂ : g (3 * Real.pi / 2) 0 = 0)
    (hne : g (Real.pi / 2) ≠ g (3 * Real.pi / 2))
    (hd₁ : deriv (fun t => g t 0) (Real.pi / 2) < 0)
    (hd₂ : 0 < deriv (fun t => g t 0) (3 * Real.pi / 2)) :
    ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ T ∧
      Function.Bijective T ∧ (∀ x, 0 < (fderiv ℝ T x).det) ∧ (∀ x, 0 < (T x) 0 ↔ 0 < x 0) ∧
      (∀ x, (T x) 0 = 0 ↔ x 0 = 0) ∧
      (∀ s : ℝ, T !₂[0, 1 - 2 * s, 0] = (1 - s) • g (Real.pi / 2) + s • g (3 * Real.pi / 2)) ∧
      ∃ η > 0, ∀ t, (|t - Real.pi / 2| < η ∨ |t - 3 * Real.pi / 2| < η) →
        T (unknotCurve t) = g t := by
  -- the affine map that moves `(0, ±1, 0)` to the two crossing points, and its inverse
  obtain ⟨ρ, hρs, hρi, hρd, hρ0, hρa, hρb, hρsurj, hρseg⟩ :=
    exists_affine_apply_zero_eq hg₁ hg₂ hne
  have hρbij : Function.Bijective ρ := ⟨hρi, hρsurj⟩
  have hρder : ∀ x, ∃ f' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt ρ (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x := by
    intro x
    refine ⟨(fderiv ℝ ρ x).toContinuousLinearEquivOfDetNeZero (hρd x).ne', ?_⟩
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ((hρs.differentiable (by simp)) x).hasFDerivAt
  set ρ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    ⇑(Equiv.ofBijective ρ hρbij).symm with hρ'
  have hρ's : ContDiff ℝ ∞ ρ' := PlaneIsotopy.contDiff_symm_of_bijective hρs hρbij hρder
  have hl : ∀ x, ρ' (ρ x) = x := fun x => Equiv.ofBijective_symm_apply_apply ρ hρbij x
  have hr : ∀ y, ρ (ρ' y) = y := fun y => Equiv.ofBijective_apply_symm_apply ρ hρbij y
  have hρ'0 : ∀ y, (ρ' y) 0 = y 0 := fun y => by rw [← hρ0 (ρ' y), hr]
  -- the germ read through the affine map
  have hfun : (fun t => (ρ' (g t)) 0) = fun t => g t 0 := funext fun t => hρ'0 (g t)
  obtain ⟨T, hTs, hTb, hTd, hTpos, hTzero, hTfix, η, hη, hTg⟩ :=
    GermChart.exists_of_normalised (g := fun t => ρ' (g t)) hU (hρ's.comp_contDiffOn hg) h₁ h₂
      (by rw [← hρa, hl]) (by rw [← hρb, hl]) (by rw [hfun]; exact hd₁) (by rw [hfun]; exact hd₂)
  have hdiff : ∀ {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ f → ∀ x, DifferentiableAt ℝ f x := fun hf x =>
    hf.differentiable (by simp) x
  refine ⟨ρ ∘ T, hρs.comp hTs, hρbij.comp hTb, fun x => ?_, fun x => ?_, fun x => ?_, fun s => ?_,
    η, hη, fun t ht => ?_⟩
  · rw [CoordinateUpdate.det_fderiv_comp (hdiff hρs _) (hdiff hTs x)]
    exact mul_pos (hρd _) (hTd x)
  · show 0 < (ρ (T x)) 0 ↔ 0 < x 0
    rw [hρ0]
    exact hTpos x
  · show (ρ (T x)) 0 = 0 ↔ x 0 = 0
    rw [hρ0]
    exact hTzero x
  · show ρ (T !₂[0, 1 - 2 * s, 0]) = _
    rw [hTfix _ (by simp), hρseg]
  · show ρ (T (unknotCurve t)) = g t
    rw [hTg t ht, hr]

end Knot
