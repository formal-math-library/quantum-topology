/-
Coordinates on the 3-sphere, the rotations that mix its two complex coordinates, and the curves of
type `(p, q)` on the Clifford torus.
-/
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.TorusPoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Curves on the Clifford torus of the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `z₁ = x₀ + i x₁` and
`z₂ = x₂ + i x₃`.  This file gathers the explicit maps needed to test statements about knots
drawn on the Clifford torus `|z₁| = |z₂|`; it uses no notion of knot beyond ambient isotopy of
subsets, and it does not depend on the definition of torus knots.

## Main definitions and results

* `Knot.sphereMk`: a point of the 3-sphere from its four coordinates.
* `Knot.tilt θ`: the rotation `(z₁, z₂) ↦ (cos θ z₁ - sin θ z₂, sin θ z₁ + cos θ z₂)`, a
  homeomorphism of the 3-sphere; `Knot.ambientIsotopic_tilt_image`: it moves every subset by an
  ambient isotopy.
* `Knot.sphereMirror`: the mirror `z₂ ↦ conj z₂`.
* `Knot.cliffordMap u v`: the point `(u, v)/√2`; the map is an embedding of the torus `S¹ × S¹`
  (`Knot.isEmbedding_cliffordMap`) onto the set of the points with `|z₁| = |z₂|`
  (`Knot.exists_cliffordMap_eq`).
* `Knot.cliffordCurve p q`: the curve `z ↦ (z ^ q, z ^ p)/√2` of type `(p, q)`; for coprime `p`,
  `q` it is an embedding of the circle (`Knot.isEmbedding_cliffordCurve`) onto the set of the
  points `(u, v)/√2` with `u ^ p = v ^ q` (`Knot.cliffordMap_mem_range_cliffordCurve_iff`,
  `Knot.range_cliffordCurve`, `Knot.range_cliffordCurve_eq_setOf_zpow_eq`).
* `Knot.tilt_image_greatCircle`: the rotation by `π/4` carries the great circle `z₂ = 0` onto the
  curve of type `(1, 1)`.
* `Knot.coe_cliffordCurve_exp`: the curve of type `(p, q)` in the angle coordinate, as a curve of
  `Knot.torusPoint`.
-/

namespace Knot

open Topology

/-! ### Points of the 3-sphere by their coordinates -/

/-- A vector of `ℝ⁴` whose coordinates have squares adding up to `1` has norm `1`. -/
theorem norm_vec_four_eq_one {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    ‖(!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  have h2 : ‖(!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_four]
    linarith
  have h0 : 0 ≤ ‖(!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ := norm_nonneg _
  nlinarith

/-- The point of the unit sphere of `ℝ⁴` with coordinates `(a, b, c, d)`, where
`a² + b² + c² + d² = 1`. -/
noncomputable def sphereMk (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[a, b, c, d], mem_sphere_zero_iff_norm.2 (norm_vec_four_eq_one h)⟩

/-- The first coordinate of `sphereMk a b c d h` is `a`. -/
@[simp] theorem sphereMk_apply_zero (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (sphereMk a b c d h).1 0 = a := rfl

/-- The second coordinate of `sphereMk a b c d h` is `b`. -/
@[simp] theorem sphereMk_apply_one (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (sphereMk a b c d h).1 1 = b := rfl

/-- The third coordinate of `sphereMk a b c d h` is `c`. -/
@[simp] theorem sphereMk_apply_two (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (sphereMk a b c d h).1 2 = c := rfl

/-- The fourth coordinate of `sphereMk a b c d h` is `d`. -/
@[simp] theorem sphereMk_apply_three (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (sphereMk a b c d h).1 3 = d := rfl

/-- The squares of the four coordinates of a point of the unit sphere of `ℝ⁴` add up to `1`. -/
theorem sum_sq_apply_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm] at h
  have h2 := EuclideanSpace.real_norm_sq_eq x.1
  rw [h] at h2
  simp [Fin.sum_univ_four] at h2
  linarith

/-- Two points of the unit sphere of `ℝ⁴` with the same four coordinates are equal. -/
theorem sphere_ext_apply {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) (h3 : x.1 3 = y.1 3) :
    x = y := by
  apply Subtype.ext
  ext i
  fin_cases i <;> assumption

/-- Each coordinate is a continuous function on the unit sphere of `ℝ⁴`. -/
theorem continuous_apply_sphere (i : Fin 4) :
    Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- A map into the unit sphere of `ℝ⁴` given by four continuous coordinate functions is
continuous. -/
theorem continuous_sphereMk {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (h : ∀ t, a t ^ 2 + b t ^ 2 + c t ^ 2 + d t ^ 2 = 1) :
    Continuous fun t => sphereMk (a t) (b t) (c t) (d t) (h t) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simpa

/-! ### Rotations mixing the two complex coordinates -/

/-- The rotation of the 3-sphere by the angle `θ` in the coordinate planes `(x₀, x₂)` and
`(x₁, x₃)`; in complex coordinates, `(z₁, z₂) ↦ (cos θ z₁ - sin θ z₂, sin θ z₁ + cos θ z₂)`. -/
noncomputable def tiltFun (θ : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk (Real.cos θ * x.1 0 - Real.sin θ * x.1 2) (Real.cos θ * x.1 1 - Real.sin θ * x.1 3)
    (Real.sin θ * x.1 0 + Real.cos θ * x.1 2) (Real.sin θ * x.1 1 + Real.cos θ * x.1 3) (by
      have h1 := sum_sq_apply_sphere x
      have h2 := Real.sin_sq_add_cos_sq θ
      calc _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
            (x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2) := by ring
        _ = 1 := by rw [h1, h2, mul_one])

/-- Rotating by `θ` and then by `-θ` gives the point back. -/
theorem tiltFun_neg_tiltFun (θ : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    tiltFun (-θ) (tiltFun θ x) = x := by
  have h2 := Real.sin_sq_add_cos_sq θ
  apply sphere_ext_apply <;> simp only [tiltFun, sphereMk_apply_zero, sphereMk_apply_one,
    sphereMk_apply_two, sphereMk_apply_three, Real.cos_neg, Real.sin_neg]
  · linear_combination (x.1 0) * h2
  · linear_combination (x.1 1) * h2
  · linear_combination (x.1 2) * h2
  · linear_combination (x.1 3) * h2

/-- The rotations `tiltFun θ` depend continuously on the angle and on the point. -/
theorem continuous_tiltFun :
    Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => tiltFun p.1 p.2 := by
  have hc : Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Real.cos p.1 := Real.continuous_cos.comp continuous_fst
  have hs : Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Real.sin p.1 := Real.continuous_sin.comp continuous_fst
  have hx : ∀ i : Fin 4, Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      p.2.1 i := fun i => (continuous_apply_sphere i).comp continuous_snd
  exact continuous_sphereMk ((hc.mul (hx 0)).sub (hs.mul (hx 2)))
    ((hc.mul (hx 1)).sub (hs.mul (hx 3))) ((hs.mul (hx 0)).add (hc.mul (hx 2)))
    ((hs.mul (hx 1)).add (hc.mul (hx 3))) _

/-- Each rotation `tiltFun θ` is continuous. -/
theorem continuous_tiltFun_right (θ : ℝ) : Continuous (tiltFun θ) := by
  have h : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (θ, x) :=
    continuous_const.prodMk continuous_id
  have h2 := Continuous.comp continuous_tiltFun h
  exact h2

/-- The rotation `tiltFun θ` as a homeomorphism of the 3-sphere onto itself. -/
noncomputable def tilt (θ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := tiltFun θ
  invFun := tiltFun (-θ)
  left_inv := tiltFun_neg_tiltFun θ
  right_inv x := by
    have h := tiltFun_neg_tiltFun (-θ) x
    rw [neg_neg] at h
    exact h
  continuous_toFun := continuous_tiltFun_right θ
  continuous_invFun := continuous_tiltFun_right (-θ)

/-- The rotation by the angle `0` is the identity. -/
theorem tilt_zero : tilt 0 = Homeomorph.refl _ := by
  ext x : 1
  apply sphere_ext_apply <;> simp [tilt, tiltFun]

/-- Every subset of the 3-sphere is ambient isotopic to its image under a rotation `tilt θ`:
the rotations by the angles `t θ`, `0 ≤ t ≤ 1`, form an ambient isotopy. -/
theorem ambientIsotopic_tilt_image (θ : ℝ)
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    AmbientIsotopic K (tilt θ '' K) := by
  have h := AmbientIsotopic.of_family (fun t : unitInterval => tilt (t * θ)) (by
    have h1 : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ((p.1 : ℝ) * θ, p.2) :=
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd
    have h2 := Continuous.comp continuous_tiltFun h1
    exact h2) (by simp [tilt_zero]) K
  simpa using h

/-- The mirror `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` of the 3-sphere: complex conjugation of the
second complex coordinate. -/
noncomputable def sphereMirrorFun (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk (x.1 0) (x.1 1) (x.1 2) (-x.1 3) (by rw [neg_sq]; exact sum_sq_apply_sphere x)

/-- The mirror of the 3-sphere is an involution. -/
theorem sphereMirrorFun_sphereMirrorFun (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereMirrorFun (sphereMirrorFun x) = x := by
  apply sphere_ext_apply <;> simp [sphereMirrorFun]

/-- The mirror of the 3-sphere is continuous. -/
theorem continuous_sphereMirrorFun : Continuous sphereMirrorFun :=
  continuous_sphereMk (a := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 0)
    (b := fun x => x.1 1) (c := fun x => x.1 2) (d := fun x => -x.1 3)
    (continuous_apply_sphere 0) (continuous_apply_sphere 1) (continuous_apply_sphere 2)
    (continuous_apply_sphere 3).neg _

/-- The mirror `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` as a homeomorphism of the 3-sphere onto
itself. -/
noncomputable def sphereMirror :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := sphereMirrorFun
  invFun := sphereMirrorFun
  left_inv := sphereMirrorFun_sphereMirrorFun
  right_inv := sphereMirrorFun_sphereMirrorFun
  continuous_toFun := continuous_sphereMirrorFun
  continuous_invFun := continuous_sphereMirrorFun

/-- The mirror keeps the first three coordinates and changes the sign of the last one. -/
theorem sphereMirror_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereMirror x).1 0 = x.1 0 ∧ (sphereMirror x).1 1 = x.1 1 ∧ (sphereMirror x).1 2 = x.1 2 ∧
      (sphereMirror x).1 3 = -x.1 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The standard parametrisation of the Clifford torus -/

/-- The common radius `1/√2` of the two circles of the Clifford torus. -/
noncomputable def cliffordRadius : ℝ := (Real.sqrt 2)⁻¹

/-- The square of the radius `1/√2` is `1/2`. -/
theorem cliffordRadius_sq : cliffordRadius ^ 2 = 1 / 2 := by
  unfold cliffordRadius
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The radius `1/√2` is positive. -/
theorem cliffordRadius_pos : 0 < cliffordRadius := by
  unfold cliffordRadius
  positivity

/-- The unit complex number with real part `a` and imaginary part `b`, where `a² + b² = 1`. -/
noncomputable def circleMk (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨⟨a, b⟩, by
    rw [Submonoid.unitSphere]
    show (⟨a, b⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_mk]
    linarith⟩

/-- The real part of `circleMk a b h` is `a`. -/
@[simp] theorem circleMk_re (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : (circleMk a b h : ℂ).re = a := rfl

/-- The imaginary part of `circleMk a b h` is `b`. -/
@[simp] theorem circleMk_im (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : (circleMk a b h : ℂ).im = b := rfl

/-- The coordinates of `(u, v)/√2`, for unit complex numbers `u` and `v`, have squares adding up
to `1`. -/
theorem cliffordRadius_mul_sq_sum (u v : Circle) :
    (cliffordRadius * (u : ℂ).re) ^ 2 + (cliffordRadius * (u : ℂ).im) ^ 2 +
      (cliffordRadius * (v : ℂ).re) ^ 2 + (cliffordRadius * (v : ℂ).im) ^ 2 = 1 := by
  have hu := circle_re_sq_add_im_sq u
  have hv := circle_re_sq_add_im_sq v
  have hr := cliffordRadius_sq
  calc _ = cliffordRadius ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) +
        cliffordRadius ^ 2 * ((v : ℂ).re ^ 2 + (v : ℂ).im ^ 2) := by ring
    _ = 1 := by rw [hu, hv, hr]; norm_num

/-- The standard parametrisation of the Clifford torus: the pair `(u, v)` of unit complex numbers
goes to the point `(u, v)/√2` of the unit sphere of `ℂ² = ℝ⁴`. -/
noncomputable def cliffordMap (u v : Circle) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk (cliffordRadius * (u : ℂ).re) (cliffordRadius * (u : ℂ).im)
    (cliffordRadius * (v : ℂ).re) (cliffordRadius * (v : ℂ).im) (cliffordRadius_mul_sq_sum u v)

/-- The four coordinates of the point `(u, v)/√2`. -/
theorem cliffordMap_apply (u v : Circle) :
    (cliffordMap u v).1 0 = cliffordRadius * (u : ℂ).re ∧
      (cliffordMap u v).1 1 = cliffordRadius * (u : ℂ).im ∧
      (cliffordMap u v).1 2 = cliffordRadius * (v : ℂ).re ∧
      (cliffordMap u v).1 3 = cliffordRadius * (v : ℂ).im :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The first complex coordinate of `(u, v)/√2` has squared modulus `1/2`. -/
theorem cliffordMap_sq_fst (u v : Circle) :
    (cliffordMap u v).1 0 ^ 2 + (cliffordMap u v).1 1 ^ 2 = 1 / 2 := by
  have hu := circle_re_sq_add_im_sq u
  simp only [cliffordMap, sphereMk_apply_zero, sphereMk_apply_one]
  calc _ = cliffordRadius ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) := by ring
    _ = 1 / 2 := by rw [hu, cliffordRadius_sq, mul_one]

/-- The second complex coordinate of `(u, v)/√2` has squared modulus `1/2`. -/
theorem cliffordMap_sq_snd (u v : Circle) :
    (cliffordMap u v).1 2 ^ 2 + (cliffordMap u v).1 3 ^ 2 = 1 / 2 := by
  have hv := circle_re_sq_add_im_sq v
  simp only [cliffordMap, sphereMk_apply_two, sphereMk_apply_three]
  calc _ = cliffordRadius ^ 2 * ((v : ℂ).re ^ 2 + (v : ℂ).im ^ 2) := by ring
    _ = 1 / 2 := by rw [hv, cliffordRadius_sq, mul_one]

/-- The parametrisation `(u, v) ↦ (u, v)/√2` is injective. -/
theorem cliffordMap_injective {u v u' v' : Circle} (h : cliffordMap u v = cliffordMap u' v') :
    u = u' ∧ v = v' := by
  have hr := cliffordRadius_pos.ne'
  have h0 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 0) h
  have h1 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 1) h
  have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2) h
  have h3 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 3) h
  simp only [cliffordMap, sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two,
    sphereMk_apply_three] at h0 h1 h2 h3
  refine ⟨Circle.ext (Complex.ext ?_ ?_), Circle.ext (Complex.ext ?_ ?_)⟩
  · exact mul_left_cancel₀ hr h0
  · exact mul_left_cancel₀ hr h1
  · exact mul_left_cancel₀ hr h2
  · exact mul_left_cancel₀ hr h3

/-- The parametrisation `(u, v) ↦ (u, v)/√2` is continuous. -/
theorem continuous_cliffordMap : Continuous fun p : Circle × Circle => cliffordMap p.1 p.2 := by
  have hu : Continuous fun p : Circle × Circle => ((p.1 : Circle) : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous fun p : Circle × Circle => ((p.2 : Circle) : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_sphereMk (continuous_const.mul (Complex.continuous_re.comp hu))
    (continuous_const.mul (Complex.continuous_im.comp hu))
    (continuous_const.mul (Complex.continuous_re.comp hv))
    (continuous_const.mul (Complex.continuous_im.comp hv)) _

/-- The parametrisation `(u, v) ↦ (u, v)/√2` is a topological embedding of the torus
`S¹ × S¹` into the 3-sphere. -/
theorem isEmbedding_cliffordMap :
    IsEmbedding fun p : Circle × Circle => cliffordMap p.1 p.2 :=
  (continuous_cliffordMap.isClosedEmbedding fun _ _ h =>
    Prod.ext (cliffordMap_injective h).1 (cliffordMap_injective h).2).isEmbedding

/-- Every point of the 3-sphere whose two complex coordinates have the same modulus is of the
form `(u, v)/√2` for unit complex numbers `u`, `v`. -/
theorem exists_cliffordMap_eq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2) : ∃ u v : Circle, cliffordMap u v = x := by
  have h1 := sum_sq_apply_sphere x
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : cliffordRadius * Real.sqrt 2 = 1 := by
    unfold cliffordRadius
    exact inv_mul_cancel₀ (by positivity)
  refine ⟨circleMk (Real.sqrt 2 * x.1 0) (Real.sqrt 2 * x.1 1) ?_,
    circleMk (Real.sqrt 2 * x.1 2) (Real.sqrt 2 * x.1 3) ?_, ?_⟩
  · rw [mul_pow, mul_pow, hs]
    linarith
  · rw [mul_pow, mul_pow, hs]
    linarith
  · apply sphere_ext_apply <;> simp only [cliffordMap, sphereMk_apply_zero, sphereMk_apply_one,
      sphereMk_apply_two, sphereMk_apply_three, circleMk_re, circleMk_im] <;>
      rw [← mul_assoc, hr, one_mul]

/-! ### Curves of type `(p, q)` on the Clifford torus -/

/-- The curve of type `(p, q)` on the Clifford torus: `z ↦ (z ^ q, z ^ p)/√2`, for `z` on the
unit circle.  Its points `(z₁, z₂)` satisfy `(√2 z₁) ^ p = (√2 z₂) ^ q`. -/
noncomputable def cliffordCurve (p q : ℤ) (z : Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  cliffordMap (z ^ q) (z ^ p)

/-- The curve of type `(p, q)` is continuous. -/
theorem continuous_cliffordCurve (p q : ℤ) : Continuous (cliffordCurve p q) := by
  have h : Continuous fun z : Circle => (z ^ q, z ^ p) :=
    (continuous_zpow q).prodMk (continuous_zpow p)
  have h2 := Continuous.comp continuous_cliffordMap h
  exact h2

/-- For coprime `p` and `q` the curve of type `(p, q)` is injective: it is a simple closed
curve. -/
theorem cliffordCurve_injective {p q : ℤ} (hpq : IsCoprime p q) :
    Function.Injective (cliffordCurve p q) := by
  intro z w h
  obtain ⟨hq, hp⟩ := cliffordMap_injective h
  obtain ⟨a, b, hab⟩ := hpq
  calc z = z ^ (a * p + b * q) := by rw [hab, zpow_one]
    _ = (z ^ p) ^ a * (z ^ q) ^ b := by
      rw [zpow_add, mul_comm a p, mul_comm b q, zpow_mul, zpow_mul]
    _ = (w ^ p) ^ a * (w ^ q) ^ b := by rw [hp, hq]
    _ = w ^ (a * p + b * q) := by
      rw [zpow_add, mul_comm a p, mul_comm b q, zpow_mul, zpow_mul]
    _ = w := by rw [hab, zpow_one]

/-- For coprime `p` and `q` the curve of type `(p, q)` is a topological embedding of the circle
into the 3-sphere. -/
theorem isEmbedding_cliffordCurve {p q : ℤ} (hpq : IsCoprime p q) :
    IsEmbedding (cliffordCurve p q) :=
  ((continuous_cliffordCurve p q).isClosedEmbedding (cliffordCurve_injective hpq)).isEmbedding

/-- For coprime `p` and `q` the curve of type `(p, q)` is the set of the points `(u, v)/√2` of the
Clifford torus with `u ^ p = v ^ q`. -/
theorem cliffordMap_mem_range_cliffordCurve_iff {p q : ℤ} (hpq : IsCoprime p q) (u v : Circle) :
    cliffordMap u v ∈ Set.range (cliffordCurve p q) ↔ u ^ p = v ^ q := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hu, hv⟩ := cliffordMap_injective hz
    rw [← hu, ← hv, ← zpow_mul, ← zpow_mul, mul_comm]
  · intro h
    obtain ⟨a, b, hab⟩ := hpq
    refine ⟨v ^ a * u ^ b, ?_⟩
    have hu : (v ^ a * u ^ b) ^ q = u := by
      calc (v ^ a * u ^ b) ^ q = (v ^ q) ^ a * u ^ (b * q) := by
            rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm a q]
        _ = u ^ (a * p + b * q) := by rw [← h, ← zpow_mul, ← zpow_add, mul_comm p a]
        _ = u := by rw [hab, zpow_one]
    have hv : (v ^ a * u ^ b) ^ p = v := by
      calc (v ^ a * u ^ b) ^ p = v ^ (a * p) * (u ^ p) ^ b := by
            rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm b p]
        _ = v ^ (a * p + b * q) := by rw [h, ← zpow_mul, ← zpow_add, mul_comm q b]
        _ = v := by rw [hab, zpow_one]
    show cliffordMap ((v ^ a * u ^ b) ^ q) ((v ^ a * u ^ b) ^ p) = cliffordMap u v
    rw [hu, hv]

/-- The rotation by the angle `π/4` carries the great circle `z₂ = 0` of the 3-sphere onto the
curve of type `(1, 1)` on the Clifford torus, the great circle `z₁ = z₂`. -/
theorem tilt_image_greatCircle :
    tilt (Real.pi / 4) '' {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} =
      Set.range (cliffordCurve 1 1) := by
  have hc : Real.cos (Real.pi / 4) = cliffordRadius := by
    rw [Real.cos_pi_div_four]
    unfold cliffordRadius
    rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : Real.sin (Real.pi / 4) = cliffordRadius := by
    rw [Real.sin_pi_div_four]
    unfold cliffordRadius
    rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ext y
  constructor
  · rintro ⟨x, ⟨h2, h3⟩, rfl⟩
    have h1 := sum_sq_apply_sphere x
    have h2' : x.1 2 = 0 := h2
    have h3' : x.1 3 = 0 := h3
    refine ⟨circleMk (x.1 0) (x.1 1) ?_, ?_⟩
    · rw [h2', h3'] at h1
      linarith
    · apply sphere_ext_apply <;> simp [cliffordCurve, cliffordMap, tilt, tiltFun, hc, hs, h2', h3']
  · rintro ⟨z, rfl⟩
    refine ⟨sphereMk (z : ℂ).re (z : ℂ).im 0 0 ?_, ⟨rfl, rfl⟩, ?_⟩
    · have := circle_re_sq_add_im_sq z
      linarith
    · apply sphere_ext_apply <;> simp [cliffordCurve, cliffordMap, tilt, tiltFun, hc, hs]

/-- In the angle coordinate of the circle, the curve of type `(p, q)` is
`t ↦ (e^{iqt}, e^{ipt})/√2`. -/
theorem coe_cliffordCurve_exp (p q : ℤ) (t : ℝ) :
    ((cliffordCurve p q (Circle.exp t) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
  have hr : cliffordRadius = 1 / √2 := by
    unfold cliffordRadius
    rw [one_div]
  have hq : Circle.exp t ^ q = Circle.exp (q * t) := (Circle.exp_intCast_mul t q).symm
  have hp : Circle.exp t ^ p = Circle.exp (p * t) := (Circle.exp_intCast_mul t p).symm
  have hre : ∀ s : ℝ, ((Circle.exp s : Circle) : ℂ).re = Real.cos s := fun s => by
    simp [Circle.coe_exp]
  have him : ∀ s : ℝ, ((Circle.exp s : Circle) : ℂ).im = Real.sin s := fun s => by
    simp [Circle.coe_exp]
  rw [euclidean_four_ext_iff]
  simp only [cliffordCurve, cliffordMap, sphereMk_apply_zero, sphereMk_apply_one,
    sphereMk_apply_two, sphereMk_apply_three, torusPoint.apply_zero, torusPoint.apply_one,
    torusPoint.apply_two, torusPoint.apply_three, hq, hp, hr, hre, him]
  simp

/-- The point `(u, v)/√2` is the point of the 3-sphere whose complex coordinates
`z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃` are `u/√2` and `v/√2`. -/
theorem cliffordMap_eq_iff (u v : Circle) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    cliffordMap u v = x ↔
      (⟨x.1 0, x.1 1⟩ : ℂ) = (u : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (v : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hr : ∀ a : ℝ, a / Real.sqrt 2 = cliffordRadius * a := fun a => by
    unfold cliffordRadius
    rw [div_eq_inv_mul]
  constructor
  · rintro rfl
    obtain ⟨h0, h1, h2, h3⟩ := cliffordMap_apply u v
    constructor
    · apply Complex.ext
      · rw [Complex.div_ofReal_re, hr, h0]
      · rw [Complex.div_ofReal_im, hr, h1]
    · apply Complex.ext
      · rw [Complex.div_ofReal_re, hr, h2]
      · rw [Complex.div_ofReal_im, hr, h3]
  · rintro ⟨h1, h2⟩
    obtain ⟨e0, e1, e2, e3⟩ := cliffordMap_apply u v
    have a0 := congrArg Complex.re h1
    have a1 := congrArg Complex.im h1
    have a2 := congrArg Complex.re h2
    have a3 := congrArg Complex.im h2
    rw [Complex.div_ofReal_re, hr] at a0 a2
    rw [Complex.div_ofReal_im, hr] at a1 a3
    exact sphere_ext_apply (e0.trans a0.symm) (e1.trans a1.symm) (e2.trans a2.symm)
      (e3.trans a3.symm)

/-- The points `(u, v)/√2` are exactly the points of the 3-sphere whose two complex coordinates
have the same modulus. -/
theorem exists_cliffordMap_eq_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (∃ u v : Circle, cliffordMap u v = x) ↔
      x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := by
  constructor
  · rintro ⟨u, v, rfl⟩
    rw [cliffordMap_sq_fst, cliffordMap_sq_snd]
  · exact exists_cliffordMap_eq x

/-- The curve of type `(p, q)` is the set of the points of the 3-sphere with complex coordinates
`(z ^ q/√2, z ^ p/√2)`, for `z` on the unit circle. -/
theorem range_cliffordCurve (p q : ℤ) :
    Set.range (cliffordCurve p q) =
      {x | ∃ z : Circle, (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ q / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ p / ((Real.sqrt 2 : ℝ) : ℂ)} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    have h := (cliffordMap_eq_iff (z ^ q) (z ^ p) (cliffordCurve p q z)).1 rfl
    rwa [Circle.coe_zpow, Circle.coe_zpow] at h
  · rintro ⟨z, hz⟩
    refine ⟨z, (cliffordMap_eq_iff (z ^ q) (z ^ p) x).2 ?_⟩
    rwa [Circle.coe_zpow, Circle.coe_zpow]

/-- For coprime `p` and `q`, the curve of type `(p, q)` is cut out of the Clifford torus
`|z₁| = |z₂|` by the equation `(√2 z₁) ^ p = (√2 z₂) ^ q`. -/
theorem range_cliffordCurve_eq_setOf_zpow_eq {p q : ℤ} (hpq : IsCoprime p q) :
    Set.range (cliffordCurve p q) =
      {x | x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 ∧
        (((Real.sqrt 2 : ℝ) : ℂ) * ⟨x.1 0, x.1 1⟩) ^ p =
          (((Real.sqrt 2 : ℝ) : ℂ) * ⟨x.1 2, x.1 3⟩) ^ q} := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have key : ∀ (u v : Circle) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      cliffordMap u v = x → (((Real.sqrt 2 : ℝ) : ℂ) * ⟨x.1 0, x.1 1⟩ = (u : ℂ) ∧
        ((Real.sqrt 2 : ℝ) : ℂ) * ⟨x.1 2, x.1 3⟩ = (v : ℂ)) := by
    intro u v x h
    obtain ⟨h1, h2⟩ := (cliffordMap_eq_iff u v x).1 h
    rw [h1, h2]
    exact ⟨mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨h1, h2⟩ := key (z ^ q) (z ^ p) (cliffordCurve p q z) rfl
    refine ⟨(exists_cliffordMap_eq_iff _).1 ⟨z ^ q, z ^ p, rfl⟩, ?_⟩
    rw [h1, h2, ← Circle.coe_zpow, ← Circle.coe_zpow, ← zpow_mul, ← zpow_mul, mul_comm]
  · rintro ⟨hx, hpow⟩
    obtain ⟨u, v, rfl⟩ := (exists_cliffordMap_eq_iff x).2 hx
    obtain ⟨h1, h2⟩ := key u v _ rfl
    rw [h1, h2, ← Circle.coe_zpow, ← Circle.coe_zpow] at hpow
    exact (cliffordMap_mem_range_cliffordCurve_iff hpq u v).2 (Circle.ext hpow)

/-- The image of a set under the mirror of the 3-sphere, in coordinates. -/
theorem sphereMirror_image (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    sphereMirror '' K = {x | ∃ y ∈ K, x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2 ∧
      x.1 3 = -y.1 3} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, sphereMirror_apply y⟩
  · rintro ⟨y, hy, h0, h1, h2, h3⟩
    obtain ⟨e0, e1, e2, e3⟩ := sphereMirror_apply y
    exact ⟨y, hy, sphere_ext_apply (e0.trans h0.symm) (e1.trans h1.symm) (e2.trans h2.symm)
      (e3.trans h3.symm)⟩

/-! ### The frontier of a side of the torus -/

/-- In the unit sphere of `ℝ⁴`, the frontier of the part `x₂² + x₃² ≤ x₀² + x₁²` is the torus
`x₀² + x₁² = x₂² + x₃²`. -/
theorem frontier_setOf_sq_add_sq_le :
    frontier {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} =
      {x | x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2} := by
  have hf : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2 :=
    ((continuous_apply_sphere 0).pow 2).add ((continuous_apply_sphere 1).pow 2)
  have hg : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 2 ^ 2 + x.1 3 ^ 2 :=
    ((continuous_apply_sphere 2).pow 2).add ((continuous_apply_sphere 3).pow 2)
  apply Set.Subset.antisymm
  · intro x hx
    exact (frontier_le_subset_eq hg hf hx).symm
  · intro x hx
    have hx' : x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := hx
    have hs := sum_sq_apply_sphere x
    refine ⟨subset_closure (le_of_eq hx'.symm), fun hint => ?_⟩
    -- the points `((cos s - sin s) z₁, (cos s + sin s) z₂)` leave the part for small `s > 0`
    have hsph : ∀ s : ℝ, ((Real.cos s - Real.sin s) * x.1 0) ^ 2 +
        ((Real.cos s - Real.sin s) * x.1 1) ^ 2 + ((Real.cos s + Real.sin s) * x.1 2) ^ 2 +
        ((Real.cos s + Real.sin s) * x.1 3) ^ 2 = 1 := fun s => by
      have h1 := Real.cos_sq_add_sin_sq s
      have h2 : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 := by linarith
      have h3 : x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 := by linarith
      calc _ = (Real.cos s - Real.sin s) ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) +
            (Real.cos s + Real.sin s) ^ 2 * (x.1 2 ^ 2 + x.1 3 ^ 2) := by ring
        _ = Real.cos s ^ 2 + Real.sin s ^ 2 := by rw [h2, h3]; ring
        _ = 1 := h1
    have hφ : Continuous fun s : ℝ => sphereMk ((Real.cos s - Real.sin s) * x.1 0)
        ((Real.cos s - Real.sin s) * x.1 1) ((Real.cos s + Real.sin s) * x.1 2)
        ((Real.cos s + Real.sin s) * x.1 3) (hsph s) :=
      continuous_sphereMk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hsph
    have h0 : sphereMk ((Real.cos 0 - Real.sin 0) * x.1 0)
        ((Real.cos 0 - Real.sin 0) * x.1 1) ((Real.cos 0 + Real.sin 0) * x.1 2)
        ((Real.cos 0 + Real.sin 0) * x.1 3) (hsph 0) = x := by
      apply sphere_ext_apply <;> simp
    have hev : ∀ᶠ s in nhds (0 : ℝ), sphereMk ((Real.cos s - Real.sin s) * x.1 0)
        ((Real.cos s - Real.sin s) * x.1 1) ((Real.cos s + Real.sin s) * x.1 2)
        ((Real.cos s + Real.sin s) * x.1 3) (hsph s) ∈
          {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
            x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} := by
      have hint' : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} ∈
          nhds (sphereMk ((Real.cos 0 - Real.sin 0) * x.1 0)
            ((Real.cos 0 - Real.sin 0) * x.1 1) ((Real.cos 0 + Real.sin 0) * x.1 2)
            ((Real.cos 0 + Real.sin 0) * x.1 3) (hsph 0)) := by
        rw [h0]
        exact mem_interior_iff_mem_nhds.1 hint
      exact hφ.continuousAt hint'
    have hpos : ∀ᶠ s in nhds (0 : ℝ), s < Real.pi / 2 :=
      eventually_lt_nhds (by positivity)
    obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
      ((hev.and hpos).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists
        (f := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    have hs0' : 0 < s := hs0
    have hle : ((Real.cos s + Real.sin s) * x.1 2) ^ 2 + ((Real.cos s + Real.sin s) * x.1 3) ^ 2 ≤
        ((Real.cos s - Real.sin s) * x.1 0) ^ 2 + ((Real.cos s - Real.sin s) * x.1 1) ^ 2 := hs1
    have h2 : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 := by linarith
    have h3 : x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 := by linarith
    have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0' (by linarith [Real.pi_pos])
    have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs2⟩
    have e1 : ((Real.cos s + Real.sin s) * x.1 2) ^ 2 + ((Real.cos s + Real.sin s) * x.1 3) ^ 2 =
        (Real.cos s + Real.sin s) ^ 2 * (1 / 2) := by rw [← h3]; ring
    have e2 : ((Real.cos s - Real.sin s) * x.1 0) ^ 2 + ((Real.cos s - Real.sin s) * x.1 1) ^ 2 =
        (Real.cos s - Real.sin s) ^ 2 * (1 / 2) := by rw [← h2]; ring
    rw [e1, e2] at hle
    nlinarith [mul_pos hsin hcos]

end Knot
