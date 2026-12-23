/-
A knot of the 3-sphere with two corners: the image of a great circle under a homeomorphism of the
sphere that is not the image of any smooth knot.
-/
import Canon.Knot.Ambient
import Canon.Knot.Basic
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Manifold.SphereCurve
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The bent circle

The map `x ↦ x + |x 1| • e₂` of `ℝ⁴` is a homeomorphism, with inverse `x ↦ x - |x 1| • e₂`, and
commutes with the multiplication by non-negative numbers.  Followed by the radial projection it
is a homeomorphism `Knot.bend` of the unit sphere.  It maps the great circle
`t ↦ (cos t, sin t, 0, 0)` onto the *bent circle*, the curve
`t ↦ (cos t, sin t, |sin t|, 0) / √(1 + sin² t)`, which has corners at the two points
`(± 1, 0, 0, 0)`.

## Main results

* `Knot.bend`: the homeomorphism of the 3-sphere.
* `Knot.bentCircle`: the image of the great circle.
* `Knot.ambientIsotopic_greatCircle_bentCircle`: the bent circle is ambient isotopic to the great
  circle.
* `Knot.not_exists_carrier_eq_bentCircle`: the bent circle is not the image of a smooth knot.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

/-- The map `x ↦ x + s • |x 1| • e₂` of `ℝ⁴`, for a real number `s`: a shear that is linear on
each of the half spaces `x 1 ≥ 0` and `x 1 ≤ 0`. -/
noncomputable def bendFun (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  x + (s * |x 1|) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)

/-- The coordinates of the shear: only the third one changes, by `s * |x 1|`. -/
theorem bendFun_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    bendFun s x j = x j + if j = 2 then s * |x 1| else 0 := by
  simp [bendFun]

/-- The shear keeps the second coordinate. -/
theorem bendFun_apply_one (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : bendFun s x 1 = x 1 := by
  simp [bendFun_apply]

/-- The shears with opposite parameters are inverse to each other. -/
theorem bendFun_neg_bendFun (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    bendFun (-s) (bendFun s x) = x := by
  ext j
  rw [bendFun_apply, bendFun_apply_one, bendFun_apply]
  split_ifs <;> ring

/-- The shear commutes with the multiplication by a non-negative number. -/
theorem bendFun_smul (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin 4)) :
    bendFun s (c • x) = c • bendFun s x := by
  ext j
  simp only [bendFun_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  split_ifs <;> ring

/-- The shear is continuous. -/
theorem continuous_bendFun (s : ℝ) : Continuous (bendFun s) := by
  unfold bendFun
  fun_prop

/-- The shear does not vanish away from the origin. -/
theorem bendFun_ne_zero (s : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    bendFun s x ≠ 0 := by
  intro h
  apply hx
  have := bendFun_neg_bendFun s x
  rw [h] at this
  rw [← this]
  ext j
  simp [bendFun_apply]

/-- The radial projection of the shear with parameter `s`, as a map of the unit sphere. -/
noncomputable def bendSphere (s : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖bendFun s x‖⁻¹ • bendFun s x, by
    have h : bendFun s (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
      bendFun_ne_zero s (ne_zero_of_mem_unit_sphere x)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The radial projection of the shear, as a vector of `ℝ⁴`. -/
theorem coe_bendSphere (s : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (bendSphere s x : EuclideanSpace ℝ (Fin 4)) = ‖bendFun s x‖⁻¹ • bendFun s x :=
  rfl

/-- On the sphere, the projected shears with opposite parameters are inverse to each other. -/
theorem bendSphere_neg_bendSphere (s : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    bendSphere (-s) (bendSphere s x) = x := by
  have h : bendFun s (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    bendFun_ne_zero s (ne_zero_of_mem_unit_sphere x)
  have hn : 0 < ‖bendFun s (x : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.2 h
  apply Subtype.ext
  rw [coe_bendSphere, coe_bendSphere, bendFun_smul _ (inv_nonneg.2 hn.le), bendFun_neg_bendFun,
    norm_smul, norm_inv, norm_norm, norm_eq_of_mem_sphere x, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hn.ne', one_smul]

/-- The projected shear is a continuous map of the sphere. -/
theorem continuous_bendSphere (s : ℝ) : Continuous (bendSphere s) := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      bendFun s (x : EuclideanSpace ℝ (Fin 4)) :=
    (continuous_bendFun s).comp continuous_subtype_val
  exact (hc.norm.inv₀ fun x =>
    norm_ne_zero_iff.2 (bendFun_ne_zero s (ne_zero_of_mem_unit_sphere x))).smul hc

/-- The homeomorphism of the 3-sphere induced by the shear `x ↦ x + |x 1| • e₂` of `ℝ⁴` and
the radial projection. -/
noncomputable def bend : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := bendSphere 1
  invFun := bendSphere (-1)
  left_inv := bendSphere_neg_bendSphere 1
  right_inv x := by
    have := bendSphere_neg_bendSphere (-1) x
    rwa [neg_neg] at this
  continuous_toFun := continuous_bendSphere 1
  continuous_invFun := continuous_bendSphere (-1)

/-- The bent circle: the image of the great circle `t ↦ (cos t, sin t, 0, 0)` of the 3-sphere
under the homeomorphism `Knot.bend`. -/
def bentCircle : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  bend '' SphereTube.greatCircle.carrier

/-- The radial projections of the shears form a jointly continuous family of maps of the
sphere. -/
theorem continuous_bendSphere_prod :
    Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => bendSphere p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      bendFun p.1 (p.2 : EuclideanSpace ℝ (Fin 4)) := by
    unfold bendFun
    fun_prop
  exact (hc.norm.inv₀ fun p =>
    norm_ne_zero_iff.2 (bendFun_ne_zero p.1 (ne_zero_of_mem_unit_sphere p.2))).smul hc

/-- The homeomorphism of the 3-sphere induced by the shear `x ↦ x + s • |x 1| • e₂` of `ℝ⁴`
and the radial projection; for `s = 1` it is `Knot.bend`, for `s = 0` the identity. -/
noncomputable def bendHomeomorph (s : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := bendSphere s
  invFun := bendSphere (-s)
  left_inv := bendSphere_neg_bendSphere s
  right_inv x := by
    have := bendSphere_neg_bendSphere (-s) x
    rwa [neg_neg] at this
  continuous_toFun := continuous_bendSphere s
  continuous_invFun := continuous_bendSphere (-s)

/-- For the parameter `1` the homeomorphism is `Knot.bend`. -/
theorem bendHomeomorph_one : bendHomeomorph 1 = bend := rfl

/-- For the parameter `0` the homeomorphism is the identity. -/
theorem bendHomeomorph_zero : bendHomeomorph 0 = Homeomorph.refl _ := by
  ext x : 1
  apply Subtype.ext
  change (bendSphere 0 x : EuclideanSpace ℝ (Fin 4)) = x
  have h : bendFun 0 (x : EuclideanSpace ℝ (Fin 4)) = x := by simp [bendFun]
  rw [coe_bendSphere, h, norm_eq_of_mem_sphere x, inv_one, one_smul]

/-- The bent circle is ambient isotopic to the great circle: the homeomorphisms induced by the
shears `x ↦ x + s • |x 1| • e₂`, `0 ≤ s ≤ 1`, lead from the identity to `Knot.bend`. -/
theorem ambientIsotopic_greatCircle_bentCircle :
    AmbientIsotopic SphereTube.greatCircle.carrier bentCircle := by
  have h := AmbientIsotopic.of_family (fun t : unitInterval => bendHomeomorph t) (by
    have h1 : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ((p.1 : ℝ), p.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h2 := Continuous.comp continuous_bendSphere_prod h1
    exact h2) (by simp [bendHomeomorph_zero]) SphereTube.greatCircle.carrier
  have h3 : bendHomeomorph ((1 : unitInterval) : ℝ) = bend := by
    rw [Set.Icc.coe_one, bendHomeomorph_one]
  rw [h3] at h
  exact h

/-- The last coordinate of a point of the bent circle vanishes and its third coordinate is the
absolute value of the second one. -/
theorem apply_of_mem_bentCircle {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ bentCircle) :
    (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      (y : EuclideanSpace ℝ (Fin 4)) 2 = |(y : EuclideanSpace ℝ (Fin 4)) 1| := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
  have hx : ((SphereTube.greatCircle i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] :=
    SphereTube.coe_greatCircle i t
  have hb : (bend (SphereTube.greatCircle i t) : EuclideanSpace ℝ (Fin 4)) =
      ‖bendFun 1 (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
        bendFun 1 (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
    rw [← hx]
    rfl
  rw [hb]
  simp only [PiLp.smul_apply, smul_eq_mul, bendFun_apply]
  constructor
  · simp
  · simp [abs_mul, abs_of_nonneg]

/-- The point `(1, 0, 0, 0)` lies on the bent circle. -/
theorem single_mem_bentCircle :
    (⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ bentCircle := by
  refine ⟨SphereTube.greatCircle 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩, ?_⟩
  apply Subtype.ext
  have hx : ((SphereTube.greatCircle 0 0 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
    rw [SphereTube.coe_greatCircle]
    ext j
    fin_cases j <;> simp
  have hb : bendFun 1 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
    ext j
    simp [bendFun_apply]
  change ‖bendFun 1 ((SphereTube.greatCircle 0 0 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4))‖⁻¹ • bendFun 1 ((SphereTube.greatCircle 0 0 :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
  rw [hx, hb]
  simp

/-- **The bent circle is not the image of a smooth knot.**  A smooth parametrization would have
velocity zero at the corner `(1, 0, 0, 0)`: there the first coordinate is largest, the last
coordinate is constant, and the third coordinate, the absolute value of the second one, is
smallest together with its sum and its difference with the second one. -/
theorem not_exists_carrier_eq_bentCircle :
    ¬ ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.carrier = bentCircle := by
  rintro ⟨K, hK⟩
  have hmem : ∀ t, K 0 t ∈ bentCircle := fun t => hK ▸ Set.mem_iUnion.2 ⟨0, t, rfl⟩
  obtain ⟨i, t₀, ht₀⟩ : ∃ i t₀, K i t₀ = (⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    have := single_mem_bentCircle
    rw [← hK] at this
    exact Set.mem_iUnion.1 this
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hsm : ContDiff ℝ ∞ fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)) := K.contDiff_coe_sphere 0
  have hd : HasDerivAt (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)))
      (deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀) t₀ :=
    ((hsm.differentiable (by simp)) t₀).hasDerivAt
  have hne : deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ ≠ 0 :=
    Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((K.contMDiff 0).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero 0 t₀)
  have hcoord : ∀ j : Fin 4, HasDerivAt (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)) j)
      (deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ j) t₀ := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ hd
  have hγ0 : (K 0 t₀ : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) :=
    congrArg Subtype.val ht₀
  have h3 : deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ 3 = 0 := by
    have hconst : (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)) 3) = fun _ => 0 :=
      funext fun t => (apply_of_mem_bentCircle (hmem t)).1
    have := hcoord 3
    rw [hconst] at this
    exact this.unique (hasDerivAt_const t₀ 0)
  have h0 : deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ 0 = 0 := by
    refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) (hcoord 0)
    have h1 : (K 0 t : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 :=
      (le_abs_self _).trans ((PiLp.norm_apply_le (K 0 t : EuclideanSpace ℝ (Fin 4)) 0).trans_eq
        (norm_eq_of_mem_sphere (K 0 t)))
    rw [hγ0]
    simpa using h1
  have hm : deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ 2 -
      deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ 1 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_)
      ((hcoord 2).sub (hcoord 1))
    have h1 := (apply_of_mem_bentCircle (hmem t)).2
    have h2 := le_abs_self ((K 0 t : EuclideanSpace ℝ (Fin 4)) 1)
    change (K 0 t₀ : EuclideanSpace ℝ (Fin 4)) 2 - (K 0 t₀ : EuclideanSpace ℝ (Fin 4)) 1 ≤
      (K 0 t : EuclideanSpace ℝ (Fin 4)) 2 - (K 0 t : EuclideanSpace ℝ (Fin 4)) 1
    have e2 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 2 = 0 := by simp
    have e1 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 1 = 0 := by simp
    rw [hγ0, e2, e1]
    linarith
  have hp : deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ 2 +
      deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ 1 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_)
      ((hcoord 2).add (hcoord 1))
    have h1 := (apply_of_mem_bentCircle (hmem t)).2
    have h2 := neg_abs_le ((K 0 t : EuclideanSpace ℝ (Fin 4)) 1)
    change (K 0 t₀ : EuclideanSpace ℝ (Fin 4)) 2 + (K 0 t₀ : EuclideanSpace ℝ (Fin 4)) 1 ≤
      (K 0 t : EuclideanSpace ℝ (Fin 4)) 2 + (K 0 t : EuclideanSpace ℝ (Fin 4)) 1
    have e2 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 2 = 0 := by simp
    have e1 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 1 = 0 := by simp
    rw [hγ0, e2, e1]
    linarith
  apply hne
  ext j
  fin_cases j
  · simpa using h0
  · have : deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ 1 = 0 := by linarith
    simpa using this
  · have : deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t₀ 2 = 0 := by linarith
    simpa using this
  · simpa using h3

end Knot
