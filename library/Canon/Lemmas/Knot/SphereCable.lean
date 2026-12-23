/-
Torus curves in the 3-sphere: isotopies through concentric tori, and the torus curves on the
standard tube of the great circle.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Knot.Torus
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.GreatCircleTubes

/-!
# Torus curves in the 3-sphere

The curve `t ↦ (r₁ e^{imt}, r₂ e^{int})` with `r₁² + r₂² = 1` lies on the 3-sphere.  It is a knot
when both radii are non-zero and `m`, `n` are coprime, and also when one radius is non-zero and
the corresponding integer is `±1`.  When the radii move smoothly through pairs for which the curve
is a knot, the knots at the two ends are isotopic: `Knot.Link.isotopic_of_torusPoint_family`.

The standard tube `(t, w) ↦ (e^{it}, w) / √(1 + |w|²)` of the great circle `t ↦ (e^{it}, 0)` has
the Clifford torus `|z₁| = |z₂|` as its boundary torus.  The curve `t ↦ (q t, e^{ipt})` of the
solid torus is carried to the curve `t ↦ (e^{iqt}, e^{ipt}) / √2`, which is the torus knot
`Knot.torusKnot p q`.

## Main results

* `Knot.Link.isotopic_of_torusPoint_family`: isotopy through torus curves of varying radii.
* `Knot.SphereTube.greatCircle_eq_unknot_toSphere`: the great circle is the image in the 3-sphere
  of the round circle of `ℝ³`.
* `Knot.SphereTube.torusKnot_apply_eq_tube`: the torus knot `T(p, q)` is the curve of type
  `(p, q)` on the boundary of the standard tube.
* `Knot.SphereTube.greatCircle_isotopic_torusKnot_one`: the torus knots `T(1, q)` are isotopic to
  the great circle.
* `Knot.SphereTube.preservesOrientation_tube`: the standard tubes of the great circle preserve
  the orientation of the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.Link

/-- Two knots in the 3-sphere of the form `t ↦ (r₁ e^{imt}, r₂ e^{int})`, for the values at `0`
and at `1` of a smooth path of radii `(r₁ u, r₂ u)` on the unit circle, are isotopic, provided
that for every `u` in `[0, 1]` the curve with radii `(r₁ u, r₂ u)` is a knot for one of three
reasons: `r₁ u ≠ 0` and `m = ±1`; or `r₂ u ≠ 0` and `n = ±1`; or both radii are non-zero and `m`,
`n` are coprime. -/
theorem isotopic_of_torusPoint_family
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (r₁ r₂ : ℝ → ℝ)
    (hr₁ : ContDiff ℝ ∞ r₁) (hr₂ : ContDiff ℝ ∞ r₂) (m n : ℤ)
    (hsph : ∀ u ∈ Set.Icc (0 : ℝ) 1, r₁ u ^ 2 + r₂ u ^ 2 = 1)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, (r₁ u ≠ 0 ∧ IsUnit m) ∨ (r₂ u ≠ 0 ∧ IsUnit n) ∨
      (r₁ u ≠ 0 ∧ r₂ u ≠ 0 ∧ IsCoprime m n))
    (h0 : ∀ t : ℝ, (L 0 t : EuclideanSpace ℝ (Fin 4)) = torusPoint (r₁ 0) (r₂ 0) (m * t) (n * t))
    (h1 : ∀ t : ℝ, (L' 0 t : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (r₁ 1) (r₂ 1) (m * t) (n * t)) : L.IsotopicB L' := by
  have hunit : ∀ {a : ℤ}, IsUnit a → ∀ {x : ℝ}, (∃ k : ℤ, (a : ℝ) * x = k * (2 * Real.pi)) →
      ∃ k : ℤ, x = k * (2 * Real.pi) := by
    intro a ha x hx
    obtain ⟨k, hk⟩ := hx
    rcases Int.isUnit_iff.1 ha with rfl | rfl
    · exact ⟨k, by simpa using hk⟩
    · refine ⟨-k, ?_⟩
      push_cast at hk ⊢
      linarith
  refine isotopic_of_sphereCurveFamily L L'
    (fun u _ t => torusPoint (r₁ u) (r₂ u) (m * t) (n * t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _
    exact torusPoint.contDiff (hr₁.comp contDiff_fst) (hr₂.comp contDiff_fst)
      (contDiff_const.mul contDiff_snd) (contDiff_const.mul contDiff_snd)
  · intro u hu _ t
    exact torusPoint.mem_sphere _ _ (hsph u hu)
  · intro u _ _ t
    show torusPoint (r₁ u) (r₂ u) (m * (t + 2 * Real.pi)) (n * (t + 2 * Real.pi)) =
      torusPoint (r₁ u) (r₂ u) (m * t) (n * t)
    rw [← torusPoint.add_int_mul_two_pi (r₁ u) (r₂ u) (m * t) (n * t) m n]
    congr 1 <;> ring
  · intro u hu _ t
    have hf : HasDerivAt (fun s : ℝ => (m : ℝ) * s) m t := by
      simpa using (hasDerivAt_id t).const_mul (m : ℝ)
    have hg : HasDerivAt (fun s : ℝ => (n : ℝ) * s) n t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    refine torusPoint.deriv_ne_zero hf hg ?_
    have hne : ∀ {a : ℤ}, IsUnit a → (a : ℝ) ≠ 0 := fun ha =>
      Int.cast_ne_zero.2 ha.ne_zero
    rcases hinj u hu with ⟨h, hm⟩ | ⟨h, hn⟩ | ⟨h₁, h₂, hc⟩
    · exact Or.inl (mul_ne_zero h (hne hm))
    · exact Or.inr (mul_ne_zero h (hne hn))
    · by_cases hm : m = 0
      · refine Or.inr (mul_ne_zero h₂ (Int.cast_ne_zero.2 ?_))
        rintro rfl
        rw [hm] at hc
        exact not_isUnit_zero (isCoprime_zero_left.1 hc)
      · exact Or.inl (mul_ne_zero h₁ (Int.cast_ne_zero.2 hm))
  · intro u hu i j s t h
    refine ⟨Subsingleton.elim i j, ?_⟩
    obtain ⟨e₁, e₂⟩ := torusPoint.eq_iff.1 h
    have d₁ : r₁ u ≠ 0 → ∃ k : ℤ, (m : ℝ) * (s - t) = k * (2 * Real.pi) := fun hr => by
      obtain ⟨k, hk⟩ := e₁.resolve_left hr
      exact ⟨k, by rw [← hk]; ring⟩
    have d₂ : r₂ u ≠ 0 → ∃ k : ℤ, (n : ℝ) * (s - t) = k * (2 * Real.pi) := fun hr => by
      obtain ⟨k, hk⟩ := e₂.resolve_left hr
      exact ⟨k, by rw [← hk]; ring⟩
    rcases hinj u hu with ⟨h, hm⟩ | ⟨h, hn⟩ | ⟨h₁, h₂, hc⟩
    · exact hunit hm (d₁ h)
    · exact hunit hn (d₂ h)
    · exact exists_int_mul_two_pi_of_isCoprime hc (d₁ h₁) (d₂ h₂)
  · intro i t
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact (h0 t).symm
  · intro i t
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact (h1 t).symm

end Knot.Link

namespace Knot.SphereTube

/-- The great circle of the 3-sphere is the image of the round circle of `ℝ³` under the inverse
stereographic projection. -/
theorem greatCircle_eq_unknot_toSphere : greatCircle = unknot.toSphere := by
  refine Link.ext fun i t => Subtype.ext ?_
  rw [coe_greatCircle, Link.coe_unknot_toSphere_apply]

/-- The point `(q t, e^{ipt})` of the boundary of the standard solid torus is carried by the
standard tube to the point `(e^{iqt}, e^{ipt}) / √2` of the Clifford torus. -/
theorem coe_tube_zero_torus (p q : ℤ) (t : ℝ) :
    ((tube 0 0 ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
  have hrho : rho ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) = √2 := by
    unfold rho
    rw [Complex.norm_exp_ofReal_mul_I]
    norm_num
  have htw : twist 0 ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) =
      Complex.exp (((p : ℝ) * t : ℝ) * Complex.I) := by
    simp [twist]
  change tubeFun 0 ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) = _
  rw [euclidean_four_ext_iff, tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two,
    tubeFun_apply_three, hrho, htw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp [one_div]

/-- The torus knot `T(p, q)` is the curve `t ↦ (e^{iqt}, e^{ipt}) / √2`. -/
theorem coe_torusKnot_apply (p q : ℤ) (h : Int.gcd p q = 1) (t : ℝ) :
    ((torusKnot p q h 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
  change torusCurve p q 0 t = _
  unfold torusCurve
  rw [h]
  simp

/-- The torus knot `T(p, q)` is the curve of type `(p, q)` on the boundary torus of the standard
tube of the great circle: it runs `q` times along the great circle and `p` times around it. -/
theorem torusKnot_apply_eq_tube (p q : ℤ) (h : Int.gcd p q = 1) (t : ℝ) :
    torusKnot p q h 0 t =
      tube 0 0 ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) :=
  Subtype.ext ((coe_torusKnot_apply p q h t).trans (coe_tube_zero_torus p q t).symm)

/-- The great circle `t ↦ (0, e^{it})` of the 3-sphere, the core of the complementary solid
torus of the standard tube. -/
def axisCircle : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Link.ofSphereCurve (fun _ t => torusPoint 0 1 0 t)
    (fun _ => torusPoint.contDiff contDiff_const contDiff_const contDiff_const contDiff_id)
    (fun _ _ => torusPoint.mem_sphere _ _ (by norm_num))
    (fun _ t => by
      have h := torusPoint.add_int_mul_two_pi 0 1 0 t 0 1
      simpa using h)
    (fun _ t => torusPoint.deriv_ne_zero (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t)
      (Or.inr (by norm_num)))
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      have h2 := (torusPoint.eq_iff.1 h).2
      exact h2.resolve_left one_ne_zero⟩)

/-- The point of `ℝ⁴` at the parameter `t` of the circle `axisCircle`. -/
theorem coe_axisCircle (t : ℝ) :
    ((axisCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      torusPoint 0 1 0 t := rfl

/-- The torus knot `T(1, q)`, which runs `q` times along the great circle and once around it, is
isotopic to the core `t ↦ (0, e^{it})` of the complementary solid torus: its first radius shrinks
to zero. -/
theorem torusKnot_one_isotopic_axisCircle (q : ℤ) (h : Int.gcd 1 q = 1) :
    (torusKnot 1 q h).IsotopicB axisCircle := by
  have hpi := Real.pi_pos
  refine Link.isotopic_of_torusPoint_family _ _ (fun u => Real.cos (Real.pi / 4 * (1 + u)))
    (fun u => Real.sin (Real.pi / 4 * (1 + u))) ?_ ?_ q 1 ?_ ?_ ?_ ?_
  · exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.add contDiff_id))
  · exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.add contDiff_id))
  · intro u _
    exact Real.cos_sq_add_sin_sq _
  · intro u hu
    refine Or.inr (Or.inl ⟨?_, isUnit_one⟩)
    have h1 : 0 < Real.pi / 4 * (1 + u) := by nlinarith [hu.1]
    have h2 : Real.pi / 4 * (1 + u) < Real.pi := by nlinarith [hu.2]
    exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
  · intro t
    have hs : (1 : ℝ) / √2 = √2 / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [coe_torusKnot_apply, add_zero, mul_one, Real.cos_pi_div_four, Real.sin_pi_div_four, hs]
  · intro t
    have h2 : Real.pi / 4 * (1 + 1) = Real.pi / 2 := by ring
    rw [coe_axisCircle, h2, Real.cos_pi_div_two, Real.sin_pi_div_two, torusPoint.eq_iff]
    exact ⟨Or.inl rfl, Or.inr ⟨0, by simp⟩⟩

/-- The great circle `t ↦ (0, e^{it})` is isotopic to the great circle `t ↦ (e^{it}, 0)`: a
rotation of `ℂ²` by a quarter turn carries one to the other. -/
theorem axisCircle_isotopic_greatCircle : axisCircle.IsotopicB greatCircle := by
  refine Link.isotopic_of_torusPoint_family _ _ (fun u => Real.sin (Real.pi / 2 * u))
    (fun u => Real.cos (Real.pi / 2 * u)) ?_ ?_ 1 1 ?_ ?_ ?_ ?_
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · intro u _
    exact Real.sin_sq_add_cos_sq _
  · intro u _
    by_cases h : Real.sin (Real.pi / 2 * u) = 0
    · refine Or.inr (Or.inl ⟨?_, isUnit_one⟩)
      intro hc
      have := Real.sin_sq_add_cos_sq (Real.pi / 2 * u)
      rw [h, hc] at this
      norm_num at this
    · exact Or.inl ⟨h, isUnit_one⟩
  · intro t
    rw [coe_axisCircle, mul_zero, Real.sin_zero, Real.cos_zero, torusPoint.eq_iff]
    exact ⟨Or.inl rfl, Or.inr ⟨0, by simp⟩⟩
  · intro t
    rw [coe_greatCircle, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two,
      euclidean_four_ext_iff]
    simp

/-- The torus knot `T(1, q)` is isotopic to the great circle: it is unknotted. -/
theorem greatCircle_isotopic_torusKnot_one (q : ℤ) (h : Int.gcd 1 q = 1) :
    greatCircle.IsotopicB (torusKnot 1 q h) :=
  ((torusKnot_one_isotopic_axisCircle q h).trans axisCircle_isotopic_greatCircle).symm

/-- The standard tubes of the great circle, with any number of twists, preserve orientation, for
the standard orientation of the 3-sphere. -/
theorem preservesOrientation_tube (k : ℤ) :
    (tube k).PreservesOrientation (Manifold.sphereOrientation 3) :=
  (Tube.preservesOrientation_sphere_iff (tube k)).2 fun i x => frameDet_tube_pos k i x

end Knot.SphereTube
