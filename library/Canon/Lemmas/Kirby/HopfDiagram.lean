/-
A diagram of the complex Hopf link of the 3-sphere: the standard code of the Hopf link.
-/
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Diagram.Presents
import Canon.Diagram.Component
import Canon.Diagram.Linking
import Canon.Lemmas.Homfly.Examples

/-!
# A diagram of the complex Hopf link

The complex Hopf link of the 3-sphere, the two great circles `t ↦ (e^{it}, 0)` and
`t ↦ (0, e^{it})`, is isotopic to the image under the inverse stereographic projection of the
*flat Hopf link* of `ℝ³`: the unit circle of the horizontal plane together with the tilted circle
`t ↦ (8 cos t, 8 sin t, 15 cos t) / (17 - 15 sin t)`, which is the stereographic projection of the
curve `t ↦ (8 e^{it}, 15 e^{it}) / 17`.  The vertical projection of the flat Hopf link has two
crossings, at the parameters with sine `3 / 5`, and its code is the standard code
`LinkPoly.HomflyExample.hopf` of the Hopf link with the orientation `Kirby.flatHopfOrientation`,
for which both crossings are positive.

## Main definitions

* `Kirby.flatHopf`: the flat Hopf link of `ℝ³`.
* `Kirby.flatHopfDiagram`: its vertical projection.
* `Kirby.flatHopfOrientation`: the orientation of the standard code of the Hopf link in which the
  code is read off the diagram.
* `Kirby.hopfLabel`: the labelling of the two components of the code by the components of the
  link.

## Main results

* `Kirby.flatHopfDiagram_isProjectionOf`: the diagram is the projection of the flat Hopf link.
* `Kirby.isMarking_hopf`: the standard code of the Hopf link is read off the diagram.
* `Kirby.isotopic_complexHopf_flatHopf`: the complex Hopf link is isotopic to the flat Hopf link
  seen in the 3-sphere.
* `Kirby.hopfLabel_bijective`, `Kirby.hopfLabel_componentOf`: the labelling is a bijection and
  agrees with the components of the link on which the darts sit.
* `Kirby.linking_flatHopfOrientation`: the two components of the oriented code have linking
  number `1` and writhe `0`.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Kirby

/-- The denominator of the tilted circle: `17 - 15 sin t`, which is at least `2`. -/
def hopfDen (t : ℝ) : ℝ := 17 - 15 * sin t

/-- The denominator of the tilted circle is positive. -/
theorem hopfDen_pos (t : ℝ) : 0 < hopfDen t := by
  unfold hopfDen
  linarith [sin_le_one t]

/-- The denominator of the tilted circle does not vanish. -/
theorem hopfDen_ne_zero (t : ℝ) : hopfDen t ≠ 0 := (hopfDen_pos t).ne'

/-- The derivative of the denominator of the tilted circle. -/
theorem hasDerivAt_hopfDen (t : ℝ) : HasDerivAt hopfDen (-(15 * cos t)) t := by
  have h := ((hasDerivAt_sin t).const_mul (15 : ℝ)).const_sub (17 : ℝ)
  exact h

/-- The denominator of the tilted circle is a smooth function. -/
theorem contDiff_hopfDen : ContDiff ℝ ∞ hopfDen :=
  contDiff_const.sub (contDiff_const.mul contDiff_sin)

/-- The two circles of the flat Hopf link in `ℝ³`: the unit circle of the horizontal plane, and
the circle `t ↦ (8 cos t, 8 sin t, 15 cos t) / (17 - 15 sin t)`, the stereographic projection of
the curve `t ↦ (8 e^{it}, 15 e^{it}) / 17` of the 3-sphere. -/
def flatHopfCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then !₂[cos t, sin t, 0]
  else !₂[8 * cos t / hopfDen t, 8 * sin t / hopfDen t, 15 * cos t / hopfDen t]

/-- The first circle of the flat Hopf link is the unit circle of the horizontal plane. -/
theorem flatHopfCurve_zero (t : ℝ) : flatHopfCurve 0 t = !₂[cos t, sin t, 0] := if_pos rfl

/-- The second circle of the flat Hopf link is the tilted circle. -/
theorem flatHopfCurve_one (t : ℝ) :
    flatHopfCurve 1 t = !₂[8 * cos t / hopfDen t, 8 * sin t / hopfDen t, 15 * cos t / hopfDen t] :=
  if_neg (by decide)

/-- The two circles of the flat Hopf link are smooth curves. -/
theorem contDiff_flatHopfCurve (i : Fin 2) : ContDiff ℝ ∞ (flatHopfCurve i) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h : flatHopfCurve 0 = fun t => !₂[cos t, sin t, 0] := funext flatHopfCurve_zero
    rw [h, contDiff_euclidean]
    intro k
    fin_cases k
    · exact contDiff_cos
    · exact contDiff_sin
    · exact contDiff_const
  · have h : flatHopfCurve 1 = fun t =>
        !₂[8 * cos t / hopfDen t, 8 * sin t / hopfDen t, 15 * cos t / hopfDen t] :=
      funext flatHopfCurve_one
    rw [h, contDiff_euclidean]
    intro k
    fin_cases k
    · exact (contDiff_const.mul contDiff_cos).div contDiff_hopfDen hopfDen_ne_zero
    · exact (contDiff_const.mul contDiff_sin).div contDiff_hopfDen hopfDen_ne_zero
    · exact (contDiff_const.mul contDiff_cos).div contDiff_hopfDen hopfDen_ne_zero

/-- The two circles of the flat Hopf link have period `2π`. -/
theorem periodic_flatHopfCurve (i : Fin 2) : Function.Periodic (flatHopfCurve i) (2 * π) := by
  intro t
  simp only [flatHopfCurve, hopfDen, cos_add_two_pi, sin_add_two_pi]

/-- The velocity of the unit circle. -/
theorem hasDerivAt_flatHopfCurve_zero (t : ℝ) :
    HasDerivAt (flatHopfCurve 0) (!₂[-sin t, cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  have h : flatHopfCurve 0 = fun t => !₂[cos t, sin t, 0] := funext flatHopfCurve_zero
  rw [h, Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact hasDerivAt_cos t
  · exact hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of the tilted circle. -/
theorem hasDerivAt_flatHopfCurve_one (t : ℝ) :
    HasDerivAt (flatHopfCurve 1)
      (!₂[8 * (15 - 17 * sin t) / hopfDen t ^ 2, 136 * cos t / hopfDen t ^ 2,
        15 * (15 - 17 * sin t) / hopfDen t ^ 2] : EuclideanSpace ℝ (Fin 3)) t := by
  have h : flatHopfCurve 1 = fun t =>
      !₂[8 * cos t / hopfDen t, 8 * sin t / hopfDen t, 15 * cos t / hopfDen t] :=
    funext flatHopfCurve_one
  have hd := hopfDen_ne_zero t
  have hcs := sin_sq_add_cos_sq t
  rw [h, Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · show HasDerivAt (fun s => 8 * cos s / hopfDen s) (8 * (15 - 17 * sin t) / hopfDen t ^ 2) t
    refine (((hasDerivAt_cos t).const_mul (8 : ℝ)).div (hasDerivAt_hopfDen t) hd).congr_deriv ?_
    rw [div_left_inj' (pow_ne_zero 2 hd)]
    unfold hopfDen
    linear_combination (120 : ℝ) * hcs
  · show HasDerivAt (fun s => 8 * sin s / hopfDen s) (136 * cos t / hopfDen t ^ 2) t
    refine (((hasDerivAt_sin t).const_mul (8 : ℝ)).div (hasDerivAt_hopfDen t) hd).congr_deriv ?_
    rw [div_left_inj' (pow_ne_zero 2 hd)]
    unfold hopfDen
    ring
  · show HasDerivAt (fun s => 15 * cos s / hopfDen s) (15 * (15 - 17 * sin t) / hopfDen t ^ 2) t
    refine (((hasDerivAt_cos t).const_mul (15 : ℝ)).div (hasDerivAt_hopfDen t) hd).congr_deriv ?_
    rw [div_left_inj' (pow_ne_zero 2 hd)]
    unfold hopfDen
    linear_combination (225 : ℝ) * hcs

/-- The velocities of the two circles of the flat Hopf link do not vanish. -/
theorem deriv_flatHopfCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (flatHopfCurve i) t ≠ 0 := by
  have hcs := sin_sq_add_cos_sq t
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [(hasDerivAt_flatHopfCurve_zero t).deriv]
    intro h
    have h0 : -sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
    nlinarith
  · rw [(hasDerivAt_flatHopfCurve_one t).deriv]
    intro h
    have hd := pow_ne_zero 2 (hopfDen_ne_zero t)
    have h0 : 8 * (15 - 17 * sin t) / hopfDen t ^ 2 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : 136 * cos t / hopfDen t ^ 2 = 0 := congrFun (congrArg WithLp.ofLp h) 1
    rw [div_eq_zero_iff] at h0 h1
    have h0' : 8 * (15 - 17 * sin t) = 0 := h0.resolve_right hd
    have h1' : 136 * cos t = 0 := h1.resolve_right hd
    nlinarith

/-- The horizontal part of a point of the tilted circle is `8 / (17 - 15 sin t)` times the point
`(cos t, sin t)` of the unit circle. -/
theorem flatHopfCurve_one_sq (t : ℝ) :
    (8 * cos t / hopfDen t) ^ 2 + (8 * sin t / hopfDen t) ^ 2 = (8 / hopfDen t) ^ 2 := by
  have hcs := sin_sq_add_cos_sq t
  have hd := hopfDen_ne_zero t
  field_simp
  linear_combination hcs

/-- A point of the tilted circle whose horizontal part has norm `1` has `sin t = 3 / 5`. -/
theorem sin_eq_of_hopfDen_eq {t : ℝ} (h : (8 / hopfDen t) ^ 2 = 1) : sin t = 3 / 5 := by
  have hd := hopfDen_pos t
  have h1 : 8 / hopfDen t = 1 := by
    have h2 : (0 : ℝ) ≤ 8 / hopfDen t := by positivity
    nlinarith
  rw [div_eq_one_iff_eq hd.ne'] at h1
  unfold hopfDen at h1
  linarith

/-- Two parameters of the tilted circle with the same horizontal projection have the same sine
and cosine. -/
theorem cos_sin_eq_of_flatHopfCurve_one {s t : ℝ}
    (h0 : 8 * cos s / hopfDen s = 8 * cos t / hopfDen t)
    (h1 : 8 * sin s / hopfDen s = 8 * sin t / hopfDen t) : cos s = cos t ∧ sin s = sin t := by
  have hs := hopfDen_pos s
  have ht := hopfDen_pos t
  have e : (8 / hopfDen s) ^ 2 = (8 / hopfDen t) ^ 2 := by
    rw [← flatHopfCurve_one_sq, ← flatHopfCurve_one_sq, h0, h1]
  have e1 : 8 / hopfDen s = 8 / hopfDen t := by
    have p1 : (0 : ℝ) ≤ 8 / hopfDen s := by positivity
    have p2 : (0 : ℝ) ≤ 8 / hopfDen t := by positivity
    nlinarith
  have e2 : hopfDen s = hopfDen t := by
    rw [div_eq_div_iff hs.ne' ht.ne'] at e1
    linarith
  rw [e2] at h0 h1
  constructor
  · have := (div_left_inj' ht.ne').1 h0
    linarith
  · have := (div_left_inj' ht.ne').1 h1
    linarith

/-- The two circles of the flat Hopf link are disjoint, and each of them is injective up to the
period. -/
theorem flatHopfCurve_injective (i j : Fin 2) (s t : ℝ)
    (h : flatHopfCurve i s = flatHopfCurve j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hcross : ∀ s t : ℝ, flatHopfCurve 0 s ≠ flatHopfCurve 1 t := by
    intro s t h
    rw [flatHopfCurve_zero, flatHopfCurve_one] at h
    have h0 : cos s = 8 * cos t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : sin s = 8 * sin t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (0 : ℝ) = 15 * cos t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 2
    have hn : (8 / hopfDen t) ^ 2 = 1 := by
      rw [← flatHopfCurve_one_sq, ← h0, ← h1]
      linarith [sin_sq_add_cos_sq s]
    have hsin := sin_eq_of_hopfDen_eq hn
    have hc : cos t = 0 := by
      have h3 := h2.symm
      rw [div_eq_zero_iff] at h3
      have := h3.resolve_right (hopfDen_ne_zero t)
      linarith
    have := sin_sq_add_cos_sq t
    rw [hsin, hc] at this
    norm_num at this
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro h
    rw [flatHopfCurve_zero, flatHopfCurve_zero] at h
    have h0 : cos s = cos t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : sin s = sin t := congrFun (congrArg WithLp.ofLp h) 1
    exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩
  · intro h
    exact absurd h (hcross s t)
  · intro h
    exact absurd h.symm (hcross t s)
  · intro h
    rw [flatHopfCurve_one, flatHopfCurve_one] at h
    have h0 : 8 * cos s / hopfDen s = 8 * cos t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : 8 * sin s / hopfDen s = 8 * sin t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 1
    obtain ⟨hc, hs⟩ := cos_sin_eq_of_flatHopfCurve_one h0 h1
    exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs⟩

/-- The flat Hopf link in `ℝ³`: the unit circle of the horizontal plane and the circle
`t ↦ (8 cos t, 8 sin t, 15 cos t) / (17 - 15 sin t)`, which passes through the disc of the
first. -/
def flatHopf : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff flatHopfCurve contDiff_flatHopfCurve periodic_flatHopfCurve
    deriv_flatHopfCurve_ne_zero flatHopfCurve_injective

/-- The component `0` of the flat Hopf link is the unit circle of the horizontal plane. -/
theorem flatHopf_zero (t : ℝ) : flatHopf 0 t = !₂[cos t, sin t, 0] := flatHopfCurve_zero t

/-- The component `1` of the flat Hopf link is the tilted circle. -/
theorem flatHopf_one (t : ℝ) :
    flatHopf 1 t = !₂[8 * cos t / hopfDen t, 8 * sin t / hopfDen t, 15 * cos t / hopfDen t] :=
  flatHopfCurve_one t

/-- The unit circle lies at the height `0`. -/
theorem flatHopf_zero_apply_two (t : ℝ) : flatHopf 0 t 2 = 0 := by
  rw [flatHopf_zero]
  rfl

/-- The height of a point of the tilted circle. -/
theorem flatHopf_one_apply_two (t : ℝ) : flatHopf 1 t 2 = 15 * cos t / hopfDen t := by
  rw [flatHopf_one]
  rfl

open Diagram

/-- The vertical projection of the unit circle. -/
theorem vertProj_flatHopf_zero (t : ℝ) : vertProj (flatHopf 0 t) = !₂[cos t, sin t] := by
  rw [flatHopf_zero]
  simp [vertProj]

/-- The vertical projection of the tilted circle. -/
theorem vertProj_flatHopf_one (t : ℝ) :
    vertProj (flatHopf 1 t) = !₂[8 * cos t / hopfDen t, 8 * sin t / hopfDen t] := by
  rw [flatHopf_one]
  simp [vertProj]

/-- The vertical projection of the velocity of the unit circle. -/
theorem vertProj_deriv_flatHopf_zero (t : ℝ) :
    vertProj (deriv (flatHopf 0) t) = !₂[-sin t, cos t] := by
  have h : deriv (flatHopf 0) t = !₂[-sin t, cos t, 0] := (hasDerivAt_flatHopfCurve_zero t).deriv
  rw [h]
  simp [vertProj]

/-- The vertical projection of the velocity of the tilted circle. -/
theorem vertProj_deriv_flatHopf_one (t : ℝ) :
    vertProj (deriv (flatHopf 1) t) =
      !₂[8 * (15 - 17 * sin t) / hopfDen t ^ 2, 136 * cos t / hopfDen t ^ 2] := by
  have h : deriv (flatHopf 1) t = !₂[8 * (15 - 17 * sin t) / hopfDen t ^ 2,
      136 * cos t / hopfDen t ^ 2, 15 * (15 - 17 * sin t) / hopfDen t ^ 2] :=
    (hasDerivAt_flatHopfCurve_one t).deriv
  rw [h]
  simp [vertProj]

/-- Where the horizontal projections of the two circles meet, the parameters have the sine
`3 / 5` and the same cosine. -/
theorem flatHopf_zero_one_double_point {s t : ℝ}
    (h : vertProj (flatHopf 0 s) = vertProj (flatHopf 1 t)) :
    sin s = 3 / 5 ∧ sin t = 3 / 5 ∧ cos s = cos t := by
  rw [vertProj_flatHopf_zero, vertProj_flatHopf_one] at h
  have h0 : cos s = 8 * cos t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : sin s = 8 * sin t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 1
  have hn : (8 / hopfDen t) ^ 2 = 1 := by
    rw [← flatHopfCurve_one_sq, ← h0, ← h1]
    linarith [sin_sq_add_cos_sq s]
  have hsin := sin_eq_of_hopfDen_eq hn
  have hd : hopfDen t = 8 := by
    unfold hopfDen
    rw [hsin]
    norm_num
  rw [hd] at h0 h1
  exact ⟨by rw [h1, hsin]; norm_num, hsin, by rw [h0]; ring⟩

/-- The double points of the horizontal projection of the flat Hopf link: they lie on different
circles, at parameters with the sine `3 / 5` and the same cosine. -/
theorem flatHopf_double_point {i j : Fin 2} {s t : ℝ}
    (h : vertProj (flatHopf i s) = vertProj (flatHopf j t)) (hne : ¬ SameParam i j s t) :
    i ≠ j ∧ sin s = 3 / 5 ∧ sin t = 3 / 5 ∧ cos s = cos t := by
  have key : ∀ i j : Fin 2, vertProj (flatHopf i s) = vertProj (flatHopf j t) →
      ¬ SameParam i j s t → i ≠ j ∧ sin s = 3 / 5 ∧ sin t = 3 / 5 ∧ cos s = cos t := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · intro h hne
      rw [vertProj_flatHopf_zero, vertProj_flatHopf_zero] at h
      have h0 : cos s = cos t := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : sin s = sin t := congrFun (congrArg WithLp.ofLp h) 1
      exact absurd ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩ hne
    · intro h _
      exact ⟨by decide, flatHopf_zero_one_double_point h⟩
    · intro h _
      obtain ⟨h1, h2, h3⟩ := flatHopf_zero_one_double_point h.symm
      exact ⟨by decide, h2, h1, h3.symm⟩
    · intro h hne
      rw [vertProj_flatHopf_one, vertProj_flatHopf_one] at h
      have h0 : 8 * cos s / hopfDen s = 8 * cos t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : 8 * sin s / hopfDen s = 8 * sin t / hopfDen t := congrFun (congrArg WithLp.ofLp h) 1
      obtain ⟨hc, hs⟩ := cos_sin_eq_of_flatHopfCurve_one h0 h1
      exact absurd ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs⟩ hne
  exact key i j h hne

/-- The horizontal velocities of the two circles at a parameter `t`: their determinant is
`-120 cos t / (17 - 15 sin t) ^ 2`. -/
theorem planeDet_deriv_flatHopf (t : ℝ) :
    planeDet (vertProj (deriv (flatHopf 0) t)) (vertProj (deriv (flatHopf 1) t)) =
      -(120 * cos t) / hopfDen t ^ 2 := by
  rw [vertProj_deriv_flatHopf_zero, vertProj_deriv_flatHopf_one]
  have hd := hopfDen_ne_zero t
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The vertical projections of the two circles of the flat Hopf link are immersed curves. -/
theorem vertProj_deriv_flatHopf_ne_zero (i : Fin 2) (t : ℝ) :
    vertProj (deriv (flatHopf i) t) ≠ 0 := by
  have hcs := sin_sq_add_cos_sq t
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [vertProj_deriv_flatHopf_zero]
    intro h
    have h0 : -sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
    nlinarith
  · rw [vertProj_deriv_flatHopf_one]
    intro h
    have hd := pow_ne_zero 2 (hopfDen_ne_zero t)
    have h0 : 8 * (15 - 17 * sin t) / hopfDen t ^ 2 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : 136 * cos t / hopfDen t ^ 2 = 0 := congrFun (congrArg WithLp.ofLp h) 1
    rw [div_eq_zero_iff] at h0 h1
    have h0' : 8 * (15 - 17 * sin t) = 0 := h0.resolve_right hd
    have h1' : 136 * cos t = 0 := h1.resolve_right hd
    nlinarith

/-- At a double point the horizontal velocities of the two circles are independent. -/
theorem planeDet_deriv_flatHopf_ne_zero {s t : ℝ} (hs : sin s = 3 / 5) (ht : sin t = 3 / 5)
    (hc : cos s = cos t) :
    planeDet (vertProj (deriv (flatHopf 0) s)) (vertProj (deriv (flatHopf 1) t)) ≠ 0 := by
  have e : vertProj (deriv (flatHopf 0) s) = vertProj (deriv (flatHopf 0) t) := by
    rw [vertProj_deriv_flatHopf_zero, vertProj_deriv_flatHopf_zero, hs, ht, hc]
  rw [e, planeDet_deriv_flatHopf]
  have hcs := sin_sq_add_cos_sq t
  rw [ht] at hcs
  have hc0 : cos t ≠ 0 := by
    intro h0
    rw [h0] at hcs
    norm_num at hcs
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (by norm_num) hc0))
    (pow_ne_zero 2 (hopfDen_ne_zero t))

/-- The plane diagram of the flat Hopf link: the unit circle and the curve
`t ↦ (8 cos t, 8 sin t) / (17 - 15 sin t)`, which cross at the points `(4/5, 3/5)` and
`(-4/5, 3/5)`; the second curve passes over the circle at the first point and under it at the
second. -/
def flatHopfDiagram : PlaneDiagram 2 :=
  PlaneDiagram.ofLink flatHopf vertProj_deriv_flatHopf_ne_zero
    (fun i j s t h hne => by
      obtain ⟨hij, hs, ht, hc⟩ := flatHopf_double_point h hne
      have key : ∀ i j : Fin 2, i ≠ j → LinearIndependent ℝ
          ![vertProj (deriv (flatHopf i) s), vertProj (deriv (flatHopf j) t)] := by
        refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
        · intro h0
          exact absurd rfl h0
        · intro _
          exact linearIndependent_of_planeDet_ne_zero (planeDet_deriv_flatHopf_ne_zero hs ht hc)
        · intro _
          refine linearIndependent_of_planeDet_ne_zero ?_
          rw [planeDet_swap]
          exact neg_ne_zero.2 (planeDet_deriv_flatHopf_ne_zero ht hs hc.symm)
        · intro h0
          exact absurd rfl h0
      exact key i j hij)
    (fun i j k s t u h h' => by
      by_contra hcon
      have h1 : ¬ SameParam i j s t := fun hc => hcon (Or.inl hc)
      have h2 : ¬ SameParam j k t u := fun hc => hcon (Or.inr (Or.inl hc))
      have h3 : ¬ SameParam i k s u := fun hc => hcon (Or.inr (Or.inr hc))
      have e1 := (flatHopf_double_point h h1).1
      have e2 := (flatHopf_double_point h' h2).1
      have e3 := (flatHopf_double_point (h.trans h') h3).1
      omega)

/-- The curves of the diagram of the flat Hopf link are the vertical projections of its components.
-/
theorem flatHopfDiagram_apply (i : Fin 2) (t : ℝ) :
    flatHopfDiagram i t = vertProj (flatHopf i t) := rfl

/-- The diagram of the flat Hopf link is its vertical projection. -/
theorem flatHopfDiagram_isProjectionOf : flatHopfDiagram.IsProjectionOf flatHopf :=
  PlaneDiagram.isProjectionOf_ofLink _ _ _ _

/-- At a parameter with sine `3 / 5` both curves of the diagram are at the point
`(cos t, 3 / 5)`. -/
theorem flatHopfDiagram_of_sin {t : ℝ} (h : sin t = 3 / 5) (i : Fin 2) :
    flatHopfDiagram i t = !₂[cos t, 3 / 5] := by
  have hd : hopfDen t = 8 := by
    unfold hopfDen
    rw [h]
    norm_num
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [flatHopfDiagram_apply, vertProj_flatHopf_zero, h]
  · rw [flatHopfDiagram_apply, vertProj_flatHopf_one, hd, h]
    congr 1
    ext k
    fin_cases k <;> simp

/-- The points of the diagram that are crossings are those at the parameters with sine
`3 / 5`. -/
theorem flatHopfDiagram_mem_crossings_iff (i : Fin 2) (u : ℝ) :
    flatHopfDiagram i u ∈ flatHopfDiagram.crossings ↔ sin u = 3 / 5 := by
  constructor
  · rintro ⟨i', j', s, t, h1, h2, hne⟩
    have hs := (flatHopf_double_point (h1.trans h2.symm) hne).2.1
    by_cases hsame : SameParam i i' u s
    · obtain ⟨-, k, hk⟩ := hsame
      have hu : u = s + k * (2 * π) := by linarith
      rw [hu, sin_add_int_mul_two_pi, hs]
    · exact (flatHopf_double_point h1.symm hsame).2.1
  · intro h
    exact ⟨0, 1, u, u, by rw [flatHopfDiagram_of_sin h, flatHopfDiagram_of_sin h],
      by rw [flatHopfDiagram_of_sin h, flatHopfDiagram_of_sin h],
      fun h' => absurd h'.1 (by decide)⟩

/-! ### The code of the diagram -/

/-- The parameter of the first crossing: the angle in `(0, π/2)` with sine `3 / 5` and cosine
`4 / 5`. -/
def hopfAlpha : ℝ := arcsin (3 / 5)

/-- The angle `hopfAlpha` has the sine `3 / 5`. -/
theorem sin_hopfAlpha : sin hopfAlpha = 3 / 5 :=
  sin_arcsin (by norm_num) (by norm_num)

/-- The angle `hopfAlpha` has the cosine `4 / 5`. -/
theorem cos_hopfAlpha : cos hopfAlpha = 4 / 5 := by
  unfold hopfAlpha
  rw [cos_arcsin]
  have h : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
  rw [h, sqrt_sq (by norm_num)]

/-- The angle `hopfAlpha` is positive. -/
theorem hopfAlpha_pos : 0 < hopfAlpha := arcsin_pos.2 (by norm_num)

/-- The angle `hopfAlpha` is smaller than a right angle. -/
theorem hopfAlpha_lt : hopfAlpha < π / 2 := arcsin_lt_pi_div_two.2 (by norm_num)

/-- The angle `π - hopfAlpha` has the sine `3 / 5`. -/
theorem sin_pi_sub_hopfAlpha : sin (π - hopfAlpha) = 3 / 5 := by
  rw [sin_pi_sub, sin_hopfAlpha]

/-- The angle `π - hopfAlpha` has the cosine `-4 / 5`. -/
theorem cos_pi_sub_hopfAlpha : cos (π - hopfAlpha) = -(4 / 5) := by
  rw [cos_pi_sub, cos_hopfAlpha]

/-- Between the two crossings, on the upper arc, the sine is larger than `3 / 5`. -/
theorem sin_gt_of_mem_Ioo {u : ℝ} (h1 : hopfAlpha < u) (h2 : u < π - hopfAlpha) :
    3 / 5 < sin u := by
  have ha := hopfAlpha_pos
  rw [← sin_hopfAlpha]
  rcases le_or_gt u (π / 2) with hu | hu
  · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hu h1
  · rw [← sin_pi_sub u]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Between the two crossings, on the lower arc, the sine is smaller than `3 / 5`. -/
theorem sin_lt_of_mem_Ioo {u : ℝ} (h1 : π - hopfAlpha < u) (h2 : u < 2 * π + hopfAlpha) :
    sin u < 3 / 5 := by
  have ha := hopfAlpha_pos
  have hb := hopfAlpha_lt
  rw [← sin_hopfAlpha]
  rcases le_or_gt u π with hu | hu
  · rw [← sin_pi_sub u]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · rcases lt_or_ge u (2 * π) with hv | hv
    · have h3 : sin u < 0 := by
        rw [← sin_sub_two_pi]
        exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      linarith [sin_hopfAlpha]
    · rw [← sin_sub_two_pi u]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- The component of the flat Hopf link on which a dart of the code sits: at the first crossing
the strand through the darts `0` and `2` is the unit circle, at the second crossing it is the
other curve. -/
def flatHopfComp (d : Fin 2 × ZMod 4) : Fin 2 :=
  if (d.1 = 0 ↔ (d.2 = 0 ∨ d.2 = 2)) then 0 else 1

/-- The parameter at which a dart of the code sits: the angle with sine `3 / 5` and cosine `4 / 5`
for the first crossing, and with cosine `-4 / 5` for the second. -/
def flatHopfPar (d : Fin 2 × ZMod 4) : ℝ := if d.1 = 0 then hopfAlpha else π - hopfAlpha

/-- The darts of the first crossing sit at the angle `hopfAlpha`. -/
theorem flatHopfPar_zero (i : ZMod 4) : flatHopfPar (0, i) = hopfAlpha := if_pos rfl

/-- The darts of the second crossing sit at the angle `π - hopfAlpha`. -/
theorem flatHopfPar_one (i : ZMod 4) : flatHopfPar (1, i) = π - hopfAlpha :=
  if_neg (show ¬ ((1 : Fin 2) = 0) by decide)

/-- Every dart sits at an angle with the sine `3 / 5`. -/
theorem sin_flatHopfPar (d : Fin 2 × ZMod 4) : sin (flatHopfPar d) = 3 / 5 := by
  unfold flatHopfPar
  split_ifs
  · exact sin_hopfAlpha
  · exact sin_pi_sub_hopfAlpha

/-- The dart `0` of the first crossing sits on the unit circle. -/
theorem flatHopfComp_zero_zero : flatHopfComp (0, 0) = 0 := by decide

/-- The dart `1` of the first crossing sits on the tilted circle. -/
theorem flatHopfComp_zero_one : flatHopfComp (0, 1) = 1 := by decide

/-- The dart `0` of the second crossing sits on the tilted circle. -/
theorem flatHopfComp_one_zero : flatHopfComp (1, 0) = 1 := by decide

/-- The dart `1` of the second crossing sits on the unit circle. -/
theorem flatHopfComp_one_one : flatHopfComp (1, 1) = 0 := by decide

/-- The denominator of the tilted circle at the angle `hopfAlpha` is `8`. -/
theorem hopfDen_hopfAlpha : hopfDen hopfAlpha = 8 := by
  unfold hopfDen
  rw [sin_hopfAlpha]
  norm_num

/-- The denominator of the tilted circle at the angle `π - hopfAlpha` is `8`. -/
theorem hopfDen_pi_sub_hopfAlpha : hopfDen (π - hopfAlpha) = 8 := by
  unfold hopfDen
  rw [sin_pi_sub_hopfAlpha]
  norm_num

/-- The velocity of a curve of the diagram of the flat Hopf link is the vertical projection of the
velocity of the component. -/
theorem deriv_flatHopfDiagram (i : Fin 2) (t : ℝ) :
    deriv (flatHopfDiagram i) t = vertProj (deriv (flatHopf i) t) :=
  deriv_vertProj_comp ((flatHopf.contDiff i).differentiable (by simp) t)

/-- A parameter on the unit circle and a parameter on the tilted circle are not the same point of
a component. -/
theorem not_sameParam_zero_one (s t : ℝ) : ¬ SameParam (0 : Fin 2) 1 s t :=
  fun h => absurd h.1 (by decide)

/-- A parameter on the tilted circle and a parameter on the unit circle are not the same point of
a component. -/
theorem not_sameParam_one_zero (s t : ℝ) : ¬ SameParam (1 : Fin 2) 0 s t :=
  fun h => absurd h.1 (by decide)

/-- The directions of the darts of the standard code of the Hopf link on the flat Hopf link: the
strands leave the first crossing at the darts `1` and `2`, and the second crossing at the darts
`3` and `0`. -/
def flatHopfOut (d : Fin 2 × ZMod 4) : Bool :=
  decide (d.2 = (if d.1 = 0 then 1 else 3) ∨ d.2 = (if d.1 = 0 then 1 else 3) + 1)

/-- The orientation of the standard code of the Hopf link in which the code is read off the flat
Hopf link.  Both crossings are positive. -/
def flatHopfOrientation : LinkPoly.HomflyExample.hopf.Orientation :=
  ⟨flatHopfOut, by decide, by decide, fun i => i.elim0⟩

/-- The standard code of the Hopf link, with the orientation for which both crossings are
positive, is read off the diagram of the flat Hopf link. -/
theorem isMarking_hopf :
    LinkPoly.HomflyExample.hopf.IsMarking flatHopfOrientation flatHopfDiagram flatHopfComp
      flatHopfPar := by
  have hsa := sin_hopfAlpha
  have hca := cos_hopfAlpha
  have hsb := sin_pi_sub_hopfAlpha
  have hcb := cos_pi_sub_hopfAlpha
  have c1 : ∀ d : Fin 2 × ZMod 4, flatHopfComp (d.1, d.2 + 2) = flatHopfComp d := by decide
  have c2 : ∀ c : Fin 2,
      flatHopfDiagram (flatHopfComp (c, 0)) (flatHopfPar (c, 0)) =
        flatHopfDiagram (flatHopfComp (c, 1)) (flatHopfPar (c, 1)) ∧
      ¬ SameParam (flatHopfComp (c, 0)) (flatHopfComp (c, 1)) (flatHopfPar (c, 0))
        (flatHopfPar (c, 1)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [flatHopfComp_zero_zero, flatHopfComp_zero_one, flatHopfPar_zero, flatHopfPar_zero,
        flatHopfDiagram_of_sin hsa, flatHopfDiagram_of_sin hsa]
      exact ⟨rfl, not_sameParam_zero_one _ _⟩
    · rw [flatHopfComp_one_zero, flatHopfComp_one_one, flatHopfPar_one, flatHopfPar_one,
        flatHopfDiagram_of_sin hsb, flatHopfDiagram_of_sin hsb]
      exact ⟨rfl, not_sameParam_one_zero _ _⟩
  have c3 : ∀ c : Fin 2, flatHopfDiagram.IsOver (flatHopfComp (c, 1)) (flatHopfPar (c, 1)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [flatHopfComp_zero_one, flatHopfPar_zero]
      refine ⟨0, hopfAlpha, ?_, not_sameParam_one_zero _ _, ?_⟩
      · rw [← flatHopfDiagram_apply, ← flatHopfDiagram_apply, flatHopfDiagram_of_sin hsa,
          flatHopfDiagram_of_sin hsa]
      · rw [flatHopf_zero_apply_two, flatHopf_one_apply_two, hopfDen_hopfAlpha, hca]
        norm_num
    · rw [flatHopfComp_one_one, flatHopfPar_one]
      refine ⟨1, π - hopfAlpha, ?_, not_sameParam_zero_one _ _, ?_⟩
      · rw [← flatHopfDiagram_apply, ← flatHopfDiagram_apply, flatHopfDiagram_of_sin hsb,
          flatHopfDiagram_of_sin hsb]
      · rw [flatHopf_zero_apply_two, flatHopf_one_apply_two, hopfDen_pi_sub_hopfAlpha, hcb]
        norm_num
  have c3' : ∀ c : Fin 2, LinkPoly.HomflyExample.hopf.oddOver c = true := fun _ => rfl
  have c4 : ∀ c : Fin 2, ¬ (0 < planeDet
      (deriv (flatHopfDiagram (flatHopfComp (c, 0))) (flatHopfPar (c, 0)))
      (deriv (flatHopfDiagram (flatHopfComp (c, 1))) (flatHopfPar (c, 1)))) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [flatHopfComp_zero_zero, flatHopfComp_zero_one, flatHopfPar_zero, flatHopfPar_zero,
        deriv_flatHopfDiagram, deriv_flatHopfDiagram, planeDet_deriv_flatHopf, hopfDen_hopfAlpha,
        hca]
      norm_num
    · rw [flatHopfComp_one_zero, flatHopfComp_one_one, flatHopfPar_one, flatHopfPar_one,
        deriv_flatHopfDiagram, deriv_flatHopfDiagram, planeDet_swap, planeDet_deriv_flatHopf,
        hopfDen_pi_sub_hopfAlpha, hcb]
      norm_num
  have c4' : ∀ c : Fin 2, ¬ (flatHopfOut (c, 0) = flatHopfOut (c, 1)) := by decide
  have c5 : Set.BijOn (fun c : Fin 2 => flatHopfDiagram (flatHopfComp (c, 0)) (flatHopfPar (c, 0)))
      Set.univ flatHopfDiagram.crossings := by
    refine ⟨fun c _ => (flatHopfDiagram_mem_crossings_iff _ _).2 (sin_flatHopfPar _), ?_, ?_⟩
    · have key : ∀ c c' : Fin 2,
          flatHopfDiagram (flatHopfComp (c, 0)) (flatHopfPar (c, 0)) =
            flatHopfDiagram (flatHopfComp (c', 0)) (flatHopfPar (c', 0)) → c = c' := by
        refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, ?_⟩,
          Fin.forall_fin_two.2 ⟨?_, fun _ => rfl⟩⟩
        · rw [flatHopfPar_zero, flatHopfPar_one, flatHopfDiagram_of_sin hsa,
            flatHopfDiagram_of_sin hsb, hca, hcb]
          intro h
          have h0 : (4 / 5 : ℝ) = -(4 / 5) := congrFun (congrArg WithLp.ofLp h) 0
          norm_num at h0
        · rw [flatHopfPar_zero, flatHopfPar_one, flatHopfDiagram_of_sin hsa,
            flatHopfDiagram_of_sin hsb, hca, hcb]
          intro h
          have h0 : (-(4 / 5) : ℝ) = 4 / 5 := congrFun (congrArg WithLp.ofLp h) 0
          norm_num at h0
      exact fun c _ c' _ h => key c c' h
    · rintro p ⟨i, j, s, t, h1, h2, hne⟩
      have hs := (flatHopf_double_point (h1.trans h2.symm) hne).2.1
      have hp : p = !₂[cos s, 3 / 5] := by rw [← h1, flatHopfDiagram_of_sin hs]
      have hcs := sin_sq_add_cos_sq s
      rw [hs] at hcs
      have hfac : (cos s - 4 / 5) * (cos s + 4 / 5) = 0 := by nlinarith
      rcases mul_eq_zero.1 hfac with h | h
      · refine ⟨0, Set.mem_univ _, ?_⟩
        show flatHopfDiagram (flatHopfComp (0, 0)) (flatHopfPar (0, 0)) = p
        rw [flatHopfPar_zero, flatHopfDiagram_of_sin hsa, hp, hca]
        have : cos s = 4 / 5 := by linarith
        rw [this]
      · refine ⟨1, Set.mem_univ _, ?_⟩
        show flatHopfDiagram (flatHopfComp (1, 0)) (flatHopfPar (1, 0)) = p
        rw [flatHopfPar_one, flatHopfDiagram_of_sin hsb, hp, hcb]
        have : cos s = -(4 / 5) := by linarith
        rw [this]
  have c6 : ∀ d : Fin 2 × ZMod 4, flatHopfOut d = true → ∃ δ > 0,
      SameParam (flatHopfComp (Example.hopfEdge d)) (flatHopfComp d)
        (flatHopfPar (Example.hopfEdge d)) (flatHopfPar d + δ) ∧
      ∀ θ ∈ Set.Ioo 0 δ, flatHopfDiagram (flatHopfComp d) (flatHopfPar d + θ) ∉
        flatHopfDiagram.crossings := by
    have key : ∀ d : Fin 2 × ZMod 4, flatHopfOut d = true →
        flatHopfComp (Example.hopfEdge d) = flatHopfComp d ∧
          (Example.hopfEdge d).1 = 1 - d.1 := by decide
    have ha := hopfAlpha_pos
    have hb := hopfAlpha_lt
    rintro ⟨c, i⟩ hd
    obtain ⟨k1, k2⟩ := key (c, i) hd
    have hc : ∀ c : Fin 2, (Example.hopfEdge (c, i)).1 = 1 - c →
        ∃ δ > 0, (∃ k : ℤ, flatHopfPar (Example.hopfEdge (c, i)) - (flatHopfPar (c, i) + δ) =
          k * (2 * π)) ∧ ∀ θ ∈ Set.Ioo 0 δ, sin (flatHopfPar (c, i) + θ) ≠ 3 / 5 := by
      refine Fin.forall_fin_two.2 ⟨fun h1 => ?_, fun h1 => ?_⟩
      · refine ⟨π - 2 * hopfAlpha, by linarith, ⟨0, ?_⟩, fun θ hθ => ?_⟩
        · have e : flatHopfPar (Example.hopfEdge (0, i)) = π - hopfAlpha := by
            unfold flatHopfPar
            rw [h1]
            exact if_neg (by decide)
          rw [e, flatHopfPar_zero]
          push_cast
          ring
        · rw [flatHopfPar_zero]
          exact (sin_gt_of_mem_Ioo (by linarith [hθ.1]) (by linarith [hθ.2])).ne'
      · refine ⟨π + 2 * hopfAlpha, by linarith, ⟨-1, ?_⟩, fun θ hθ => ?_⟩
        · have e : flatHopfPar (Example.hopfEdge (1, i)) = hopfAlpha := by
            unfold flatHopfPar
            rw [h1]
            exact if_pos (by decide)
          rw [e, flatHopfPar_one]
          push_cast
          ring
        · rw [flatHopfPar_one]
          exact (sin_lt_of_mem_Ioo (by linarith [hθ.1]) (by linarith [hθ.2])).ne
    obtain ⟨δ, hδ, hk, hno⟩ := hc c k2
    exact ⟨δ, hδ, ⟨k1, hk⟩, fun θ hθ hmem =>
      hno θ hθ ((flatHopfDiagram_mem_crossings_iff _ _).1 hmem)⟩
  have c7 : LinkPoly.HomflyExample.hopf.loops =
      Nat.card {i : Fin 2 // ∀ t, flatHopfDiagram i t ∉ flatHopfDiagram.crossings} := by
    have he : IsEmpty {i : Fin 2 // ∀ t, flatHopfDiagram i t ∉ flatHopfDiagram.crossings} :=
      ⟨fun x => x.2 hopfAlpha ((flatHopfDiagram_mem_crossings_iff _ _).2 hsa)⟩
    rw [Nat.card_of_isEmpty]
    rfl
  exact ⟨fun d => ⟨c1 d, rfl⟩, c2, fun c => iff_of_true (c3' c) (c3 c),
    fun c => iff_of_false (c4' c) (c4 c), c5, c6, c7⟩

/-! ### The flat Hopf link in the 3-sphere -/

/-- The time of the isotopy `Kirby.hopfFamily` at which the moving curve is
`t ↦ (8 e^{it}, 15 e^{it}) / 17`. -/
def flatHopfTime : ℝ := (arccos (8 / 17) - π / 4) / (π / 4)

/-- At the time `flatHopfTime` the angle of the isotopy is `arccos (8 / 17)`. -/
theorem hopfAngle_flatHopfTime : hopfAngle flatHopfTime = arccos (8 / 17) := by
  have hpi := pi_pos
  unfold hopfAngle flatHopfTime
  field_simp
  ring

/-- At the time `flatHopfTime` the angle of the isotopy has the cosine `8 / 17`. -/
theorem cos_hopfAngle_flatHopfTime : cos (hopfAngle flatHopfTime) = 8 / 17 := by
  rw [hopfAngle_flatHopfTime]
  exact cos_arccos (by norm_num) (by norm_num)

/-- At the time `flatHopfTime` the angle of the isotopy has the sine `15 / 17`. -/
theorem sin_hopfAngle_flatHopfTime : sin (hopfAngle flatHopfTime) = 15 / 17 := by
  rw [hopfAngle_flatHopfTime, sin_arccos]
  have h : (1 : ℝ) - (8 / 17) ^ 2 = (15 / 17) ^ 2 := by norm_num
  rw [h, sqrt_sq (by norm_num)]

/-- The time `flatHopfTime` lies in the unit interval. -/
theorem flatHopfTime_mem : flatHopfTime ∈ Set.Icc (0 : ℝ) 1 := by
  have hpi := pi_pos
  have h1 : π / 4 ≤ arccos (8 / 17) := by
    have h2 : arccos (cos (π / 4)) = π / 4 := arccos_cos (by linarith) (by linarith)
    rw [← h2]
    refine arccos_le_arccos ?_
    rw [cos_pi_div_four]
    have h3 : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact sqrt_le_sqrt (by norm_num)
    linarith
  have h2 : arccos (8 / 17) ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
  unfold flatHopfTime
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]
    linarith

/-- The flat Hopf link of `ℝ³`, seen in the 3-sphere: its first circle is the great circle
`t ↦ (e^{it}, 0)`. -/
theorem coe_toSphere_flatHopf_zero (t : ℝ) :
    ((flatHopf.toSphere 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = Knot.torusPoint 1 0 t t := by
  have hn : ‖flatHopf 0 t‖ = 1 := by
    have h2 : ‖flatHopf 0 t‖ ^ 2 = 1 := by
      rw [Knot.norm_sq_eq_sum_three, flatHopf_zero]
      simp
    have h0 : (0 : ℝ) ≤ ‖flatHopf 0 t‖ := norm_nonneg _
    nlinarith
  rw [Knot.Link.toSphere_apply, Knot.stereoInv_of_norm_eq_one hn, Knot.euclidean_four_ext_iff,
    flatHopf_zero]
  simp

/-- The flat Hopf link of `ℝ³`, seen in the 3-sphere: its second circle is the curve
`t ↦ (8 e^{it}, 15 e^{it}) / 17`. -/
theorem coe_toSphere_flatHopf_one (t : ℝ) :
    ((flatHopf.toSphere 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = Knot.torusPoint (8 / 17) (15 / 17) t t := by
  have hd := hopfDen_ne_zero t
  have h1 : flatHopf 1 t = Knot.stereoProj (Knot.torusPoint (8 / 17) (15 / 17) t t) := by
    have h17 : (1 : ℝ) - 15 / 17 * sin t = hopfDen t / 17 := by
      unfold hopfDen
      ring
    rw [flatHopf_one]
    unfold Knot.stereoProj
    rw [Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one, Knot.torusPoint.apply_two,
      Knot.torusPoint.apply_three, h17]
    ext k
    fin_cases k <;> simp <;> field_simp
  have hmem : ‖Knot.torusPoint (8 / 17) (15 / 17) t t‖ = 1 := by
    have := Knot.torusPoint.mem_sphere (r₁ := 8 / 17) (r₂ := 15 / 17) t t (by norm_num)
    simpa using this
  have h3 : Knot.torusPoint (8 / 17) (15 / 17) t t 3 ≠ 1 := by
    rw [Knot.torusPoint.apply_three]
    intro h
    nlinarith [sin_le_one t]
  rw [Knot.Link.toSphere_apply, h1, Knot.stereoInv_stereoProj hmem h3]

/-- The part of the isotopy `Kirby.hopfFamily` from the complex Hopf link, at the time `0`, back to
the curve `t ↦ (8 e^{it}, 15 e^{it}) / 17`, at the time `1`. -/
def flatHopfFamily (v : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  hopfFamily (1 - (1 - flatHopfTime) * v) i t

/-- The reparametrized isotopy is smooth in the time and the parameter together. -/
theorem contDiff_flatHopfFamily (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => flatHopfFamily p.1 i p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 : ℝ) - (1 - flatHopfTime) * p.1, p.2) := by
    fun_prop
  have e : (fun p : ℝ × ℝ => flatHopfFamily p.1 i p.2) =
      (fun q : ℝ × ℝ => hopfFamily q.1 i q.2) ∘
        fun p : ℝ × ℝ => ((1 : ℝ) - (1 - flatHopfTime) * p.1, p.2) := by
    funext p
    rfl
  rw [e]
  exact (contDiff_hopfFamily i).comp h

/-- The reparametrized times stay in the unit interval. -/
theorem flatHopfFamily_time_mem {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    1 - (1 - flatHopfTime) * v ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem := flatHopfTime_mem
  constructor
  · nlinarith [hv.1, hv.2, hmem.1, hmem.2]
  · nlinarith [hv.1, hv.2, hmem.1, hmem.2]

/-- The complex Hopf link of the 3-sphere is isotopic to the flat Hopf link of `ℝ³`: the circle
`t ↦ (0, e^{it})` moves to the curve `t ↦ (8 e^{it}, 15 e^{it}) / 17` through the curves
`t ↦ (cos s · e^{it}, sin s · e^{it})`, in the complement of the great circle. -/
theorem isotopic_complexHopf_flatHopf : complexHopf.IsotopicB flatHopf.toSphere := by
  refine Knot.Link.isotopic_of_sphereCurveFamily _ _ flatHopfFamily contDiff_flatHopfFamily
    (fun v _ i t => Knot.torusPoint.mem_sphere t t (hopfRadius_sq _ i)) (fun v _ i t => ?_)
    (fun v hv i t => Knot.torusPoint.deriv_ne_zero (hasDerivAt_id t) (hasDerivAt_id t)
      (hopfRadius_ne_zero (flatHopfFamily_time_mem hv) i))
    (fun v hv => hopfFamily_injective (flatHopfFamily_time_mem hv)) ?_ ?_
  · have h := Knot.torusPoint.add_int_mul_two_pi
      (hopfRadiusFst (1 - (1 - flatHopfTime) * v) i) (hopfRadiusSnd (1 - (1 - flatHopfTime) * v) i)
      t t 1 1
    simp only [Int.cast_one, one_mul] at h
    exact h
  · have h1 : (1 : ℝ) - (1 - flatHopfTime) * 0 = 1 := by ring
    unfold flatHopfFamily
    rw [h1]
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · rw [coe_complexHopf_zero]
      unfold hopfFamily
      rw [hopfRadiusFst_zero, hopfRadiusSnd_zero, Knot.euclidean_four_ext_iff]
      simp
    · rw [coe_complexHopf_one]
      unfold hopfFamily
      have hang : hopfAngle 1 = π / 2 := by
        unfold hopfAngle
        ring
      rw [hopfRadiusFst_one, hopfRadiusSnd_one, hang, cos_pi_div_two, sin_pi_div_two,
        Knot.euclidean_four_ext_iff]
      simp
  · have h1 : (1 : ℝ) - (1 - flatHopfTime) * 1 = flatHopfTime := by ring
    unfold flatHopfFamily
    rw [h1]
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · rw [coe_toSphere_flatHopf_zero]
      unfold hopfFamily
      rw [hopfRadiusFst_zero, hopfRadiusSnd_zero]
    · rw [coe_toSphere_flatHopf_one]
      unfold hopfFamily
      rw [hopfRadiusFst_one, hopfRadiusSnd_one, cos_hopfAngle_flatHopfTime,
        sin_hopfAngle_flatHopfTime]

/-! ### The labelling of the components of the code -/

/-- The labelling of the components of the standard code of the Hopf link by the components of
the flat Hopf link: the component of the code through the dart `0` of the first crossing draws
the unit circle, the component `0`, and the other one draws the tilted circle. -/
def hopfLabel (c : LinkPoly.HomflyExample.hopf.Component) : Fin 2 :=
  if c = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1

set_option maxRecDepth 100000 in
/-- The label of the component of the code through a dart is the component of the flat Hopf link
on which the dart sits. -/
theorem hopfLabel_componentOf : ∀ d : Fin 2 × ZMod 4,
    hopfLabel (LinkPoly.HomflyExample.hopf.componentOf d) = flatHopfComp d := by
  decide

set_option maxRecDepth 100000 in
/-- The labelling of the components of the standard code of the Hopf link is a bijection. -/
theorem hopfLabel_bijective : Function.Bijective hopfLabel := by
  decide

set_option maxRecDepth 100000 in
/-- In the standard code of the Hopf link with the orientation `flatHopfOrientation` the two
components have linking number `1`, and writhe `0`. -/
theorem linking_flatHopfOrientation : ∀ a b,
    LinkPoly.HomflyExample.hopf.linking flatHopfOrientation a b = if a = b then 0 else 1 := by
  decide

end Kirby
