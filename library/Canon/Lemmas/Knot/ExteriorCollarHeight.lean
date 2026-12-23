/-
The collar coordinate of the exterior of a tube of a link in the 3-sphere is of class C¹.
-/
import Canon.Lemmas.Knot.ExteriorChart
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.SphereBall

/-!
# The collar coordinate of a link exterior

In the stereographic chart `Knot.Tube.flatChart T`, the collar coordinate of the collar
`Knot.Tube.collarMap T` of the boundary tori is the function `2 * (‖w‖ - 1)` of the disc
coordinate `w` of the tube.  By the inverse function theorem it is of class `C¹` on the open
collar.

## Main definitions

* `Knot.Tube.collarHeight T`: the collar coordinate, as a function on `ℝ³`.

## Main results

* `Knot.Tube.collarHeight_collarMap`: its value at the point of the collar with coordinate `s`
  is `s`.
* `Knot.Tube.contDiffOn_collarHeight`: it is of class `C¹` on the open collar.
-/

open scoped Manifold EuclideanSpace ContDiff Topology

namespace Knot.Tube

variable {n : ℕ} [NeZero n]
  {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

open Classical in
/-- The collar coordinate as a function on `ℝ³`: at the image in the chart of the point
`T i (t, w)` it is `2 * (‖w‖ - 1)`, and it is `0` off the image of the tube. -/
noncomputable def collarHeight (T : Tube K) (x : Fin 3 → ℝ) : ℝ :=
  if h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 =
      (stereographic' 3 (T 0 (0, 0))).symm ((EuclideanSpace.equiv (Fin 3) ℝ).symm x)
  then 2 * (‖(Classical.choose h).2.2‖ - 1) else 0

/-- The collar coordinate at `x` is `2 * (‖w‖ - 1)` for every point `(t, w)` of the tube over
the point of the sphere whose image in the chart is `x`. -/
theorem collarHeight_eq (T : Tube K) {x : Fin 3 → ℝ} {i : Fin n} {q : ℝ × ℂ}
    (hq : T i q =
      (stereographic' 3 (T 0 (0, 0))).symm ((EuclideanSpace.equiv (Fin 3) ℝ).symm x)) :
    T.collarHeight x = 2 * (‖q.2‖ - 1) := by
  have h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 =
      (stereographic' 3 (T 0 (0, 0))).symm ((EuclideanSpace.equiv (Fin 3) ℝ).symm x) :=
    ⟨(i, q), hq⟩
  have h2 : (Classical.choose h).2.2 = q.2 :=
    (T.injective (i := (Classical.choose h).1) (j := i) (s := (Classical.choose h).2.1) (t := q.1)
      ((Classical.choose_spec h).trans hq.symm)).2.1
  rw [collarHeight, dif_pos h, h2]

/-- Off the pole, the inverse of the stereographic projection recovers a point of the sphere
from its image in the chart. -/
theorem symm_flatChart (T : Tube K) {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ ({T 0 (0, 0)}ᶜ : Set _)) :
    (stereographic' 3 (T 0 (0, 0))).symm ((EuclideanSpace.equiv (Fin 3) ℝ).symm (T.flatChart y))
      = y := by
  rw [flatChart, ContinuousLinearEquiv.symm_apply_apply]
  exact (stereographic' 3 (T 0 (0, 0))).left_inv (by rw [stereographic'_source]; exact hy)

/-- The collar coordinate of the image in the chart of the point `T 0 (t, w)` of the tube, off
the core, is `2 * (‖w‖ - 1)`. -/
theorem collarHeight_flatChart (T : Tube K) {i : Fin n} {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    T.collarHeight (T.flatChart (T i q)) = 2 * (‖q.2‖ - 1) :=
  T.collarHeight_eq (T.symm_flatChart
    (T.circleMap_mem_compl_center (x := ((q.1 : AddCircle (2 * Real.pi)), q.2)) hq)).symm

/-- The collar coordinate of the point of the collar with coordinate `s` is `s`. -/
theorem collarHeight_collarMap (T : Tube K) (b : Fin n × AddCircle (2 * Real.pi) × Circle) (s : ℝ)
    (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : T.collarHeight (T.collarMap (b, s)) = s := by
  obtain ⟨i, θ, u⟩ := b
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    have hn := norm_collar_mul u (s := s) (by linarith [hs.1])
    have hq : ((t, ((1 + s / 2 : ℝ) : ℂ) * (u : ℂ)) : ℝ × ℂ).2 ≠ 0 := by
      rw [← norm_pos_iff, hn]
      linarith [hs.1]
    have h := T.collarHeight_flatChart (i := i) hq
    rw [hn] at h
    rw [show T.collarMap ((i, (t : AddCircle (2 * Real.pi)), u), s) =
      T.flatChart (T i (t, ((1 + s / 2 : ℝ) : ℂ) * (u : ℂ))) from rfl, h]
    ring

/-- The collar coordinate is smooth at the image in the chart of every point of the tube off the
core: there it is the function `2 * (‖w‖ - 1)` of the disc coordinate read through a smooth
local inverse of the parametrization of the tube and the inverse of the chart. -/
theorem contDiffAt_collarHeight (T : Tube K) {i : Fin n} {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ T.collarHeight (T.flatChart (T i q)) := by
  have hH : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => T.collarHeight (T.flatChart y)) (T i q) := by
    refine Manifold.contMDiffAt_of_comp_eventuallyEq (f' := fun z : ℝ × ℂ => 2 * (‖z.2‖ - 1))
      (by simp) ((T.contMDiff_self i) q) (T.mfderiv_self_bijective i q) ?_ ?_
    · refine ContDiffAt.contMDiffAt ?_
      exact contDiffAt_const.mul (((contDiffAt_norm ℝ hq).comp q contDiffAt_snd).sub
        contDiffAt_const)
    · have h0 : ∀ᶠ z : ℝ × ℂ in 𝓝 q, z.2 ≠ 0 :=
        (continuous_snd.continuousAt (x := q)).eventually_ne hq
      filter_upwards [h0] with z hz
      exact T.collarHeight_flatChart hz
  have hsymm : ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞
      (fun x : Fin 3 → ℝ =>
        (stereographic' 3 (T 0 (0, 0))).symm ((EuclideanSpace.equiv (Fin 3) ℝ).symm x))
      (T.flatChart (T i q)) := by
    have h1 := contMDiffOn_symm_of_mem_maximalAtlas
      (Manifold.stereographic'_mem_maximalAtlas (n := 3) (T 0 (0, 0)))
    rw [stereographic'_target] at h1
    exact (h1.contMDiffAt Filter.univ_mem).comp _
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.contMDiffAt
  have hcomp := hH.comp_of_eq hsymm (T.symm_flatChart
    (T.circleMap_mem_compl_center (x := ((q.1 : AddCircle (2 * Real.pi)), q.2)) hq))
  refine (contMDiffAt_iff_contDiffAt.1 hcomp).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro x
  show T.collarHeight x = T.collarHeight (T.flatChart
    ((stereographic' 3 (T 0 (0, 0))).symm ((EuclideanSpace.equiv (Fin 3) ℝ).symm x)))
  rw [flatChart, (stereographic' 3 (T 0 (0, 0))).right_inv
    (by rw [stereographic'_target]; exact Set.mem_univ _), ContinuousLinearEquiv.apply_symm_apply]

/-- The collar coordinate is of class `C¹` on the open collar. -/
theorem contDiffOn_collarHeight (T : Tube K) :
    ContDiffOn ℝ 1 T.collarHeight (T.collarMap '' (Set.univ ×ˢ Set.Ioo (-1) 1)) := by
  rintro _ ⟨⟨⟨i, θ, u⟩, s⟩, ⟨-, hs⟩, rfl⟩
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    have hq : ((t, ((1 + s / 2 : ℝ) : ℂ) * (u : ℂ)) : ℝ × ℂ).2 ≠ 0 := by
      rw [← norm_pos_iff, norm_collar_mul u (s := s) (by linarith [hs.1])]
      linarith [hs.1]
    exact ((T.contDiffAt_collarHeight hq).of_le (by simp)).contDiffWithinAt

end Knot.Tube
