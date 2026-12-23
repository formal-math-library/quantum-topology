/-
A knot in the plane `y = 0` whose first coordinate is a cosine is trivial.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SegmentIsotopy

/-!
# Knots in a plane with a cosine for first coordinate

A knot `t ↦ (cos (t - m) - c, 0, z t)` in the plane `y = 0` is isotopic to the unknot: the
segment from it to the round circle `t ↦ (cos (t - m), sin (t - m), 0)` consists of the curves
`t ↦ (cos (t - m) - (1 - a) c, a sin (t - m), (1 - a) z t)`, whose projections to the plane
`z = 0` are ellipses for `0 < a ≤ 1`, so that all of them are knots.

## Main results

* `Knot.OneBridge.isotopic_unknot_of_planar`: such a knot is isotopic to `Knot.unknot`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace OneBridge

/-- The round circle of the plane `z = 0` with its parameter shifted by `m`:
`t ↦ (cos (t - m), sin (t - m), 0)`. -/
noncomputable def shiftedUnknot (m : ℝ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  unknot.reparam (fun _ t => t - m) (fun _ => contDiff_id.sub contDiff_const)
    (fun _ t => by
      have hd : HasDerivAt (fun t : ℝ => t - m) 1 t := (hasDerivAt_id t).sub_const m
      rw [hd.deriv]
      exact one_pos)
    (fun _ t => by ring)

theorem shiftedUnknot_apply (m : ℝ) (i : Fin 1) (t : ℝ) :
    shiftedUnknot m i t = unknotCurve (t - m) := rfl

/-- The round circle with shifted parameter is isotopic to the unknot. -/
theorem shiftedUnknot_isotopic (m : ℝ) : (shiftedUnknot m).IsotopicB unknot :=
  (Link.isotopic_reparam unknot _ _ _ _).symm

/-- The velocity of the round circle with shifted parameter. -/
theorem hasDerivAt_shiftedUnknot (m : ℝ) (i : Fin 1) (t : ℝ) :
    HasDerivAt (shiftedUnknot m i)
      (!₂[-Real.sin (t - m), Real.cos (t - m), 0] : EuclideanSpace ℝ (Fin 3)) t := by
  have h2 : HasDerivAt (fun s : ℝ => s - m) 1 t := (hasDerivAt_id' t).sub_const m
  have h := (hasDerivAt_unknotCurve (t - m)).scomp t h2
  rw [one_smul] at h
  exact h

/-- A knot in the plane `y = 0` whose first coordinate is `t ↦ cos (t - m) - c` is isotopic to
the unknot. -/
theorem isotopic_unknot_of_planar
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m c : ℝ)
    (hx : ∀ t, K 0 t 0 = Real.cos (t - m) - c) (hy : ∀ t, K 0 t 1 = 0) :
    K.IsotopicB unknot := by
  refine Link.IsotopicB.trans (Link.isotopic_of_segment K (shiftedUnknot m) ?_ ?_)
    (shiftedUnknot_isotopic m)
  · intro a _ i t h
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hK : DifferentiableAt ℝ (K 0) t := (K.contDiff 0).differentiable (by simp) t
    have hx' : deriv (K 0) t 0 = -Real.sin (t - m) := by
      rw [deriv_euclidean_apply hK]
      have hd : HasDerivAt (fun s => K 0 s 0) (-Real.sin (t - m)) t := by
        have h2 : HasDerivAt (fun s : ℝ => s - m) 1 t := (hasDerivAt_id' t).sub_const m
        have h1 : HasDerivAt (fun s : ℝ => Real.cos (s - m) - c) (-Real.sin (t - m) * 1) t :=
          h2.cos.sub_const c
        rw [mul_one] at h1
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hx)
      exact hd.deriv
    have hy' : deriv (K 0) t 1 = 0 := by
      rw [deriv_euclidean_apply hK]
      have hd : HasDerivAt (fun s => K 0 s 1) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hy)
      exact hd.deriv
    rw [(hasDerivAt_shiftedUnknot m 0 t).deriv] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp [hx', hy'] at h0 h1
    have hsin : Real.sin (t - m) = 0 := by linarith
    rcases h1 with ha | hcos
    · rw [ha] at h
      simp at h
      exact K.deriv_ne_zero 0 t h
    · have := Real.sin_sq_add_cos_sq (t - m)
      rw [hsin, hcos] at this
      norm_num at this
  · intro a _ i j s t h
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    refine ⟨rfl, ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp [shiftedUnknot_apply, unknotCurve, hx, hy] at h0 h1
    have hcos : Real.cos (s - m) = Real.cos (t - m) := by linarith
    rcases h1 with hsin | ha
    · obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin
      exact ⟨k, by linarith⟩
    · rw [ha] at h
      simp at h
      exact (K.injective h).2

end OneBridge

end Knot
