/-
The lifted figure-eight curves as links, as a singular knot, and along a path of heights.
-/
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SingularLink

/-!
# Paths of lifted figure-eight curves

The curve `t ↦ (sin t, sin t cos t, u cos t)` is a knot for `u ≠ 0` and a singular knot with one
double point for `u = 0`.  When the height `u` passes through `0` with velocity `1`, the two
branches at the double point move through each other.
-/

namespace Knot

open scoped Manifold ContDiff

/-- The plane figure-eight curve is a singular knot with one double point. -/
theorem exists_singularLink_lemniscate :
    ∃ K : SingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1,
      K.toFun = fun _ => lemniscateFamily 0 := by
  let K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1 :=
    .ofContDiff (fun _ => lemniscateCurve) lemniscateBranch
      (fun _ => contDiff_lemniscateCurve) (fun _ => deriv_lemniscateCurve_ne_zero)
      lemniscateCurve_eq_iff_branch lemniscateBranch_injective lemniscateCurve_transversal
  exact ⟨K.1, by rw [lemniscateFamily_zero]; rfl⟩

/-- The figure-eight curve lifted to a height other than `0` is a knot. -/
theorem exists_link_lemniscate {u : ℝ} (hu : u ≠ 0) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toFun = fun _ => lemniscateFamily u :=
  ⟨Link.ofContDiff (fun _ => lemniscateFamily u) (fun _ => contDiff_lemniscateFamily _)
    (fun _ => periodic_lemniscateFamily _) (fun _ => deriv_lemniscateFamily_ne_zero _)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, lemniscateFamily_injective hu h⟩), rfl⟩

/-- When the height of a lifted figure-eight curve passes through `0` with velocity `1`, the two
branches at the double point move through each other. -/
theorem linearIndependent_velocity_lemniscateFamily {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    (hφ : HasDerivAt φ 1 0) {s t : ℝ} (hst : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h : lemniscateFamily (φ 0) s = lemniscateFamily (φ 0) t) :
    LinearIndependent ℝ ![velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (lemniscateFamily (φ 0)) s,
      velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (lemniscateFamily (φ 0)) t,
      velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun u => lemniscateFamily (φ u) s) 0 -
        velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun u => lemniscateFamily (φ u) t) 0] := by
  have hd (r : ℝ) : deriv (fun u => lemniscateFamily (φ u) r) 0 = !₂[0, 0, Real.cos r] := by
    have h1 := (hasDerivAt_lemniscateFamily_param (φ 0) r).scomp (0 : ℝ) hφ
    rw [one_smul] at h1
    exact h1.deriv
  simp only [velocity_eq_deriv, hd, (hasDerivAt_lemniscateFamily _ _).deriv, h0]
  obtain ⟨-, h1⟩ := (lemniscateFamily_eq_iff.1 h).resolve_left hst
  apply linearIndependent_three
  intro x y z hxyz
  have e0 := hxyz 0
  have e1 := hxyz 1
  have e2 := hxyz 2
  rcases h1 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
  · simp [cos_eq_of_sub_eq_int_mul hs, cos_eq_of_sub_eq_int_mul ht,
      sin_eq_of_sub_eq_int_mul hs, sin_eq_of_sub_eq_int_mul ht] at e0 e1 e2
    exact ⟨by linarith, by linarith, by grind⟩

end Knot
