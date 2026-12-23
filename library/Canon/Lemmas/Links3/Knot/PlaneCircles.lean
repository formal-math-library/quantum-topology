/-
Disjoint circles in a plane form a trivial link.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.UnitUnlink

/-!
# Circles in a plane

A link of `ℝ³` whose components are round circles in the plane `z = 0`, side by side or nested, is
isotopic to the standard trivial link.  During the isotopy the circles are at pairwise different
heights, so that they can be moved to any other disjoint circles of the plane.

## Main result

* `Knot.Link.isotopicB_unlink_of_planeCircles`
-/

open scoped Manifold ContDiff
open Real (cos sin sin_sq_add_cos_sq hasDerivAt_sin hasDerivAt_cos)

noncomputable section

namespace Knot.Link

variable {n : ℕ}

/-- A link whose components are round circles in the plane `z = 0`, with any centres and radii, is
isotopic to the standard trivial link. -/
theorem isotopicB_unlink_of_planeCircles
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (a b ρ : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hL : ∀ i t, L i t = !₂[a i + ρ i * cos t, b i + ρ i * sin t, 0]) :
    L.IsotopicB (unlink n) := by
  set R : ℝ → Fin n → ℝ := fun u i => (1 - u) * ρ i + u with hRdef
  have hR : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < R u i := fun u hu i => by
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp [hRdef]
    · have := mul_pos (sub_pos.2 hu1) (hρ i)
      simp only [hRdef]
      linarith [hu.1]
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    !₂[(1 - u) * a i + 3 * u * (i : ℕ) + R u i * cos t, (1 - u) * b i + R u i * sin t,
      u * (1 - u) * (i : ℕ)] with hΓdef
  have h0 : ∀ i t, Γ 0 i t = L i t := fun i t => by simp [hΓdef, hRdef, hL]
  have h1 : ∀ i t, Γ 1 i t = unlink n i t := fun i t => by
    rw [show unlink n i t = unlinkCurve i t from rfl, unlinkCurve_eq_xyCircle]
    simp [hΓdef, hRdef, xyCircle]
  refine isotopic_of_curveFamily L (unlink n) Γ (fun i => ?_) (fun u _ i t => ?_)
    (fun u hu i t => ?_) (fun u hu i j s t he => ?_) h0 h1
  · refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [hΓdef, hRdef] <;> fun_prop
  · simp [hΓdef]
  · have hd : HasDerivAt (Γ u i)
        (!₂[R u i * -sin t, R u i * cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
      refine hasDerivAt_euclidean_iff.2 fun k => ?_
      fin_cases k
      · exact ((hasDerivAt_cos t).const_mul (R u i)).const_add _
      · exact ((hasDerivAt_sin t).const_mul (R u i)).const_add _
      · exact hasDerivAt_const t _
    rw [hd.deriv]
    intro h0'
    have e1 : R u i * -sin t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h0'
    have e2 : R u i * cos t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h0'
    have hs := neg_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left (hR u hu i).ne')
    have hc := (mul_eq_zero.1 e2).resolve_left (hR u hu i).ne'
    simpa [hs, hc] using sin_sq_add_cos_sq t
  · by_cases hij : i = j
    · subst hij
      have e0 : (1 - u) * a i + 3 * u * (i : ℕ) + R u i * cos s =
          (1 - u) * a i + 3 * u * (i : ℕ) + R u i * cos t :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) he
      have e1 : (1 - u) * b i + R u i * sin s = (1 - u) * b i + R u i * sin t :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) he
      exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq
        (mul_left_cancel₀ (hR u hu i).ne' (add_left_cancel e0))
        (mul_left_cancel₀ (hR u hu i).ne' (add_left_cancel e1))⟩
    · exfalso
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [h0, h0] at he
        exact hij (L.injective he).1
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · rw [h1, h1] at he
        exact hij ((unlink n).injective he).1
      · have e2 : u * (1 - u) * (i : ℕ) = u * (1 - u) * (j : ℕ) :=
          congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) he
        exact hij (Fin.ext (Nat.cast_injective (R := ℝ)
          (mul_left_cancel₀ (mul_pos hu0 (sub_pos.2 hu1)).ne' e2)))

end Knot.Link

end
