/-
A link of round circles about the third axis is trivial.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Coaxial circles

A link of `ℝ³` whose components are horizontal round circles centred on the third axis is
isotopic to the standard trivial link: the circles are brought to pairwise different heights,
made into unit circles, moved apart along the first axis and lowered.

## Main results

* `Knot.Link.isotopicB_xyCircle_of_coaxial`
-/

open scoped Manifold ContDiff
open Real (cos sin sin_sq_add_cos_sq cos_le_one neg_one_le_cos hasDerivAt_sin hasDerivAt_cos)

noncomputable section

namespace Knot.Link

variable {n : ℕ}

/-- A link of round circles about the third axis is isotopic to the link of unit circles of the
plane `z = 0` with centres three units apart on the first axis. -/
theorem isotopicB_xyCircle_of_coaxial
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (ρ h : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hL : ∀ i t, L i t = !₂[ρ i * cos t, ρ i * sin t, h i])
    (hL' : ∀ i t, L' i t = xyCircle (3 * (i : ℕ)) t) : L.IsotopicB L' := by
  -- auxiliary heights in the order of the heights, pairwise different
  set κ : Fin n → ℝ := fun i => (((Tuple.sort h).symm i : Fin n) : ℕ) with hκdef
  have hκ : ∀ i j, κ i < κ j → h i ≤ h j := fun i j hij => by
    have := Tuple.monotone_sort h (show (Tuple.sort h).symm i ≤ (Tuple.sort h).symm j from
      le_of_lt (by simpa [hκdef] using hij))
    simpa using this
  have hκi : ∀ i j, κ i = κ j → i = j := fun i j hij =>
    (Tuple.sort h).symm.injective (Fin.ext (by simpa [hκdef] using hij))
  set R : ℝ → Fin n → ℝ := fun u i => (1 - u) * ρ i + u with hRdef
  have hR : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < R u i := fun u hu i => by
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp [hRdef]
    · have := mul_pos (sub_pos.2 hu1) (hρ i)
      simp only [hRdef]
      linarith [hu.1]
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    !₂[3 * u * (i : ℕ) + R u i * cos t, R u i * sin t, (1 - u) * (h i + u * κ i)] with hΓdef
  have h0 : ∀ i t, Γ 0 i t = L i t := fun i t => by simp [hΓdef, hRdef, hL]
  have h1 : ∀ i t, Γ 1 i t = L' i t := fun i t => by simp [hΓdef, hRdef, hL', xyCircle]
  refine isotopic_of_curveFamily L L' Γ (fun i => ?_) (fun u _ i t => ?_) (fun u hu i t => ?_)
    (fun u hu i j s t he => ?_) h0 h1
  · refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [hΓdef, hRdef] <;> fun_prop
  · simp [hΓdef]
  · have hd : HasDerivAt (Γ u i)
        (!₂[R u i * -sin t, R u i * cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
      refine hasDerivAt_euclidean_iff.2 fun k => ?_
      fin_cases k
      · exact ((hasDerivAt_cos t).const_mul (R u i)).const_add (3 * u * (i : ℕ))
      · exact (hasDerivAt_sin t).const_mul (R u i)
      · exact hasDerivAt_const t _
    rw [hd.deriv]
    intro h0'
    have e1 : R u i * -sin t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h0'
    have e2 : R u i * cos t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h0'
    have hs := neg_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left (hR u hu i).ne')
    have hc := (mul_eq_zero.1 e2).resolve_left (hR u hu i).ne'
    simpa [hs, hc] using sin_sq_add_cos_sq t
  · have e0 : 3 * u * (i : ℕ) + R u i * cos s = 3 * u * (j : ℕ) + R u j * cos t :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) he
    have e1 : R u i * sin s = R u j * sin t :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) he
    have e2 : (1 - u) * (h i + u * κ i) = (1 - u) * (h j + u * κ j) :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) he
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq
        (mul_left_cancel₀ (hR u hu i).ne' (add_left_cancel e0))
        (mul_left_cancel₀ (hR u hu i).ne' e1)⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [h0, h0] at he
      exact absurd (L.injective he).1 hij
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp only [hRdef, sub_self, zero_mul, zero_add, one_mul, mul_one] at e0
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h' => hij (Fin.ext h')
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hl
        linarith [cos_le_one s, neg_one_le_cos s, cos_le_one t, neg_one_le_cos t]
      · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hl
        linarith [cos_le_one s, neg_one_le_cos s, cos_le_one t, neg_one_le_cos t]
    · have e3 := mul_left_cancel₀ (sub_pos.2 hu1).ne' e2
      rcases lt_trichotomy (κ i) (κ j) with hl | hl | hl
      · nlinarith [hκ i j hl, mul_pos hu0 (sub_pos.2 hl)]
      · exact absurd (hκi i j hl) hij
      · nlinarith [hκ j i hl, mul_pos hu0 (sub_pos.2 hl)]

end Knot.Link

end
