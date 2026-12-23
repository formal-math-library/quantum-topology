import Canon.Lemmas.Links2.Morse.SeparableFamily
import Canon.Published2.BirthDeath.Unfolding
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The birth–death point of the standard family

The standard family has one birth–death point, and so has every family that has this form in some
coordinates.
-/

open Filter Topology
open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {n k : ℕ}

/-- The standard family has one birth–death point: the origin, at the parameter `0`.  A translation
of the parameter moves it, and a constant summand changes nothing. -/
theorem isBirthDeathPoint_unfolding_iff {a c s : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    IsBirthDeathPoint (𝓡 (n + 1)) (fun t y => c + unfolding n k (t - a) y) s x ↔
      s = a ∧ x = 0 := by
  have h1 : (fun t (y : EuclideanSpace ℝ (Fin (n + 1))) => c + unfolding n k (t - a) y) =
      fun t y => ∑ i, (Fin.cons (fun u => c + (u ^ 3 + (t - a) * u))
        (fun i u => if (i : ℕ) < k then -u ^ 2 else u ^ 2) : Fin (n + 1) → ℝ → ℝ) i (y i) := by
    funext t y
    simp [unfolding, Fin.sum_univ_succ, add_assoc]
  have h2 (i : Fin (n + 1)) : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => q.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  rw [h1]
  refine (isBirthDeathPoint_sum_coord_iff
    (h := fun t => Fin.cons (fun u => c + (u ^ 3 + (t - a) * u))
      fun i u => if (i : ℕ) < k then -u ^ 2 else u ^ 2)
    (h' := fun t => Fin.cons (fun u => 3 * u ^ 2 + (t - a))
      fun i u => if (i : ℕ) < k then -(2 * u) else 2 * u)
    (h'' := Fin.cons (fun u => 6 * u) fun i _ => if (i : ℕ) < k then -2 else 2)
    (h''' := Fin.cons 6 0) ?_ ?_ ?_ ?_).trans ?_
  · refine ContDiff.contDiffAt (ContDiff.sum fun i _ => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact contDiff_const.add (((h2 0).pow 3).add ((contDiff_fst.sub contDiff_const).mul (h2 0)))
    · simp only [Fin.cons_succ]
      split_ifs
      · exact ((h2 _).pow 2).neg
      · exact (h2 _).pow 2
  · intro t i u
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using ((hasDerivAt_pow 3 u).fun_add ((hasDerivAt_id' u).const_mul (t - a))).const_add c
    · have := hasDerivAt_pow 2 u
      simp only [Fin.cons_succ]
      split_ifs
      · simpa using this.fun_neg
      · simpa using this
  · intro i u
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (((hasDerivAt_pow 2 u).const_mul 3).add_const (s - a)).congr_deriv ?_
      simp only [Fin.cons_zero]
      norm_num
      ring
    · have := (hasDerivAt_id' u).const_mul 2
      simp only [Fin.cons_succ]
      split_ifs
      · simpa using this.fun_neg
      · simpa using this
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using (hasDerivAt_id' (x 0)).const_mul (6 : ℝ)
    · simpa using hasDerivAt_const _ _
  · rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨⟨h3, h4⟩, j, h5, -⟩
      have h6 (i : Fin n) : x i.succ = 0 := by
        have := h4 i
        split_ifs at this <;> simpa using this
      have h7 : x 0 = 0 := by
        revert h5
        refine Fin.cases (fun h5 => by simpa using h5 0) (fun j h5 => ?_) j
        have := (h5 j.succ).2 rfl
        simp only [Fin.cons_succ] at this
        split_ifs at this <;> norm_num at this
      refine ⟨by simpa [h7, sub_eq_zero] using h3, ?_⟩
      ext i
      exact Fin.cases h7 h6 i
    · rintro ⟨rfl, rfl⟩
      refine ⟨by simp, 0, fun i => ?_, by simp, by simp⟩
      refine Fin.cases (by simp) (fun i => ?_) i
      simp only [Fin.cons_succ, Fin.succ_ne_zero, iff_false]
      split_ifs <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {F : ℝ → M → ℝ} {s : ℝ} {x : M}

/-- A family that has the standard form in some coordinates has a birth–death point. -/
theorem isBirthDeathPoint_of_unfolding
    {φ : PartialDiffeomorph I (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞}
    (hx : x ∈ φ.source) (h0 : φ x = 0)
    (h : ∀ᶠ q : ℝ × M in 𝓝 (s, x), F q.1 q.2 = F s x + unfolding n k (q.1 - s) (φ q.2)) :
    IsBirthDeathPoint I F s x := by
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hx
  have h2 : IsBirthDeathPoint (𝓡 (n + 1)) (fun t y => F s x + unfolding n k (t - s) y) s (φ x) :=
    isBirthDeathPoint_unfolding_iff.2 ⟨rfl, h0⟩
  exact (isBirthDeathPoint_comp_iff
    ((h1.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint) h1.contMDiffAt
    (h1.mfderivToContinuousLinearEquiv (by simp)).bijective (isBirthDeathPoint_iff_fderiv.1 h2).1
    h).2 h2

end Published2.BirthDeath
