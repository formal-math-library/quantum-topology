/-
Finitely many ratios of polynomials off the negative real axis at points near the origin.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Perturbing off the negative real axis

Finitely many quotients of polynomials are given, each with a denominator that does not vanish
at `0` and `1` and a value at `1` that is not a negative real number.  Then there are points
arbitrarily near `0` at which none of them is a negative real number.

## Main result

* `PlanarPolygon.frequently_arg_ne_pi`.
-/

open Complex Filter Metric Polynomial
open scoped Real Topology

namespace PlanarPolygon

/-- A quotient of polynomials that is a negative real number all over a disc is a negative real
number wherever its denominator does not vanish. -/
theorem exists_im_ne_zero_or_forall_arg_ne_pi {N D : ℂ[X]} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hD : ∀ t ∈ ball c r, D.eval t ≠ 0) (hD1 : D.eval 1 ≠ 0)
    (h1 : arg (N.eval 1 / D.eval 1) ≠ π) :
    (∃ t ∈ ball c r, (N.eval t / D.eval t).im ≠ 0) ∨
      ∀ t ∈ ball c r, arg (N.eval t / D.eval t) ≠ π := by
  by_cases h : ∃ t ∈ ball c r, (N.eval t / D.eval t).im ≠ 0
  · exact Or.inl h
  push Not at h
  refine Or.inr ?_
  have han : AnalyticOnNhd ℂ (fun t => N.eval t / D.eval t) (ball c r) := fun t ht =>
    ((AnalyticOnNhd.eval_polynomial N) t trivial).div
      ((AnalyticOnNhd.eval_polynomial D) t trivial) (hD t ht)
  rcases han.is_constant_or_isOpen isPreconnected_ball with ⟨w, hw⟩ | hopen
  · have hz : N - Polynomial.C w * D = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
      refine Set.Infinite.mono (fun t ht => ?_) (infinite_of_mem_nhds c (ball_mem_nhds c hr))
      have := hw t ht
      simp only [div_eq_iff (hD t ht)] at this
      simp [Polynomial.IsRoot, this]
    intro t ht
    have e : N.eval 1 = w * D.eval 1 := by
      rw [sub_eq_zero.mp hz]; simp
    rw [e, mul_div_assoc, div_self hD1, mul_one] at h1
    rw [hw t ht]
    exact h1
  · exfalso
    have ho := hopen (ball c r) subset_rfl isOpen_ball
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho _ ⟨c, mem_ball_self hr, rfl⟩
    have hI : N.eval c / D.eval c + (ε / 2 : ℝ) * I ∈ ball (N.eval c / D.eval c) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    obtain ⟨t, ht, e⟩ := hsub hI
    have e' := congrArg Complex.im e
    simp only at e'
    rw [h t ht, add_im, h c (mem_ball_self hr), im_ofReal_mul, I_im] at e'
    linarith

/-- Near `0` there are points at which finitely many quotients of polynomials are not negative
real numbers. -/
theorem frequently_arg_ne_pi {κ : Type*} (s : Finset κ) (N D : κ → ℂ[X])
    (h0 : ∀ k ∈ s, (D k).eval 0 ≠ 0) (h1 : ∀ k ∈ s, (D k).eval 1 ≠ 0)
    (hp : ∀ k ∈ s, arg ((N k).eval 1 / (D k).eval 1) ≠ π) :
    ∃ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ s, arg ((N k).eval t / (D k).eval t) ≠ π := by
  classical
  rw [frequently_nhds_iff]
  intro U hU hUo
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ball (0 : ℂ) r ⊆ U ∩ {t | ∀ k ∈ s, (D k).eval t ≠ 0} := by
    refine Metric.mem_nhds_iff.mp (inter_mem (hUo.mem_nhds hU) ?_)
    refine (eventually_all_finset s).mpr fun k hk => ?_
    exact (D k).continuous.continuousAt.eventually_ne (h0 k hk)
  suffices key : ∀ u ⊆ s, ∃ c δ, 0 < δ ∧ ball c δ ⊆ ball (0 : ℂ) r ∧
      ∀ t ∈ ball c δ, ∀ k ∈ u, arg ((N k).eval t / (D k).eval t) ≠ π by
    obtain ⟨c, δ, hδ, hsub, h⟩ := key s subset_rfl
    exact ⟨c, (hrU (hsub (mem_ball_self hδ))).1, h c (mem_ball_self hδ)⟩
  intro u
  induction u using Finset.induction with
  | empty => exact fun _ => ⟨0, r, hr, subset_rfl, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert k u hku ih =>
    intro hsub
    obtain ⟨c, δ, hδ, hin, h⟩ := ih fun a ha => hsub (Finset.mem_insert_of_mem ha)
    have hk := hsub (Finset.mem_insert_self k u)
    rcases exists_im_ne_zero_or_forall_arg_ne_pi (N := N k) hδ
        (fun t ht => (hrU (hin ht)).2 k hk) (h1 k hk) (hp k hk) with ⟨t, ht, him⟩ | hall
    · have hev : ∀ᶠ a in 𝓝 t, a ∈ ball c δ ∧ ((N k).eval a / (D k).eval a).im ≠ 0 := by
        refine Filter.Eventually.and (isOpen_ball.mem_nhds ht) ?_
        exact (continuous_im.continuousAt.comp ((N k).continuous.continuousAt.div
          (D k).continuous.continuousAt ((hrU (hin ht)).2 k hk))).eventually_ne him
      obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff_ball.mp hev
      refine ⟨t, e, he, fun a ha => hin (hesub a ha).1, fun a ha j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact fun hπ => (hesub a ha).2 (arg_eq_pi_iff.mp hπ).2
      · exact h a (hesub a ha).1 j hj
    · refine ⟨c, δ, hδ, hin, fun a ha j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hall a ha
      · exact h a ha j hj

end PlanarPolygon
