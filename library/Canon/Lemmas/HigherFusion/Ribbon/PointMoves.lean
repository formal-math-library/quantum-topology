import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Moving finitely many framed points

Finitely many distinct points of an open convex subset of a complex normed space are moved to any
other such points by a smooth motion that keeps them distinct and in the subset, and unit complex
numbers attached to them, the framings of points of a plane, are carried along smoothly. So two
configurations of framed points with the same orientations are the ends of one family of
configurations over the extended interval.

## Main results

* `HigherFusion.exists_smooth_pointMove`: the motion of the points.
* `HigherFusion.exists_smooth_framedPointMove`: the motion with the framings.
-/

open Complex Metric Set
open scoped ContDiff

namespace HigherFusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι]
  {C : Set E} {p q : ι → E}

/-- Distinct points of an open convex set move smoothly to distinct points of the set, staying
distinct and inside, and resting before time `0` and after time `1`: they go along segments
pushed by a small imaginary amount that avoids the finitely many collisions. -/
theorem exists_smooth_pointMove (hC : IsOpen C) (hC' : Convex ℝ C) (hp : p.Injective)
    (hq : q.Injective) (hpC : ∀ i, p i ∈ C) (hqC : ∀ i, q i ∈ C) :
    ∃ γ : ℝ → ι → E, ContDiff ℝ ∞ γ ∧ (∀ t, (γ t).Injective) ∧ (∀ t i, γ t i ∈ C) ∧
      (∀ t ≤ 0, γ t = p) ∧ ∀ t, 1 ≤ t → γ t = q := by
  classical
  set L : ℝ → ℝ → ℂ := fun ε u => (u : ℂ) + ((ε * (u * (1 - u)) : ℝ) : ℂ) * I with hL
  have hin : ∀ i, ∀ᶠ ε in nhds (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      p i + L ε u • (q i - p i) ∈ C := fun i =>
    (isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => by
      have hc : Continuous fun x : ℝ × ℝ => p i + L x.1 x.2 • (q i - p i) := by
        simp only [hL]
        fun_prop
      refine (hc.tendsto (0, u)).eventually (hC.mem_nhds ?_)
      have h := hC'.add_smul_sub_mem (hpC i) (hqC i) hu
      simpa [hL, Complex.coe_smul] using h)
  obtain ⟨δ, hδ, hδC⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hin)
  let bad : Finset ℝ := Finset.univ.image fun ij : ι × ι =>
    let z : ℂ := if h : ∃ z : ℂ, p ij.1 + z • (q ij.1 - p ij.1) = p ij.2 + z • (q ij.2 - p ij.2)
      then h.choose else 0
    z.im / (z.re * (1 - z.re))
  obtain ⟨ε, hε, hεb⟩ :=
    ((Ioo_infinite hδ).sdiff bad.finite_toSet).nonempty
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective fun i => p i + L ε u • (q i - p i) := by
    intro u hu i j hij
    by_contra hne
    have hsol : ∀ z z' : ℂ, p i + z • (q i - p i) = p j + z • (q j - p j) →
        p i + z' • (q i - p i) = p j + z' • (q j - p j) → z = z' := by
      intro z z' h h'
      have h0 : (z - z') • ((q i - p i) - (q j - p j)) = 0 := by
        have h1 : p i + z • (q i - p i) - (p i + z' • (q i - p i)) =
            p j + z • (q j - p j) - (p j + z' • (q j - p j)) := by rw [h, h']
        rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at h1
        rw [smul_sub, sub_smul, sub_smul]
        exact sub_eq_zero.2 h1
      rcases smul_eq_zero.1 h0 with h2 | h2
      · exact sub_eq_zero.1 h2
      · refine absurd (hp ?_) hne
        rw [sub_eq_zero.1 h2] at h
        exact add_right_cancel h
    have hu0 : 0 < u * (1 - u) := by
      rcases hu.1.eq_or_lt with rfl | h0
      · exact absurd (hp (by simpa [hL] using hij)) hne
      rcases hu.2.eq_or_lt with rfl | h1
      · refine absurd (hq ?_) hne
        simpa [hL] using hij
      exact mul_pos h0 (by linarith)
    have hex : ∃ z : ℂ, p i + z • (q i - p i) = p j + z • (q j - p j) := ⟨_, hij⟩
    have hz : L ε u = hex.choose := hsol _ _ hij hex.choose_spec
    apply hεb
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, ?_⟩)
    simp only
    rw [dif_pos hex, ← hz]
    simp only [hL, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
      add_zero, add_im, mul_im, mul_one, zero_add]
    exact mul_div_cancel_right₀ ε hu0.ne'
  have hτ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨fun t i => p i + L ε (Real.smoothTransition t) • (q i - p i), ?_,
    fun t => hinj _ (hτ t), fun t i => hδC (y := ε) ?_ i _ (hτ t), fun t ht => ?_, fun t ht => ?_⟩
  · refine contDiff_pi.2 fun i => contDiff_const.add (ContDiff.smul ?_ contDiff_const)
    have hs := Real.smoothTransition.contDiff (n := ⊤)
    have hc : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => (f t : ℂ) := fun f hf =>
      ofRealCLM.contDiff.comp hf
    simp only [hL]
    exact (hc _ hs).add ((hc _ (by fun_prop)).mul contDiff_const)
  · rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact hε.2
  · ext i
    simp [hL, Real.smoothTransition.zero_of_nonpos ht]
  · ext i
    simp [hL, Real.smoothTransition.one_of_one_le ht]

/-- Distinct points with framings, unit complex numbers, move smoothly to any others, staying
distinct, in the set, and framed by unit numbers. -/
theorem exists_smooth_framedPointMove (hC : IsOpen C) (hC' : Convex ℝ C) (hp : p.Injective)
    (hq : q.Injective) (hpC : ∀ i, p i ∈ C) (hqC : ∀ i, q i ∈ C) (u v : ι → Circle) :
    ∃ (γ : ℝ → ι → E) (w : ℝ → ι → ℂ), ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ w ∧
      (∀ t, (γ t).Injective) ∧ (∀ t i, γ t i ∈ C ∧ ‖w t i‖ = 1) ∧
      (∀ t ≤ 0, γ t = p ∧ w t = fun i => (u i : ℂ)) ∧
      ∀ t, 1 ≤ t → γ t = q ∧ w t = fun i => (v i : ℂ) := by
  obtain ⟨γ, hγ, hinj, hmem, h0, h1⟩ := exists_smooth_pointMove hC hC' hp hq hpC hqC
  choose a ha using fun i => Circle.exp_surjective (u i)
  choose b hb using fun i => Circle.exp_surjective (v i)
  refine ⟨γ, fun t i => exp ((a i + Real.smoothTransition t * (b i - a i) : ℝ) * I), hγ, ?_,
    hinj, fun t i => ⟨hmem t i, norm_exp_ofReal_mul_I _⟩, fun t ht => ⟨h0 t ht, ?_⟩,
    fun t ht => ⟨h1 t ht, ?_⟩⟩
  · refine contDiff_pi.2 fun i => ?_
    have hs := Real.smoothTransition.contDiff (n := ⊤)
    exact ((ofRealCLM.contDiff.comp (contDiff_const.add (hs.mul contDiff_const))).mul
      contDiff_const).cexp
  · ext i
    simp [Real.smoothTransition.zero_of_nonpos ht, ← ha i]
  · ext i
    simp [Real.smoothTransition.one_of_one_le ht, ← hb i]

end HigherFusion
