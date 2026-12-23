/-
A surgery on the clasp which carries the space around the far end of its second core to a parallel
of the first core and to the axis beyond it.
-/
import Canon.Lemmas.Clasper.TreeSurgery.EdgeModel
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Axis
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Precomp
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Widen

/-!
# The clasp with a wide second solid torus

## Main definitions

* `FurtherNotions.NullClaspers.LoopCut.farZone`: the space around the far end of the second core, off a
  wide solid torus, and all points beyond the clasp.

## Main results

* `FurtherNotions.NullClaspers.LoopCut.exists_clasp`: the surgery on the clasp, realised such that the
  image of this region contains a parallel of the first core and the axis beyond it.
-/

open Set Function Clasper Clasper.TreeSurgery
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- The points around the far end of the second core of the clasp, at a distance of more than `1/4`
from it, and all points beyond the clasp. -/
def farZone : Set (ℝ × ℂ) :=
  {p | 7 < p.2.re ∨
    57 / 10 < p.2.re ∧ |p.2.im| < 1 / 20 ∧ 1 / 16 < p.1 ^ 2 + (p.2.re - 31 / 5) ^ 2}

/-- The space around the far end of the second core is open. -/
theorem isOpen_farZone : IsOpen farZone := by
  have h2 : Continuous Complex.re := Complex.continuous_re
  have h3 : Continuous Complex.im := Complex.continuous_im
  have h4 : Continuous fun p : ℝ × ℂ => p.2.re := by fun_prop
  have h5 : Continuous fun p : ℝ × ℂ => |p.2.im| := by fun_prop
  have h6 : Continuous fun p : ℝ × ℂ => p.1 ^ 2 + (p.2.re - 31 / 5) ^ 2 := by fun_prop
  exact (isOpen_lt continuous_const h4).union ((isOpen_lt continuous_const h4).inter
    ((isOpen_lt h5 continuous_const).inter (isOpen_lt continuous_const h6)))

/-- The region does not meet the cores of the clasp. -/
theorem notMem_claspCores_of_mem_farZone {p : ℝ × ℂ} (hp : p ∈ farZone) : p ∉ claspCores := by
  rw [mem_claspCores]
  rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · have h : (stdTube (t, 0)).2.re ≤ 3 := by
      rw [(stdTube_coords t 0).2.1]
      have := Real.cos_le_one t
      simp
      linarith
    rcases hp with hp | hp
    · linarith
    · linarith [hp.1]
  · obtain ⟨h1, h2, h3⟩ := stdTube_coords t 0
    have e2 : (stdFlip false (stdTube (t, 0))).2.re = 21 / 5 - 2 * Real.cos t := by
      rw [stdFlip_false_re, h2]
      simp
      ring
    have e3 : (stdFlip false (stdTube (t, 0))).2.im = -(2 * Real.sin t) := by
      rw [stdFlip_false_im, h3]
      simp
    have e1 : (stdFlip false (stdTube (t, 0))).1 = -(Real.sin (3 * t) / 4) :=
      h1.trans (by simp)
    have hc := Real.neg_one_le_cos t
    rcases hp with hp | ⟨hp1, hp2, hp3⟩
    · linarith
    · rw [e2] at hp1 hp3
      rw [e3, abs_neg, abs_lt] at hp2
      rw [e1, Real.sin_three_mul] at hp3
      have hs := Real.sin_sq_add_cos_sq t
      have h4 : Real.sin t ^ 2 ≤ 1 / 1600 := by nlinarith
      have h5 : 1 + Real.cos t ≤ Real.sin t ^ 2 := by nlinarith
      have h6 : (-((3 * Real.sin t - 4 * Real.sin t ^ 3) / 4)) ^ 2 ≤ Real.sin t ^ 2 := by
        have e : (-((3 * Real.sin t - 4 * Real.sin t ^ 3) / 4)) ^ 2 =
          Real.sin t ^ 2 * ((3 - 4 * Real.sin t ^ 2) / 4) ^ 2 := by ring
        rw [e]
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg (Real.sin t)])
      nlinarith

/-- **The clasp with a wide second solid torus.** -/
theorem exists_clasp : ∃ (ν : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ) (f : ℝ × ℂ → ℝ × ℂ) (S : Set (ℝ × ℂ)),
    IsSupportedExchange stdOr edgeTubes ν f S ∧
    S ⊆ edgeSupport ∪ {p | |p.1| < 2 / 5 ∧ 29 / 5 < p.2.re ∧ p.2.re < 69 / 10 ∧ |p.2.im| < 1 / 25} ∧
    (∀ t : ℝ, stdTube (t, ((1 / 80 : ℝ) : ℂ)) ∈ f '' farZone) ∧
    ∀ x : ℝ, 3 + 1 / 1600 ≤ x → ((0 : ℝ), (x : ℂ)) ∈ f '' farZone := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_widen
  obtain ⟨ν, f, hf, hfψ⟩ := exists_precomp isSupportedExchange_edge (θ := ψ.diffeo 1)
    ψ.isCompact_support (fun p hp => ψ.fixed 1 p hp) (c := fun _ => 1 / 1000) (fun _ => by norm_num)
    (fun x t w hw => by
      have hw' : ‖((1 / 1000 : ℝ) : ℂ) * w‖ ≤ 1 / 1000 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith
      obtain ⟨i, b⟩ := x
      cases b
      · refine ψ.fixed 1 _ fun hs => ?_
        have h5 := (tubeRegion_bounds (stdTube_mem_tubeRegion t (hw'.trans (by norm_num)))).2.2
        have h6 := (Complex.re_le_norm _).trans h5
        have h7 := (h1 hs).2.1
        simp only [edgeTubes, Bool.false_eq_true, if_false, Complex.sub_re, Complex.one_re] at h6 h7
        linarith
      · exact h2 t _ hw')
  rw [tubeCores_edgeTubes] at hfψ
  refine ⟨ν, f, _, hf, union_subset_union_right _ h1, fun t => ?_, fun x hx => ?_⟩
  · have ht := Real.sin_sq_add_cos_sq t
    have e := h3 (-(3 / 10 * Real.sin t)) (3 / 10 * Real.cos t) (by nlinarith)
    have hz : ((-(3 / 10 * Real.sin t), ((31 / 5 + 3 / 10 * Real.cos t : ℝ) : ℂ)) : ℝ × ℂ) ∈
        farZone := by
      refine .inr ⟨?_, ?_, ?_⟩
      · have := Real.neg_one_le_cos t
        rw [Complex.ofReal_re]
        linarith
      · rw [Complex.ofReal_im]; norm_num
      · rw [Complex.ofReal_re]; nlinarith
    refine ⟨_, hz, ?_⟩
    have h5 := claspSurgery_stdFlip_stdTube (r := 1 / 400) (by norm_num) (by norm_num) Real.pi t
    have e1 : stdFlip false (stdTube (Real.pi, ((1 / 400 : ℝ) : ℂ) *
        Complex.exp ((t : ℂ) * Complex.I))) = (-(3 / 10 * Real.sin t) / 2400,
          ((31 / 5 + 3 / 10 * Real.cos t / 2400 : ℝ) : ℂ)) := by
      obtain ⟨a1, a2, a3⟩ := stdTube_coords Real.pi
        (((1 / 400 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi] at a2
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
        show Real.sin (3 * Real.pi) = 0 by exact_mod_cast Real.sin_nat_mul_pi 3] at a1
      rw [Real.sin_pi, mul_zero] at a3
      refine prod_complex_ext (a1.trans (by ring)) ?_ ?_
      · rw [stdFlip_false_re, a2, Complex.ofReal_re]; ring
      · rw [stdFlip_false_im, a3, Complex.ofReal_im, neg_zero]
    have e2 : -5 * (((1 / 400 : ℝ) : ℂ) * Complex.exp (-((Real.pi : ℂ) * Complex.I))) =
        ((1 / 80 : ℝ) : ℂ) := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]
      push_cast
      norm_num
    rw [hfψ _ (notMem_claspCores_of_mem_farZone hz), ψ.diffeo_apply, e, ← e1, h5, e2]
  · obtain ⟨y, hy, hyx⟩ := exists_claspSurgery_axis (δ := 1 / 80) (by norm_num) (by norm_num)
      (x := x) (by linarith)
    obtain ⟨x', hx', e⟩ := h4 y (by linarith)
    have hz : ((0 : ℝ), (x' : ℂ)) ∈ farZone := by
      refine .inr ⟨?_, ?_, ?_⟩
      · simp; linarith
      · simp
      · simp; nlinarith
    refine ⟨_, hz, ?_⟩
    rw [hfψ _ (notMem_claspCores_of_mem_farZone hz), ψ.diffeo_apply, e, hyx]

end FurtherNotions.NullClaspers.LoopCut

end
