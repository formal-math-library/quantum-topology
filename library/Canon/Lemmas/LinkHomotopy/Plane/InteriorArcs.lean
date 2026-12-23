/-
Systems of arcs from a point inside the disc.
-/
import Canon.Knot.DiscStringLink.Meridian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Systems of arcs from an interior point

From a point `b` of the open disc slightly bent segments to finitely many other points of the disc
form a system of arcs.  The bend of a segment grows with its length, so segments with the same
direction meet only at `b`.

## Main result

* `LinkHomotopy.Plane.exists_isArcSystem`.
-/

open Set Filter Metric unitInterval
open scoped Topology
open DiscStringLink (IsArcSystem)

noncomputable section

namespace LinkHomotopy.Plane

variable {k : ℕ} {p : Fin k → ℂ} {b : ℂ}

/-- The segment from `b` to `b + v`, bent to the left by `ε` times its length. -/
def bentArc (b v : ℂ) (ε : ℝ) : C(I, ℂ) :=
  ⟨fun t => b + (t : ℝ) • v + (ε * ‖v‖ * t * (1 - t)) • (Complex.I * v), by fun_prop⟩

/-- A bent segment, as a multiple of its direction. -/
theorem bentArc_sub (b v : ℂ) (ε : ℝ) (t : I) :
    bentArc b v ε t - b = ((t : ℝ) : ℂ) * ⟨1, ε * ‖v‖ * (1 - t)⟩ * v := by
  apply Complex.ext <;> simp [bentArc] <;> ring

/-- Two points at positive time on bent segments with small bend are different unless the
segments are the same and the times are equal. -/
theorem eq_of_bentArc_eq {v v' : ℂ} (hv : v ≠ 0) (hv2 : ‖v‖ ≤ 2) (hv2' : ‖v'‖ ≤ 2)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (v' / v).im ≠ 0 → 2 * ε * |(v' / v).re| < |(v' / v).im|)
    {t s : I} (ht : t ≠ 0) (hs : s ≠ 0) (h : bentArc b v ε t = bentArc b v' ε s) :
    v = v' ∧ t = s := by
  have ht' : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 ht
  have hs' : (0 : ℝ) < s := unitInterval.pos_iff_ne_zero.2 hs
  set α := ε * ‖v‖ * (1 - t) with hα
  set α' := ε * ‖v'‖ * (1 - s) with hα'
  set q := v' / v with hq
  have e : ((t : ℝ) : ℂ) * ⟨1, α⟩ = ((s : ℝ) : ℂ) * ⟨1, α'⟩ * q := by
    have := congrArg (fun z => (z - b) / v) h
    simp only [bentArc_sub] at this
    rwa [mul_div_cancel_right₀ _ hv, mul_div_assoc] at this
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp at e1 e2
  have hbound : ∀ {w : ℂ} {u : I}, ‖w‖ ≤ 2 → 0 ≤ ε * ‖w‖ * (1 - u) ∧ ε * ‖w‖ * (1 - u) ≤ 2 * ε :=
    fun {w u} hw => ⟨by have := u.2.2; positivity, by
      calc ε * ‖w‖ * (1 - u) ≤ ε * 2 * 1 := by gcongr <;> linarith [u.2.1, u.2.2]
        _ = 2 * ε := by ring⟩
  have hαb := hbound (u := t) hv2
  have hαb' := hbound (u := s) hv2'
  rw [← hα] at hαb
  rw [← hα'] at hαb'
  have hre : (s : ℝ) * (1 + α' ^ 2) * q.re = t * (1 + α * α') := by linear_combination -e1 - α' * e2
  have him : (s : ℝ) * (1 + α' ^ 2) * q.im = t * (α - α') := by linear_combination α' * e1 - e2
  by_cases hq0 : q.im = 0
  · have hαα : α = α' := by
      rw [hq0, mul_zero] at him
      rcases mul_eq_zero.1 him.symm with h' | h'
      · exact absurd h' ht'.ne'
      · linarith
    have hst : (s : ℝ) * q.re = t := by simp [hq0] at e1; linarith
    have hqpos : 0 < q.re := by nlinarith
    have hv' : v' = ((q.re : ℝ) : ℂ) * v := by
      rw [show ((q.re : ℝ) : ℂ) = q from Complex.ext rfl hq0.symm, hq, div_mul_cancel₀ _ hv]
    have hn : ‖v'‖ = q.re * ‖v‖ := by
      rw [hv', norm_mul, Complex.norm_real, Real.norm_of_nonneg hqpos.le]
    have h1 : q.re = 1 := by
      have : (1 - t : ℝ) = q.re * (1 - s) := by
        have hv0 : 0 < ε * ‖v‖ := mul_pos hε (norm_pos_iff.2 hv)
        refine mul_left_cancel₀ hv0.ne' ?_
        rw [hα, hα', hn] at hαα
        linear_combination hαα
      linarith
    rw [h1] at hst hv'
    exact ⟨by simpa using hv'.symm, Subtype.ext (by linarith)⟩
  · exfalso
    have hlt := hsmall hq0
    have hc : 0 < (s : ℝ) * (1 + α' ^ 2) := by positivity
    have hq1 : |q.im| * (s * (1 + α' ^ 2)) = t * |α - α'| := by
      rw [← abs_of_pos hc, ← abs_mul, mul_comm, him, abs_mul, abs_of_pos ht']
    have hq2 : |q.re| * (s * (1 + α' ^ 2)) = t * (1 + α * α') := by
      rw [← abs_of_pos hc, ← abs_mul, mul_comm, hre,
        abs_of_nonneg (mul_nonneg ht'.le (add_nonneg one_pos.le (mul_nonneg hαb.1 hαb'.1)))]
    have h3 : |α - α'| ≤ 2 * ε := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : |q.im| * (s * (1 + α' ^ 2)) ≤ 2 * ε * |q.re| * (s * (1 + α' ^ 2)) := by
      rw [hq1, mul_assoc, hq2]
      nlinarith [mul_nonneg (mul_nonneg ht'.le hε.le) (mul_nonneg hαb.1 hαb'.1),
        mul_le_mul_of_nonneg_left h3 ht'.le]
    linarith [le_of_mul_le_mul_right h4 hc]

/-- **Points of the open disc are joined to any other point of it by a system of arcs.** -/
theorem exists_isArcSystem (hinj : Function.Injective p) (hp : ∀ j, ‖p j‖ < 1) (hb : ‖b‖ < 1)
    (hne : ∀ j, p j ≠ b) : ∃ a, IsArcSystem p b a := by
  have hv : ∀ j, p j - b ≠ 0 := fun j => sub_ne_zero.2 (hne j)
  have hv2 : ∀ j, ‖p j - b‖ ≤ 2 := fun j => by
    linarith [norm_sub_le (p j) b, hp j]
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j l, ((p l - b) / (p j - b)).im ≠ 0 →
      2 * ε * |((p l - b) / (p j - b)).re| < |((p l - b) / (p j - b)).im| := by
    simp only [eventually_all]
    intro j l h
    refine nhdsWithin_le_nhds ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const ?_)
    simpa using h
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, max ‖b‖ ‖p j‖ + ε * 4 < 1 := by
    simp only [eventually_all]
    intro j
    refine nhdsWithin_le_nhds ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const ?_)
    simpa using max_lt hb (hp j)
  obtain ⟨ε, hsmall, hin, hε⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have hends : ∀ j, bentArc b (p j - b) ε 0 = b ∧ bentArc b (p j - b) ε 1 = p j := fun j => by
    simp [bentArc]
  have hmeet : ∀ j l (t s : I), t ≠ 0 → s ≠ 0 →
      bentArc b (p j - b) ε t = bentArc b (p l - b) ε s → j = l ∧ t = s := fun j l t s ht hs h => by
    obtain ⟨e, rfl⟩ := eq_of_bentArc_eq (hv j) (hv2 j) (hv2 l) hε (hsmall j l) ht hs h
    exact ⟨hinj (sub_left_inj.1 e), rfl⟩
  have hleft : ∀ j (t : I), t ≠ 0 → bentArc b (p j - b) ε t ≠ b := fun j t ht h => by
    have := sub_eq_zero.2 h
    rw [bentArc_sub, mul_eq_zero] at this
    refine this.elim (fun e => ?_) (hv j)
    rcases mul_eq_zero.1 e with e | e
    · exact ht (Subtype.ext (by exact_mod_cast e))
    · simpa using congrArg Complex.re e
  refine ⟨fun j => bentArc b (p j - b) ε, mem_closedBall_zero_iff.2 hb.le, hends,
    fun j t s h => ?_, fun j t _ => ?_, fun j l hjl s t h => ?_, fun j l t h => ?_⟩
  · by_cases ht : t = 0
    · subst ht
      by_contra hs
      exact hleft j s (fun e => hs e.symm) (h.symm.trans (hends j).1)
    · by_cases hs : s = 0
      · exact absurd (h.trans (hs ▸ (hends j).1)) (hleft j t ht)
      · exact (hmeet j j t s ht hs h).2
  · have hseg : ‖b + (t : ℝ) • (p j - b)‖ ≤ max ‖b‖ ‖p j‖ := by
      rw [show b + (t : ℝ) • (p j - b) = (1 - (t : ℝ)) • b + (t : ℝ) • p j by module]
      exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) (max ‖b‖ ‖p j‖))
        (mem_closedBall_zero_iff.2 (le_max_left _ _)) (mem_closedBall_zero_iff.2 (le_max_right _ _))
        (by linarith [t.2.2]) t.2.1 (by ring))
    refine ((norm_add_le _ _).trans (add_le_add hseg ?_)).trans_lt (hin j)
    have h01 : (t : ℝ) * (1 - t) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.2.1 (by linarith [t.2.2]), by nlinarith [t.2.1, t.2.2]⟩
    rw [norm_smul, Real.norm_of_nonneg (by
      have := mul_nonneg (mul_nonneg hε.le (norm_nonneg (p j - b))) h01.1; linarith),
      norm_mul, Complex.norm_I, one_mul]
    calc ε * ‖p j - b‖ * t * (1 - t) * ‖p j - b‖
        = ε * (‖p j - b‖ * ‖p j - b‖) * (t * (1 - t)) := by ring
      _ ≤ ε * (2 * 2) * 1 := by
          gcongr <;> first | exact hv2 j | exact h01.2 | exact h01.1
      _ = ε * 4 := by ring
  · by_cases hs : s = 0
    · subst hs
      refine ⟨rfl, by_contra fun ht => hleft l t ht (h.symm.trans (hends j).1)⟩
    · by_cases ht : t = 0
      · exact absurd (h.trans (ht ▸ (hends l).1)) (hleft j s hs)
      · exact absurd (hmeet j l s t hs ht h).1 hjl
  · by_cases ht : t = 0
    · exact absurd ((ht ▸ h : bentArc b (p j - b) ε 0 = p l).symm.trans (hends j).1) (hne l)
    · exact ((hmeet j l t 1 ht (by simp) (h.trans (hends l).2.symm)).1).symm

end LinkHomotopy.Plane

end
