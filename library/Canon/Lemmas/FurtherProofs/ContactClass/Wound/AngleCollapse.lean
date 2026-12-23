/-
Lemmas only: maps to the circle made constant over an arc.
-/
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The collapse of an angle

A map to the circle is composed with a map of the circle to itself of degree one, which is constant
on an arc and monotone.

## Main results

* `FurtherProofs.ContactClass.exists_angleCollapse`: the collapse, with the same degrees on all
  circles.
-/

open Set Function
open scoped Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A monotone map of the line of degree one that is constant on an interval shorter than the
period. -/
theorem exists_monotone_collapse {ε : ℝ} (hε : ε ∈ Ioo 0 (2 * π)) :
    ∃ r : ℝ → ℝ, Continuous r ∧ Monotone r ∧ (∀ s, r (s + 2 * π) = r s + 2 * π) ∧
      ∀ s ∈ Icc (0 : ℝ) (2 * π - ε), r s = 0 := by
  obtain ⟨h0, h1⟩ := hε
  have h2 : 0 < 2 * π := Real.two_pi_pos
  set c := 2 * π / ε
  have hc : 1 < c := (one_lt_div h0).2 h1
  set m : ℝ → ℝ := fun v => max 0 (1 - c * (1 - v)) with hm
  have hm0 : m 0 = 0 := max_eq_left (by linarith)
  have hm1 : m 1 = 1 := by simp [hm]
  have hmm : Monotone m := fun v w hvw => max_le_max le_rfl (by gcongr)
  set q : ℝ → ℝ := fun u => ⌊u⌋ + m (Int.fract u) with hq
  have hqc : Continuous q := by
    have e : q = fun u => u + ((fun v => m v - v) ∘ Int.fract) u := funext fun u => by
      show (⌊u⌋ : ℝ) + _ = u + (_ - Int.fract u)
      rw [Int.fract]; ring
    rw [e]
    exact continuous_id.add (ContinuousOn.comp_fract'' (by fun_prop) (by rw [hm0, hm1]; ring))
  have hqm : Monotone q := fun u v huv => by
    rcases (Int.floor_mono huv).eq_or_lt with e | hlt
    · have h3 : Int.fract u ≤ Int.fract v := by rw [Int.fract, Int.fract, e]; linarith
      exact add_le_add (Int.cast_le.2 e.le) (hmm h3)
    · have h3 : m (Int.fract u) ≤ 1 := hm1 ▸ hmm (Int.fract_lt_one u).le
      have h4 : (⌊u⌋ : ℝ) + 1 ≤ ⌊v⌋ := by exact_mod_cast hlt
      exact (add_le_add_right h3 _).trans (h4.trans (le_add_of_nonneg_right (le_max_left _ _)))
  refine ⟨fun s => 2 * π * q (s / (2 * π)), by fun_prop, fun s t hst => ?_, fun s => ?_,
    fun s hs => ?_⟩
  · show _ * q _ ≤ _ * q _
    gcongr
    exact hqm (by gcongr)
  · have e : (s + 2 * π) / (2 * π) = s / (2 * π) + 1 := by field_simp
    simp only [hq, e, Int.floor_add_one, Int.fract_add_one]
    push_cast
    ring
  · have hs1 : s / (2 * π) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 h2.le, (div_lt_one h2).2 (by linarith [hs.2])⟩
    have e : c * (1 - s / (2 * π)) = (2 * π - s) / ε := by simp only [c]; field_simp
    simp only [hq, hm, Int.floor_eq_zero_iff.2 hs1, Int.fract_eq_self.2 hs1, e]
    rw [max_eq_left, Int.cast_zero, add_zero, mul_zero]
    rw [sub_nonpos, one_le_div h0]
    linarith [hs.2]

/-- **The collapse of an angle.**  A map to the circle is made constant over an arc, by a monotone
change of the angle; its degrees on circles stay the same. -/
theorem exists_angleCollapse {X : Type*} [TopologicalSpace X] (g : C(X, Circle)) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (2 * π)) :
    ∃ (f : C(X, Circle)) (r : ℝ → ℝ), Continuous r ∧ Monotone r ∧
      (∀ s, r (s + 2 * π) = r s + 2 * π) ∧ (∀ s ∈ Icc (0 : ℝ) (2 * π - ε), r s = 0) ∧
      (∀ x s, g x = Circle.exp s → f x = Circle.exp (r s)) ∧
      ∀ k : C(Circle, X), Circle.degree (f.comp k) = Circle.degree (g.comp k) := by
  obtain ⟨r, hr, hm, hper, hr0⟩ := exists_monotone_collapse hε
  have hp : Periodic (fun s => r s - s) (2 * π) := fun s => by
    show r _ - _ = _
    rw [hper]; ring
  have hf : FactorsThrough (Circle.exp.comp ⟨r, hr⟩) Circle.exp := fun a b e => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 e
    have h1 : r (b + m * (2 * π)) - (b + m * (2 * π)) = r b - b := hp.int_mul m b
    exact Circle.exp_eq_exp.2 ⟨m, show r (b + m * (2 * π)) = r b + m * (2 * π) by linarith⟩
  obtain ⟨h, hh⟩ : ∃ h : C(Circle, Circle), ∀ s, h (Circle.exp s) = Circle.exp (r s) :=
    ⟨Manifold.isQuotientMap_circleExp.lift _ hf,
      DFunLike.congr_fun (Manifold.isQuotientMap_circleExp.lift_comp _ hf)⟩
  refine ⟨h.comp g, r, hr, hm, hper, hr0, fun x s e => (congrArg h e).trans (hh s), fun k => ?_⟩
  have h1 : Circle.degree h = 1 := Circle.degree_eq_of_lift hr (fun s => (hh s).symm) (t := 0) (by
    rw [hper]; simp)
  rw [ContinuousMap.comp_assoc, Circle.degree_comp, h1, one_mul]

end FurtherProofs.ContactClass

end
