/-
The zero of a function that grows at its zeros depends smoothly on parameters.
-/
import Canon.Lemmas.Manifold.SmoothRoot
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Zeros of functions that grow there

A differentiable function on a half line that grows at each of its zeros changes its sign at most
once.  If it depends smoothly on a point of a manifold, so does the zero.

## Main results

* `MonopoleKnot.Sides.exists_sign_eq_sign_sub`: the zero.
* `MonopoleKnot.Sides.exists_contMDiff_zero`: it depends smoothly on parameters.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot.Sides

/-- A function on a half line that grows at its zeros changes its sign once. -/
theorem exists_sign_eq_sign_sub {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ≥ a, DifferentiableAt ℝ f x)
    (h0 : ∀ x ≥ a, f x = 0 → 0 < deriv f x) (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ c ∈ Ioo a b, ∀ x ≥ a, SignType.sign (f x) = SignType.sign (x - c) := by
  have key : ∀ p ≥ a, 0 ≤ f p → ∀ q > p, 0 < f q := fun p hp h q hq => by
    have h1 : ∀ x ∈ Icc p (q + 1), 0 ≤ f x := fun x hx => neg_nonpos.1 <|
      image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -f x) (f' := fun x => -deriv f x)
        (B := fun _ => 0) (B' := fun _ => 0)
        (fun x hx => (hf x (hp.trans hx.1)).continuousAt.neg.continuousWithinAt)
        (fun x hx => (hf x (hp.trans hx.1)).hasDerivAt.neg.hasDerivWithinAt) (neg_nonpos.2 h)
        (fun x => hasDerivAt_const x 0)
        (fun x hx h2 => neg_neg_of_pos (h0 x (hp.trans hx.1) (neg_eq_zero.1 h2))) hx
    refine (h1 q ⟨hq.le, by linarith⟩).lt_of_ne fun h2 => (h0 q (hp.trans hq.le) h2.symm).ne' ?_
    refine IsLocalMin.deriv_eq_zero ?_
    filter_upwards [Ioo_mem_nhds hq (lt_add_one q)] with x hx
    rw [← h2]
    exact h1 x (Ioo_subset_Icc_self hx)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hab
    (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt) (mem_Ioo.2 ⟨ha, hb⟩)
  refine ⟨c, hc, fun x hx => ?_⟩
  rcases lt_trichotomy x c with h | rfl | h
  · rw [sign_neg (sub_neg.2 h), sign_neg (not_le.1 fun h1 => (key x hx h1 c h).ne' hc0)]
  · rw [hc0, sub_self]
  · rw [sign_pos (sub_pos.2 h), sign_pos (key c hc.1.le hc0.ge x h)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Smooth zeros.**  A smooth function of a number and of a point that grows with the number at
its zeros has one zero over each point, and it depends smoothly on the point. -/
theorem exists_contMDiff_zero {G : ℝ → X → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : ∀ t ≥ a, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X => G q.1 q.2) (t, x))
    (h0 : ∀ t ≥ a, ∀ x, G t x = 0 → 0 < deriv (fun t => G t x) t) (ha : ∀ x, G a x < 0)
    (hb : ∀ x, 0 < G b x) : ∃ τ : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ x, τ x ∈ Ioo a b) ∧
      ∀ t ≥ a, ∀ x, SignType.sign (G t x) = SignType.sign (t - τ x) := by
  have hd : ∀ t ≥ a, ∀ x, DifferentiableAt ℝ (fun t => G t x) t := fun t ht x =>
    ((hG t ht x).comp (f := fun t : ℝ => (t, x)) t
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
  choose τ hτ hs using fun x => exists_sign_eq_sign_sub (fun t ht => hd t ht x)
    (fun t ht => h0 t ht x) hab (ha x) (hb x)
  have hz : ∀ x, G (τ x) x = 0 := fun x =>
    sign_eq_zero_iff.1 ((hs x _ (hτ x).1.le).trans (by rw [sub_self, sign_zero]))
  refine ⟨τ, fun x => ?_, hτ, fun t ht x => hs x t ht⟩
  have hc : ∀ t ≥ a, ContinuousAt (G t) x := fun t ht =>
    ContinuousAt.comp (f := fun x : X => (t, x)) (hG t ht x).continuousAt (by fun_prop)
  refine Manifold.contMDiffAt_root (hG _ (hτ x).1.le x) (hd _ (hτ x).1.le x).hasDerivAt
    (h0 _ (hτ x).1.le x (hz x)).ne' (tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩)
    (Eventually.of_forall hz)
  · rcases lt_or_ge u a with h | h
    · exact Eventually.of_forall fun y => h.trans (hτ y).1
    · filter_upwards [(hc u h).eventually_lt_const (sign_eq_neg_one_iff.1
        ((hs x u h).trans (sign_neg (sub_neg.2 hu))))] with y hy
      exact sub_neg.1 (sign_eq_neg_one_iff.1 ((hs y u h).symm.trans (sign_neg hy)))
  · have h := (hτ x).1.le.trans hu.le
    filter_upwards [(hc u h).eventually_const_lt (sign_eq_one_iff.1
      ((hs x u h).trans (sign_pos (sub_pos.2 hu))))] with y hy
    exact sub_pos.1 (sign_eq_one_iff.1 ((hs y u h).symm.trans (sign_pos hy)))

end FurtherProofs.MonopoleKnot.Sides
