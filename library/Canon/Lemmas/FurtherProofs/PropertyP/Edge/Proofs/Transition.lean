/-
One function is exchanged for another next to the edge of a side, increasing along a field.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Signed
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Edge.LevelBound
import Canon.Lemmas.FurtherProofs.PropertyP.Edge.SlowStep

/-!
# Transitions at an edge

Let two functions increase along a field on the edge of a side, the second above the first where the
field enters the side and below it where the field leaves it.  Then a slow step in the height takes
the first, outside, to the second, inside, so that the result still increases along the field up to
the edge.

## Main results

* `FurtherProofs.PropertyP.exists_transition`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h f g : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rate of a transition. -/
theorem rateAlong_transition {χ : ℝ → ℝ} {x : N} (hχ : DifferentiableAt ℝ χ (h x))
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) :
    rateAlong X (fun y => f y + χ (h y) * (g y - f y)) x =
      (1 - χ (h x)) * rateAlong X f x + χ (h x) * rateAlong X g x +
        deriv χ (h x) * (rateAlong X h x * (g x - f x)) := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => χ (h y)) x := hχ.mdifferentiableAt.comp x hh
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -1 * f y) x :=
    mdifferentiableAt_const.mul hf
  have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => g y - f y) x := hg.sub hf
  have h3 : rateAlong X (fun y => g y - f y) x = rateAlong X g x - rateAlong X f x := by
    rw [show (fun y => g y - f y) = fun y => g y + -1 * f y from funext fun y => by ring,
      rateAlong_add X hg h2, rateAlong_mul X mdifferentiableAt_const hf, rateAlong_const]
    ring
  rw [rateAlong_add X (v := fun y => χ (h y) * (g y - f y)) hf (h1.mul h4),
    rateAlong_mul X h1 h4, h3, rateAlong_real_comp X hχ hh]
  ring

/-- **Transitions at an edge.** Next to the edge of a side there is a slow step in the height that
takes `f` to `g` such that the result increases along `X`, when both do and `g - f` has the sign of
the rate of the height on the edge. -/
theorem exists_transition (hh : Chartwise.IsCompactSide h)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hXf : ∀ x, h x = 0 → 0 < rateAlong X f x) (hXg : ∀ x, h x = 0 → 0 < rateAlong X g x)
    (hfg : ∀ x, h x = 0 → 0 ≤ rateAlong X h x * (g x - f x)) :
    ∃ O ∈ 𝓝ˢ {x | h x = 0}, ∀ η > 0, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ -η, χ t = 0) ∧ (∃ δ > 0, ∀ t, -δ ≤ t → χ t = 1) ∧
      ∀ x ∈ O, h x ≤ 0 → 0 < rateAlong X (fun y => f y + χ (h y) * (g y - f y)) x := by
  have hK := hh.isCompact_zeros
  have hsf := contMDiff_rateAlong hf hX
  have hsg := contMDiff_rateAlong hg hX
  obtain ⟨a, ha, hfa⟩ := hK.exists_forall_le' hsf.continuous.continuousOn hXf
  obtain ⟨b, hb, hgb⟩ := hK.exists_forall_le' hsg.continuous.continuousOn hXg
  obtain ⟨C, hC, hbound⟩ := exists_neg_mul_abs_le hh.contMDiff
    ((contMDiff_rateAlong hh.contMDiff hX).mul (hg.sub hf)) hK hh.regular hfg
  set c := min a b / 2
  have hc : 0 < c := by positivity
  have hca : c < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
  have hcb : c < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
  refine ⟨{x | c < rateAlong X f x ∧ c < rateAlong X g x ∧
      -(C * |h x|) ≤ rateAlong X h x * (g x - f x)}, ?_, fun η hη => ?_⟩
  · filter_upwards [(isOpen_lt continuous_const hsf.continuous).mem_nhdsSet.2
      fun x hx => hca.trans_le (hfa x hx),
      (isOpen_lt continuous_const hsg.continuous).mem_nhdsSet.2
      fun x hx => hcb.trans_le (hgb x hx), hbound] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨χ, hχs, hχ, hχ0, hχ1, hχd⟩ := exists_slowStep (ε := c / (C + 1)) (by positivity) hη
  refine ⟨χ, hχs, hχ, hχ0, hχ1, fun x ⟨h1, h2, h3⟩ hx => ?_⟩
  rw [rateAlong_transition (hχs.differentiable (by simp)).differentiableAt
    (hh.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))]
  obtain ⟨h4, h5⟩ := hχd (h x) hx
  have h6 : c < (1 - χ (h x)) * rateAlong X f x + χ (h x) * rateAlong X g x := by
    obtain ⟨h7, h8⟩ := hχ (h x)
    exact (lt_min h1 h2).trans_le
      (Convex.min_le_combo _ _ (sub_nonneg.2 h8) h7 (sub_add_cancel _ _))
  have h7 : -c ≤ deriv χ (h x) * (rateAlong X h x * (g x - f x)) :=
    calc -c ≤ -(C * (c / (C + 1))) := by
          rw [neg_le_neg_iff, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
      _ ≤ -(C * (-h x * deriv χ (h x))) := by gcongr
      _ = deriv χ (h x) * -(C * |h x|) := by rw [abs_of_nonpos hx]; ring
      _ ≤ _ := by gcongr
  linarith

end FurtherProofs.PropertyP

end
