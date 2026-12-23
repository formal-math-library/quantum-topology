/-
Linking numbers of offsets of curves along fields.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.LinkingHomology
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Linking numbers of offsets

Curves separated by a convex set do not link, and the linking number of two offsets of curves
along fields depends only on the order of the offsets, as long as offsets by different amounts do
not meet.

## Main results

* `Knot.AlexanderOne.Chain.curveLinkingNumber_eq_zero_of_convex`
* `Knot.AlexanderOne.Chain.curveLinkingNumber_offset_eq`
* `Knot.AlexanderOne.Chain.curveLinkingNumber_symm`
-/

open scoped ContDiff
open Set Real Function

noncomputable section

namespace Knot.AlexanderOne.Chain

variable {α β u v : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Disjoint curves link symmetrically. -/
theorem curveLinkingNumber_symm (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hne : ∀ s t, α s ≠ β t) : curveLinkingNumber α β = curveLinkingNumber β α := by
  rw [curveLinkingNumber, curveLinkingNumber,
    linkingIntegral_symm (hα.of_le (WithTop.coe_le_coe.2 le_top))
      (hβ.of_le (WithTop.coe_le_coe.2 le_top)) hne]

/-- A curve in a convex set does not link a curve that avoids the set. -/
theorem curveLinkingNumber_eq_zero_of_convex {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : Convex ℝ K) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hpα : Periodic α (2 * π)) (hpβ : Periodic β (2 * π)) (hin : ∀ s, α s ∈ K)
    (hout : ∀ t, β t ∉ K) : curveLinkingNumber α β = 0 := by
  set g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r s =>
    (1 - smoothTransition r) • α s + smoothTransition r • α 0
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2 :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul
      (hα.comp contDiff_snd)).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
  have h := linkingIntegral_eq_of_contDiff_family (g₁ := g) (g₂ := fun _ => β)
    (hg.of_le (WithTop.coe_le_coe.2 le_top))
    ((hβ.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top))
    (fun r s => by simp [g, hpα s]) (fun _ => hpβ)
    (fun r s t h => hout t (h ▸ hK (hin s) (hin 0) (sub_nonneg.2 (smoothTransition.le_one r))
      (smoothTransition.nonneg r) (sub_add_cancel 1 _))) 0 1
  simp only [g, smoothTransition.zero, smoothTransition.one, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add] at h
  have h0 := linkingIntegral_symm (c₁ := β) (c₂ := fun _ => α 0)
    (hβ.of_le (WithTop.coe_le_coe.2 le_top)) contDiff_const fun t _ he => hout t (he ▸ hin 0)
  rw [curveLinkingNumber, h, ← h0, linkingIntegral_const_right, zero_div, round_zero]

/-- The linking number of two offsets depends only on their order, if offsets by different amounts
do not meet. -/
theorem curveLinkingNumber_offset_eq (hα : ContDiff ℝ ∞ α) (hu : ContDiff ℝ ∞ u)
    (hβ : ContDiff ℝ ∞ β) (hv : ContDiff ℝ ∞ v) (hpα : Periodic α (2 * π))
    (hpu : Periodic u (2 * π)) (hpβ : Periodic β (2 * π)) (hpv : Periodic v (2 * π)) {η : ℝ}
    (hdis : ∀ a ∈ Icc (-η) η, ∀ b ∈ Icc (-η) η, a < b →
      ∀ s t, α s + a • u s ≠ β t + b • v t)
    {a b a' b' : ℝ} (ha : a ∈ Icc (-η) η) (hb : b ∈ Icc (-η) η) (ha' : a' ∈ Icc (-η) η)
    (hb' : b' ∈ Icc (-η) η) (hab : a < b) (hab' : a' < b') :
    curveLinkingNumber (fun s => α s + a • u s) (fun t => β t + b • v t) =
      curveLinkingNumber (fun s => α s + a' • u s) (fun t => β t + b' • v t) := by
  set g : ℝ → ℝ → ℝ → ℝ := fun x x' r => (1 - smoothTransition r) * x + smoothTransition r * x'
  have hmem : ∀ {x x'}, x ∈ Icc (-η) η → x' ∈ Icc (-η) η → ∀ r, g x x' r ∈ Icc (-η) η :=
    fun hx hx' r => (convex_Icc _ _) hx hx' (sub_nonneg.2 (smoothTransition.le_one r))
      (smoothTransition.nonneg r) (sub_add_cancel 1 _)
  have hlt : ∀ r, g a a' r < g b b' r := fun r => by
    have h0 := smoothTransition.nonneg r
    have h1 := smoothTransition.le_one r
    show (1 - smoothTransition r) * a + _ < (1 - smoothTransition r) * b + _
    rcases h0.eq_or_lt with e | e
    · rw [← e]; linarith
    · have e1 := mul_lt_mul_of_pos_left hab' e
      have e2 := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 h1)
      linarith
  have hg : ∀ x x', ContDiff ℝ ∞ fun p : ℝ × ℝ => g x x' p.1 := fun x x' =>
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_const).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have h := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun r s => α s + g a a' r • u s) (g₂ := fun r t => β t + g b b' r • v t)
    (((hα.comp contDiff_snd).add ((hg a a').smul (hu.comp contDiff_snd))).of_le
      (WithTop.coe_le_coe.2 le_top))
    (((hβ.comp contDiff_snd).add ((hg b b').smul (hv.comp contDiff_snd))).of_le
      (WithTop.coe_le_coe.2 le_top))
    (fun r s => by simp [hpα s, hpu s]) (fun r t => by simp [hpβ t, hpv t])
    (fun r s t => hdis _ (hmem ha ha' r) _ (hmem hb hb' r) (hlt r) s t) 0 1
  simp only [g, smoothTransition.zero, smoothTransition.one, sub_zero, one_mul, zero_mul,
    add_zero, sub_self, zero_add] at h
  rw [curveLinkingNumber, curveLinkingNumber, h]

end Knot.AlexanderOne.Chain
