/-
The half strips at the two ends of a strip.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UnitInterval

/-!
# The ends of a strip

A vertical strip of the plane consists of two half strips, also on a surface that is embedded in the
plane and contains the strip.

## Main results

* `FurtherNotions.exists_halfStrips`: the half strips.
-/

open scoped Topology NNReal
open Set Topology

namespace FurtherNotions

/-- A strip consists of two half strips with one side on each of its edges. -/
theorem exists_halfStrips {S : Type*} [TopologicalSpace S] {j : S → ℂ} (hj : IsEmbedding j)
    {a b : ℝ} (hab : a < b) (hr : {z : ℂ | z.re ∈ Icc a b} ⊆ range j) :
    ∃ V : Set (unitInterval × ℝ≥0 → S), V.Finite ∧
      (∀ v ∈ V, IsClosedEmbedding v ∧ range v ⊆ {x | (j x).re ∈ Icc a b} ∧
        v ⁻¹' {x | (j x).re = a} = {p | p.1 = 0} ∧ v ⁻¹' {x | (j x).re = b} = {p | p.1 = 1}) ∧
      IsCompact (closure ({x | (j x).re ∈ Icc a b} \ ⋃ v ∈ V, range v)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  -- the half strips in the plane
  let e : ∀ σ : ℝ, σ ≠ 0 → ℝ × ℝ ≃ₜ ℂ := fun σ hσ =>
    ((affineHomeomorph (b - a) a hba.ne').prodCongr (Homeomorph.mulRight₀ σ hσ)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph
  have hsub : IsClosedEmbedding (Prod.map Subtype.val Subtype.val : unitInterval × ℝ≥0 → ℝ × ℝ) :=
    isClosed_Icc.isClosedEmbedding_subtypeVal.prodMap isClosed_Ici.isClosedEmbedding_subtypeVal
  have key : ∀ σ : ℝ, σ ≠ 0 → ∃ v : unitInterval × ℝ≥0 → S, IsClosedEmbedding v ∧
      ∀ p, (j (v p)).re = (b - a) * p.1 + a ∧ (j (v p)).im = p.2 * σ := fun σ hσ => by
    have hw : ∀ p : unitInterval × ℝ≥0, (e σ hσ (Prod.map Subtype.val Subtype.val p)).re =
        (b - a) * p.1 + a ∧ (e σ hσ (Prod.map Subtype.val Subtype.val p)).im = p.2 * σ :=
      fun p => ⟨rfl, rfl⟩
    choose v hv using fun p : unitInterval × ℝ≥0 =>
      hr (show (e σ hσ (Prod.map Subtype.val Subtype.val p)).re ∈ Icc a b by
        rw [(hw p).1]
        exact ⟨by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩)
    refine ⟨v, .of_comp hj ((funext hv : j ∘ v = _) ▸
      ((e σ hσ).isClosedEmbedding.comp hsub)), fun p => ?_⟩
    rw [hv]
    exact hw p
  obtain ⟨u, hu, hu'⟩ := key 1 one_ne_zero
  obtain ⟨l, hl, hl'⟩ := key (-1) (by norm_num)
  have hedge : ∀ {v : unitInterval × ℝ≥0 → S} {σ : ℝ}, IsClosedEmbedding v →
      (∀ p, (j (v p)).re = (b - a) * p.1 + a ∧ (j (v p)).im = p.2 * σ) →
      IsClosedEmbedding v ∧ range v ⊆ {x | (j x).re ∈ Icc a b} ∧
        v ⁻¹' {x | (j x).re = a} = {p | p.1 = 0} ∧ v ⁻¹' {x | (j x).re = b} = {p | p.1 = 1} :=
    fun {v σ} h hv => by
      refine ⟨h, ?_, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩
        rw [mem_ofPred_eq, (hv p).1]
        exact ⟨by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩
      · ext p
        rw [mem_preimage, mem_ofPred_eq, (hv p).1, add_eq_right, mul_eq_zero, or_iff_right hba.ne']
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      · ext p
        rw [mem_preimage, mem_ofPred_eq, (hv p).1, ← eq_sub_iff_add_eq, mul_eq_left₀ hba.ne']
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine ⟨{u, l}, toFinite _, ?_, ?_⟩
  · rintro v (rfl | rfl)
    exacts [hedge hu hu', hedge hl hl']
  rw [sdiff_eq_empty.2 fun x hx => ?_, closure_empty]
  · exact isCompact_empty
  have hs : ((j x).re - a) / (b - a) ∈ unitInterval := by
    have := mem_ofPred.1 hx
    exact ⟨div_nonneg (by linarith [this.1]) hba.le, (div_le_one hba).2 (by linarith [this.2])⟩
  rw [biUnion_pair]
  rcases le_total 0 (j x).im with h | h
  · refine Or.inl ⟨(⟨_, hs⟩, ⟨(j x).im, h⟩), hj.injective (Complex.ext ?_ ?_)⟩
    · rw [(hu' _).1]
      field_simp
      ring
    · rw [(hu' _).2]
      exact mul_one _
  · refine Or.inr ⟨(⟨_, hs⟩, ⟨-(j x).im, neg_nonneg.2 h⟩), hj.injective (Complex.ext ?_ ?_)⟩
    · rw [(hl' _).1]
      field_simp
      ring
    · rw [(hl' _).2]
      show -(j x).im * -1 = _
      ring

end FurtherNotions
