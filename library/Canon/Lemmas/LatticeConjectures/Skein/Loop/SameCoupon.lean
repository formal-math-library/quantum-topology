/-
Squares that are the same coupon, and figures made of them.
-/
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Squares that are the same coupon

A change of the height of a square by an increasing bijection of the unit interval gives the same
coupon, and figures whose squares are the same coupons with the same colours have the same image.

## Main results

* `LatticeConjectures.Skein.isSameCoupon_of_height`: a change of the height.
* `LatticeConjectures.Skein.image_eq_of_sameCoupon`: figures with the same coupons.
-/

open CategoryTheory Set RibbonGraphB

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- A square with its height changed by an increasing function is the same coupon. -/
theorem isSameCoupon_of_height {X : Type*} {w w' : unitSquare → X} {σ : ℝ → ℝ}
    (hσ : StrictMonoOn σ (Icc 0 1)) (hc : ContinuousOn σ (Icc 0 1)) (h0 : σ 0 = 0)
    (h1 : σ 1 = 1) (hm : ∀ q : unitSquare, ((q : ℝ × ℝ).1, σ (q : ℝ × ℝ).2) ∈ unitSquare)
    (h : ∀ q : unitSquare, w' q = w ⟨_, hm q⟩) : IsSameCoupon w w' := by
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let f : unitSquare → unitSquare := fun q => ⟨_, hm q⟩
  have hinj : Function.Injective f := fun q q' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext e₁ (hσ.injOn q.2.2 q'.2.2 e₂))
  have hsurj : Function.Surjective f := fun q => by
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc zero_le_one hc
      (show (q : ℝ × ℝ).2 ∈ Icc (σ 0) (σ 1) by rw [h0, h1]; exact q.2.2)
    exact ⟨⟨((q : ℝ × ℝ).1, y), q.2.1, hy⟩, Subtype.ext (Prod.ext rfl e)⟩
  have hcont : Continuous (Equiv.ofBijective f ⟨hinj, hsurj⟩) :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (hc.comp_continuous (continuous_snd.comp continuous_subtype_val) fun q => q.2.2)).subtype_mk _
  refine ⟨hcont.homeoOfEquivCompactToT2, h, fun q => ?_, fun q q' _ _ hle => hle⟩
  have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  change (σ (q : ℝ × ℝ).2 = 0 ↔ _) ∧ (σ (q : ℝ × ℝ).2 = 1 ↔ _)
  constructor
  · exact ⟨fun e => hσ.injOn q.2.2 hl (e.trans h0.symm), fun e => by rw [e, h0]⟩
  · exact ⟨fun e => hσ.injOn q.2.2 hr (e.trans h1.symm), fun e => by rw [e, h1]⟩

/-- Figures with the same curves, whose squares are the same coupons with the same colours,
have the same image. -/
theorem image_eq_of_sameCoupon {C : Type u} [Category.{v} C] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (ψ : ℝ × ℝ × ℝ → M) {T T' : Figure C}
    (h : T.1 = T'.1) (h' : ∀ w ∈ T.2, ∃ w' ∈ T'.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1)
    (h'' : ∀ w ∈ T'.2, ∃ w' ∈ T.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) :
    Figure.image I ψ T = Figure.image I ψ T' := by
  refine Prod.ext (by simp [Figure.image, h]) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨w₀, hw₀, e, hs⟩
    obtain ⟨w₁, hw₁, e', hs'⟩ := h' w₀ hw₀
    exact ⟨w₁, hw₁, e.trans e', (hs'.symm.comp_left ψ).trans hs⟩
  · rintro ⟨w₀, hw₀, e, hs⟩
    obtain ⟨w₁, hw₁, e', hs'⟩ := h'' w₀ hw₀
    exact ⟨w₁, hw₁, e.trans e', (hs'.symm.comp_left ψ).trans hs⟩

end LatticeConjectures.Skein
