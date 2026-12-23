/-
Sequences of half twists of an open book with strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.InnerPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TubePage
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Sequences of half twists

A half twist of an open book off its strips adds one strip.  The old and the new book have a common
inner page, which the old strips cross, and the circles of the new strip meet only once.  This is
all that the comparison of the diagrams of the two books uses.

## Main definitions

* `FurtherProofs.ContactClass.AddsStrip o w T ρ F T' ρ' F'`: the second book has one strip more
  than the first.
* `FurtherProofs.ContactClass.HalfTwists o w T ρ δ F T' ρ' δ' F'`: such steps lead from the first
  book to the second.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The open book with the strips `F'` has one strip more than the one with the strips `F`: the old
strips are the same up to their parameters.  The page of the first book off thin tubes about the
binding is an inner page of both, and for some turn of the pages of the second book the circles of
the last strip have only one crossing. -/
structure AddsStrip (o : Manifold.Orientation (𝓡 3) M) (w : M) {n n' d : ℕ}
    {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} (T : Knot.Tube L) (ρ : M → ℂ)
    (F : Fin d → ℝ × ℝ → M) (T' : Knot.Tube L') (ρ' : M → ℂ) (F' : Fin (d + 1) → ℝ × ℝ → M) :
    Prop where
  /-- The old strips. -/
  exists_castSucc_eq : ∀ i : Fin d, ∃ q : ℝ → ℝ, Continuous q ∧ StrictMono q ∧ q 0 = 0 ∧ q 1 = 1 ∧
    q (1 / 2) = 1 / 2 ∧ ∀ p, F' i.castSucc p = F i (q p.1, p.2)
  /-- The common page. -/
  exists_isInnerPage : ∃ r ∈ Ioo (0 : ℝ) (1 / 2), w ∈ tubePage T ρ r ∧
    (∀ᶠ x in 𝓝ˢ (closure (tubePage T ρ (r / 2))), ρ' x = ρ x) ∧
    ∀ r' ∈ ({r, r / 2} : Set ℝ), ∀ c : ℝ, |c| < 1 / 4 → ∃ σ : Fin d → ℝ → ℝ,
      IsInnerPage L ρ (fun i => contactStrip c (F i)) id σ (tubePage T ρ r') ∧
      IsInnerPage L' ρ' (fun i => contactStrip c (F' i)) Fin.castSucc σ (tubePage T ρ r') ∧
      ∀ i, EqOn (innerStrip (contactStrip c (F' i.castSucc)) (σ i))
        (innerStrip (contactStrip c (F i)) (σ i)) FloerAnalysis.Contact.closedStrip
  /-- The only crossing of the circles of the last strip. -/
  exists_isTurnedBook : ∃ H, IsTurnedBook o T' ρ' H ∧ ∀ c : ℝ, |c| < 1 / 4 →
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      H (2 * Real.pi) (F' (Fin.last d) (s, climb s)) ≠ F' (Fin.last d) (t, stripHeight c)

/-- The old strips have the same points. -/
theorem AddsStrip.image_castSucc {o : Manifold.Orientation (𝓡 3) M} {w : M} {n n' d : ℕ}
    {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {ρ : M → ℂ}
    {F : Fin d → ℝ × ℝ → M} {T' : Knot.Tube L'} {ρ' : M → ℂ} {F' : Fin (d + 1) → ℝ × ℝ → M}
    (h : AddsStrip o w T ρ F T' ρ' F') (i : Fin d) (V : Set ℝ) :
    F' i.castSucc '' (Icc 0 1 ×ˢ V) = F i '' (Icc 0 1 ×ˢ V) := by
  obtain ⟨q, hqc, hq, h0, h1, -, hF⟩ := h.exists_castSucc_eq i
  refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨(q p.1, p.2), ⟨⟨h0 ▸ hq.monotone hp.1.1,
    h1 ▸ hq.monotone hp.1.2⟩, hp.2⟩, (hF p).symm⟩) ?_
  rintro _ ⟨⟨s, u⟩, hp, rfl⟩
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hqc.continuousOn
    (show s ∈ Icc (q 0) (q 1) by rw [h0, h1]; exact hp.1)
  exact ⟨(t, u), ⟨ht, hp.2⟩, hF _⟩

/-- Half twists off the strips and off the point `w` lead from the open book with the strips `F` to
the one with the strips `F'`.  The old strips keep their numbers. -/
inductive HalfTwists (o : Manifold.Orientation (𝓡 3) M) (w : M) :
    ∀ {n d n' d' : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} (_ : Knot.Tube L)
      (_ : M → ℂ) (_ : ℝ) (_ : Fin d → ℝ × ℝ → M) (_ : Knot.Tube L') (_ : M → ℂ) (_ : ℝ)
      (_ : Fin d' → ℝ × ℝ → M), Prop
  | refl {n d : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
      (F : Fin d → ℝ × ℝ → M) : HalfTwists o w T ρ δ F T ρ δ F
  | head {n d n₁ n' d' : ℕ} {L : Knot.Link (𝓡 3) M n} {L₁ : Knot.Link (𝓡 3) M n₁}
      {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}
      {T₁ : Knot.Tube L₁} {ρ₁ : M → ℂ} {δ₁ : ℝ} {F₁ : Fin (d + 1) → ℝ × ℝ → M} {T' : Knot.Tube L'}
      {ρ' : M → ℂ} {δ' : ℝ} {F' : Fin d' → ℝ × ℝ → M} (h : AddsStrip o w T ρ F T₁ ρ₁ F₁)
      (hB : IsStripBook o T₁ ρ₁ δ₁ F₁) (hw : w ∈ openPage L₁ ρ₁)
      (hwF : ∀ i, w ∉ F₁ i '' (Icc 0 1 ×ˢ Icc (-1) 1))
      (h' : HalfTwists o w T₁ ρ₁ δ₁ F₁ T' ρ' δ' F') : HalfTwists o w T ρ δ F T' ρ' δ' F'

end FurtherProofs.ContactClass

end
