/-
Sign framed data.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Circle

/-!
# Sign framed data

Levelled rectilinear data are isotopic to levelled rectilinear data whose normal fields cross all
lines, circle by circle (`Knot.SpineModel.exists_framed`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail}

/-- **Levelled rectilinear data may be made sign framed.** -/
theorem exists_framed (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (he : IsEmbedded g a d) (hl : IsLevelled g a d r) :
    ∃ δ' d' r', IsWindow g a δ' ∧ IsRectilinear g a δ' d' r' ∧ IsLevelled g a d' r' ∧
      IsSignFramed g d' r' ∧
      SpineIsotopic g a (realise g a δ d) (realise g a δ' d') := by
  have key : ∀ n ≤ 2 * g, ∃ d' r', IsRectilinear g a δ d' r' ∧ IsLevelled g a d' r' ∧
      IsEmbedded g a d' ∧ SpineIsotopic g a (realise g a δ d) (realise g a δ d') ∧
      ∀ k < n, ∀ θ, Framing.FramedAt d' r' k θ := fun n hn => by
    induction n with
    | zero =>
      exact ⟨d, r, h, hl, he, spineIsotopic_realise_mono hr hδ hδ.1 le_rfl h.data he,
        fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ n ih =>
      obtain ⟨d₁, r₁, h₁, hl₁, he₁, hi₁, hf₁⟩ := ih (by omega)
      obtain ⟨d₂, r₂, S, hf₂⟩ := Framing.exists_circle_framed hr hδ h₁ hl₁ he₁ (k := n) (by omega)
      refine ⟨d₂, r₂, S.rect, S.levelled, S.embedded, hi₁.trans S.isotopic, fun k hk θ => ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact hf₂ θ
      · obtain ⟨e1, -, e3⟩ := S.other k hlt.ne
        rw [Framing.FramedAt, e1, e3]
        exact hf₁ k hlt θ
  obtain ⟨d', r', h', hl', -, hi, hf⟩ := key (2 * g) le_rfl
  exact ⟨δ, d', r', hδ, h', hl', ⟨fun k hk q θ hθ => (hf k hk θ).1 q hθ,
    fun k hk q θ hθ => (hf k hk θ).2 q hθ⟩, hi⟩

end Knot.SpineModel

end
