/-
Framed tangles of intervals with prescribed framing numbers.
-/
import Canon.Lemmas.FurtherTheory.StringLinkFraming
import Canon.Lemmas.Tangle.FramingClass

/-!
# Tangles with framing numbers are framed tangles

On a tangle of intervals that has a framing, every family of integers is the family of the
framing numbers of a framing, unique up to isotopy with fixed end points. So a framed tangle of
intervals is, up to isotopy fixing the tangle, the same as a tangle with framing numbers, as the
framed Kontsevich integral takes it.
-/

noncomputable section

namespace FurtherTheory.StringLinkFraming

variable {m : ℕ}

/-- On a tangle of intervals that has a framing, every family of integers is the family of the
framing numbers of a framing, and two such framings are isotopic with fixed end points. -/
theorem exists_framed_with_numbers (T : TangleB m 0)
    (hT : ∀ i, ((deriv (T.arc i) 0).1 ≠ 0 ∨ (deriv (T.arc i) 0).2.2 ≠ 0) ∧
      ((deriv (T.arc i) 1).1 ≠ 0 ∨ (deriv (T.arc i) 1).2.2 ≠ 0)) (w : Fin m → ℤ) :
    ∃ F : FramedTangleB m 0, F.toTangleB = T ∧ (∀ i, F.framingNumber i = w i) ∧
      ∀ G : FramedTangleB m 0, G.toTangleB = T → (∀ i, G.framingNumber i = w i) →
        F.FixedEndIsotopic G := by
  obtain ⟨F₀, hF₀⟩ := (exists_framed_iff T).2 hT
  obtain ⟨F, hF, -, hn⟩ := F₀.exists_framingNumber_eq w
  refine ⟨F, hF.trans hF₀, hn, fun G hG hGn => ?_⟩
  exact FramedTangleB.fixedEndIsotopic_of_framingNumber_eq ((hF.trans hF₀).trans hG.symm)
    (fun j => j.elim0) fun i => by rw [hn i, hGn i]

end FurtherTheory.StringLinkFraming

end
