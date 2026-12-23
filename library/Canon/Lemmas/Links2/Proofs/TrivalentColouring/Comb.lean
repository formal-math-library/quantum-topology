/-
Colourings of a polygon with paired sides and of combs.
-/
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Colouring
import Canon.Published2.TrivalentColouring
import Mathlib.Tactic.FinCases

/-!
# Colourings of a polygon and of combs

A colouring `Canon.Skein.LeadTerm.colourings band` gives a number to each band and to each boundary
between consecutive sides of a polygon, whose side `v` is an end of the band `band v`.  It is the
same as an admissible colouring of the comb with a tooth for each side, zero at both ends of the
spine, in which the teeth of the same band have the same colour.

## Main definitions and results

* `Published2.Links.TrivalentColouring.unfold`: a colouring of the bands as one of the comb.
* `Published2.Links.TrivalentColouring.colourings_eq_comap`: the colourings of the proofs are those
  that become official ones.
* `Published2.Links.TrivalentColouring.exists_unfold_eq_iff`: the official colourings that occur.
-/

namespace Published2.Links.TrivalentColouring

open Published2.TrivalentColouring

variable {κ : Type*} {n : ℕ} (band : Fin n → κ)

/-- The numbers of the boundaries between the sides as colours of the spine of the comb, and the
number of the band at each side as the colour of the tooth there. -/
def unfold : (κ ⊕ Fin (n + 1) → ℕ) →+ (Fin (n + 1) ⊕ Fin n → ℕ) :=
  AddMonoidHom.pi fun e => Pi.evalAddMonoidHom _ (e.elim Sum.inr fun v => Sum.inl (band v))

/-- **Colourings of a polygon are colourings of the comb.**  A system of numbers is a colouring in
the sense of the proofs exactly when it is, read on the comb, an official admissible colouring that
vanishes at both ends of the spine, for every pairing of the sides. -/
theorem colourings_eq_comap :
    Canon.Skein.LeadTerm.colourings band = (closedCombColourings n).comap (unfold band) := by
  ext c
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨fun v => ?_, h0, h1⟩
    obtain ⟨j, h2, h3, h4⟩ := h v
    refine ⟨fun i => ?_, (c (.inr v.castSucc) + c (.inl (band v)) - j), ?_⟩
    · fin_cases i <;> simp [unfold] <;> omega
    · simp [unfold]
      omega
  · rintro ⟨h, h0, h1⟩
    refine ⟨h0, h1, fun v => ?_⟩
    obtain ⟨h2, k, h3⟩ := h v
    have h4 := h2 0
    have h5 := h2 1
    have h6 := h2 2
    simp [unfold] at h3 h4 h5 h6
    exact ⟨k - c (.inr v.succ), by omega, by omega, by omega⟩

/-- The official colourings of the comb that come from a colouring in the sense of the proofs are
those in which teeth of the same band have the same colour. -/
theorem exists_unfold_eq_iff {σ : Fin (n + 1) ⊕ Fin n → ℕ} :
    (∃ c ∈ Canon.Skein.LeadTerm.colourings band, unfold band c = σ) ↔
      σ ∈ closedCombColourings n ∧ ∀ v w, band v = band w → σ (.inr v) = σ (.inr w) := by
  classical
  rw [colourings_eq_comap]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨hc, fun v w h => congrArg (fun k => c (.inl k)) h⟩
  · rintro ⟨hσ, h⟩
    obtain ⟨f, hf⟩ : ∃ f : κ → ℕ, ∀ v, f (band v) = σ (.inr v) :=
      ⟨fun k => if hk : ∃ v, band v = k then σ (.inr hk.choose) else 0, fun v =>
        (dif_pos ⟨v, rfl⟩).trans (h _ _ (⟨v, rfl⟩ : ∃ w, band w = band v).choose_spec)⟩
    have e : unfold band (Sum.elim f fun i => σ (.inl i)) = σ := by
      ext (i | v)
      · rfl
      · exact hf v
    exact ⟨_, show unfold band _ ∈ closedCombColourings n from e.symm ▸ hσ, e⟩

end Published2.Links.TrivalentColouring
