/-
Tracing normal curves: the forced pairings of the proofs and the official arcs.
-/
import Canon.Lemmas.Surface.NormalRealisation.Chords
import Canon.Lemmas.Surface.VertexSlide.Defs
import Canon.Published2.NormalCurve.Tracing

/-!
# Tracing normal curves

The proofs describe the arcs of a normal curve in a triangle by the numbers of its points on the
sides, the official notions by its corner numbers.  With the side numbers of the corner numbers both
join the same points, and so the steps by which the curve is traced agree.

## Main results

* `Published2.Links.NormalCurve.sideNumber_eq`: the side numbers;
* `Published2.Links.NormalCurve.isForcedPair_iff_isArc`: the arcs;
* `Published2.Links.NormalCurve.isItineraryStep_iff_isStep`: the steps.
-/

namespace Published2.Links.NormalCurve

open Published2.NormalCurve

/-- **Side numbers.**  The numbers of points on the sides are computed in the same way. -/
theorem sideNumber_eq : Surface.sideNumber = sideNumber :=
  rfl

/-- **Arcs.**  For the side numbers of corner numbers the forced pairing of the proofs joins the
ends of the official arcs, read in either direction. -/
theorem isForcedPair_iff_isArc (c : Fin 3 → ℕ) (k l : Fin 3) (r r' : ℕ) :
    Surface.IsForcedPair (sideNumber c) k r l r' ↔ IsArc c (k, r) (l, r') := by
  have h3 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have h3' : k + 1 + 2 = k := by fin_cases k <;> rfl
  have h4 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  simp only [Surface.IsForcedPair, sideNumber, IsArc, h3, h4, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · exact ⟨k + 1, r', by omega, r, by rw [h3']; omega, .inr ⟨⟨h3'.symm, rfl⟩, rfl, rfl⟩⟩
    · exact ⟨k, r, by omega, r', by rw [h3]; omega, .inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
  · rintro ⟨v, x, hx, y, hxy, ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨hk, rfl⟩, rfl, rfl⟩⟩
    · rw [h3] at hxy
      exact .inr ⟨rfl, by omega, by omega⟩
    · obtain rfl : l = k + 1 := by subst hk; fin_cases l <;> rfl
      rw [h3'] at hxy
      exact .inl ⟨rfl, by omega, by omega⟩

/-- **Steps.**  If the numbers of points on the sides are the side numbers of corner numbers, then
an itinerary step of the proofs is an official step. -/
theorem isItineraryStep_iff_isStep {F E : Type*} (side : F → Fin 3 → E) (c : F → Fin 3 → ℕ)
    (P Q : F × Fin 3 × ℕ) :
    Surface.IsItineraryStep side (fun f => sideNumber (c f)) P Q ↔ IsStep side c P Q := by
  simp only [Surface.IsItineraryStep, IsStep, isForcedPair_iff_isArc]
  exact exists₂_congr fun b r => and_congr Iff.rfl <| and_congr ne_comm <|
    and_congr eq_comm <| by rw [add_comm Q.2.2 r]

end Published2.Links.NormalCurve
