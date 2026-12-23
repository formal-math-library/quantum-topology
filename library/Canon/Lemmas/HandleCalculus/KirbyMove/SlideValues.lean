/-
Values and non-examples for the slides of Kirby diagrams.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.KirbyMove.OddCircles

/-!
# Values and non-examples for slides

* `HandleCalculus.MoveWitness.not_isSlide_dotHopf_of_ne`: the framed circle of the dotted Hopf
  link gets the framing `a + 2` or `a - 2` when it passes across the dot, and no other.
* `HandleCalculus.MoveWitness.isSlide_dottedFramed_iff`: a slide of a dotted circle over another
  leaves the framing of a framed circle as it was.
* `HandleCalculus.OddCircles`: the framed circles with odd framing that link every dotted circle
  evenly; isotopies, cancelling pairs and unknot additions keep their number, and a slide of one
  circle of the Hopf link over the other changes it.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace HandleCalculus

open KirbyDiagram

namespace MoveWitness

/-- Passing across the dot changes the framing by `2` or `-2`, the double linking number. -/
theorem not_isSlide_dotHopf_of_ne (a b : ℤ) (hb : b ≠ a + 2) (hb' : b ≠ a - 2) :
    ¬ (dotHopf a).IsSlide (dotHopfSlide b) := by
  rintro ⟨e, i, j, hd, ⟨hi, h⟩ | ⟨hij, hi, hj, -⟩⟩
  · change Fin 2 ≃ Fin 2 at e
    change Fin 2 at i j
    change (({(0 : Fin 2)} : Set (Fin 2))) = e '' {(0 : Fin 2)} at hd
    rw [Set.image_singleton, Set.singleton_eq_singleton_iff] at hd
    obtain rfl : i = 1 := by
      have : i ≠ 0 := hi
      omega
    obtain rfl : j = 0 := by
      have : (1 : Fin 2) ≠ j := h.1
      omega
    have he : e 1 = 1 := by
      have : e 1 ≠ e 0 := e.injective.ne (by decide)
      omega
    obtain ⟨-, -, ε, T, c, -, -, -, -, -, -, hf⟩ := h
    erw [he] at hf
    rcases Kirby.sphereLinkingNumber_reorient_complexHopf ε 1 0 (by decide) with h1 | h1
    · erw [h1] at hf
      change b = a + 0 + 2 * 1 at hf
      exact hb (by linarith)
    · erw [h1] at hf
      change b = a + 0 + 2 * -1 at hf
      exact hb' (by linarith)
  · exact hij (Set.subsingleton_singleton hi hj)

/-- A dotted slide keeps the framing of the circle that stands by, and allows no other. -/
theorem isSlide_dottedFramed_iff (f g : ℤ) :
    (dottedFramed f).IsSlide (dottedFramedSlide g) ↔ g = f := by
  constructor
  · rintro ⟨e, i, j, hd, h⟩
    change Fin 3 ≃ Fin 3 at e
    change Fin 3 at i j
    change ({(1 : Fin 3), 2} : Set (Fin 3)) = e '' {(1 : Fin 3), 2} at hd
    have h0 : (0 : Fin 3) ∉ ({(1 : Fin 3), 2} : Set (Fin 3)) := by simp
    have he : e 0 = 0 := by
      have hn : e 0 ∉ ({(1 : Fin 3), 2} : Set (Fin 3)) := by
        rw [hd, e.injective.mem_set_image]
        exact h0
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
      omega
    rcases h with ⟨hi, h⟩ | ⟨-, hi, -, hk, -⟩
    · obtain rfl : i = 0 := by
        have hn : ¬ (i = 1 ∨ i = 2) := hi
        omega
      obtain ⟨hj, -, ε, T, c, -, -, -, -, -, -, hf⟩ := h
      erw [he] at hf
      erw [Knot.Link.sphereLinkingNumber_reorient] at hf
      have hlk : SlideWitness.circles.sphereLinkingNumber 0 j = 0 :=
        (SlideWitness.start Set.univ).sphereLinkingNumber_eq_zero_of_mem_dotted
          (i := (0 : Fin 3)) (j := j) trivial trivial
      erw [hlk] at hf
      have hfj : (dottedFramed f).link.framing j = 0 := by
        fin_cases j
        · exact absurd rfl hj
        · rfl
        · rfl
      rw [hfj] at hf
      change g = f + 0 + 2 * _ at hf
      simpa using hf
    · have h1 := (hk (0 : Fin 3) fun h => h0 (h ▸ hi)).2
      erw [he] at h1
      exact h1
  · rintro rfl
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      SlideWitness.slide_data {(1 : Fin 3), 2}
    refine ⟨Equiv.refl _, (1 : Fin 3), (2 : Fin 3), (Set.image_id _).symm,
      Or.inr ⟨fun h : (1 : Fin 3) = 2 => absurd h (by decide), Or.inl rfl, Or.inr rfl,
        fun k hk => ⟨h1 k hk, rfl⟩, SlideWitness.tube, SlideWitness.band,
        SlideWitness.flatCap, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- The second circle slides over the first and gets the framing `a + k + 2`. -/
theorem isSlide_framedHopf (k a : ℤ) :
    (framedHopf k a).IsSlide (framedHopfSlide k (a + k + 2)) :=
  ⟨Equiv.refl _, (1 : Fin 2), (0 : Fin 2), (Set.image_id _).symm,
    Or.inl ⟨fun h => h.elim, isHandleSlideAt_framedHopf k a⟩⟩

end MoveWitness

namespace OddCircles

/-- A cancelling pair keeps the number of circles. -/
theorem ncard_circles_of_isCancellingPair {D D' : KirbyDiagram} (h : D.IsCancellingPair D') :
    (circles D').ncard = (circles D).ncard := by
  obtain ⟨a, b, ι, hab, ha, hb, hι, hlink, hfr, hd, Δ, hΔ, hmiss, z, hz, s, hs, honly, htr⟩ := h
  exact ncard_circles_of_pair hab ha hb hι hlink hfr hd hΔ hmiss hz hs honly htr

/-- An unknot addition keeps the number of circles. -/
theorem ncard_circles_of_isUnknotAddition {D D' : KirbyDiagram} (h : D.IsUnknotAddition D') :
    (circles D').ncard = (circles D).ncard := by
  obtain ⟨a, ι, ha, hι, hlink, hfr, hd, hfa, -⟩ := h
  exact ncard_circles_of_unknot ha hι hlink hfr hd hfa

end OddCircles

end HandleCalculus

end
