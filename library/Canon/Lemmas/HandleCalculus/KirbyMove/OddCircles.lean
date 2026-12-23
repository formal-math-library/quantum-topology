/-
A count of odd framed circles that does not change unless circles slide.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.Crossing
import Canon.Lemmas.HandleCalculus.KirbyMove.SlideData
import Mathlib.Data.ZMod.Basic

/-!
# Odd circles

`HandleCalculus.OddCircles.circles` are the framed circles with odd framing that link every
dotted circle evenly.  Isotopies keep their number, and so do the additions of cancelling pairs
and of unknots, given here by their conditions; a slide of one circle of the Hopf link over the
other changes it.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace HandleCalculus

namespace OddCircles

open KirbyDiagram

/-- The framed circles with odd framing that link every dotted circle evenly. -/
def circles (D : KirbyDiagram) : Set (Fin D.numComponents) :=
  {k | k ∉ D.dotted ∧ Odd (D.link.framing k) ∧ ∀ d ∈ D.dotted, ((D.link.toLink.sphereLinkingNumber k d : ℤ) : ZMod 2) = 0}

/-- The number of circles is kept by isotopies. -/
theorem ncard_circles_of_isIsotopic {D D' : KirbyDiagram} (h : D.IsIsotopic D') :
    (circles D').ncard = (circles D).ncard := by
  obtain ⟨e, ε, hi, hf, hd⟩ := h
  have hp : ∀ k l, ((D'.link.toLink.sphereLinkingNumber k l : ℤ) : ZMod 2) =
      ((D.link.toLink.sphereLinkingNumber (e k) (e l) : ℤ) : ZMod 2) := fun k l => by
    rw [← hi.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_reorient,
      Knot.Link.sphereLinkingNumber_sublink]
    have hs : ∀ c : Bool, ((bif c then (-1 : ℤ) else 1 : ℤ) : ZMod 2) = 1 := by
      intro c; cases c <;> decide
    simp [hs]
  rw [← Set.ncard_image_of_injective (circles D') e.injective]
  congr 1
  ext k
  obtain ⟨l, rfl⟩ := e.surjective k
  simp only [e.injective.mem_set_image, circles, mem_ofPred_eq, hd, hf, hp, e.forall_congr_left,
    e.apply_symm_apply]

/-- A cancelling pair keeps the number of circles: the new framed circle links the new dot
oddly and the old ones link it evenly. -/
theorem ncard_circles_of_pair {D D' : KirbyDiagram} {a b : Fin D'.numComponents}
    {ι : Fin D.numComponents ↪ Fin D'.numComponents} (hab : a ≠ b) (ha : a ∈ D'.dotted)
    (hb : b ∉ D'.dotted) (hι : range ι = {a, b}ᶜ)
    (hlink : D'.link.toLink.sublink ι = D.link.toLink)
    (hfr : ∀ k, D'.link.framing (ι k) = D.link.framing k)
    (hd : ∀ k, ι k ∈ D'.dotted ↔ k ∈ D.dotted)
    {Δ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΔ : IsSpanningDisc D'.link.toLink a Δ)
    (hmiss : ∀ k, k ≠ a → k ≠ b → ∀ t, D'.link.toLink k t ∉ Δ '' closedBall 0 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {s : ℝ} (hs : D'.link.toLink b s = Δ z)
    (honly : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, D'.link.toLink b t = Δ w → w = z)
    (htr : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D'.link.toLink b) s (1 : ℝ) ∉
      Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ z)) :
    (circles D').ncard = (circles D).ncard := by
  obtain ⟨hsm, -, himm, hbd⟩ := hΔ
  have hp : ∀ k l, ((D'.link.toLink.sphereLinkingNumber (ι k) (ι l) : ℤ) : ZMod 2) =
      ((D.link.toLink.sphereLinkingNumber k l : ℤ) : ZMod 2) := fun k l => by
    rw [← Knot.Link.sphereLinkingNumber_sublink, hlink]
  have hιa : ∀ k, ι k ≠ a ∧ ι k ≠ b := fun k => by
    have : ι k ∈ ({a, b} : Set _)ᶜ := hι ▸ mem_range_self k
    exact ⟨fun he => this (Or.inl he), fun he => this (Or.inr he)⟩
  have hpa : ∀ k, ((D'.link.toLink.sphereLinkingNumber (ι k) a : ℤ) : ZMod 2) = 0 := fun k => by
    rw [D'.link.toLink.sphereLinkingNumber_eq_zero_of_disc (ι k) a hsm hbd
      fun w hw ⟨t, ht⟩ => hmiss _ (hιa k).1 (hιa k).2 t ⟨w, hw, ht.symm⟩]
    simp
  rw [← Set.ncard_image_of_injective (circles D) ι.injective]
  congr 1
  ext k
  by_cases hk : k ∈ range ι
  · obtain ⟨l, rfl⟩ := hk
    rw [ι.injective.mem_set_image]
    refine and_congr (not_congr (hd l)) (and_congr (by rw [hfr]) ⟨fun h d hd' => ?_,
      fun h d hd' => ?_⟩)
    · rw [← hp]
      exact h _ ((hd d).2 hd')
    · by_cases hr : d ∈ range ι
      · obtain ⟨m, rfl⟩ := hr
        rw [hp]
        exact h m ((hd m).1 hd')
      · rw [hι, notMem_compl_iff] at hr
        rcases hr with rfl | rfl
        · exact hpa l
        · exact absurd hd' hb
  · refine iff_of_false (fun hm => ?_) fun ⟨l, _, hl⟩ => hk ⟨l, hl⟩
    rw [hι, notMem_compl_iff] at hk
    rcases hk with rfl | rfl
    · exact hm.1 ha
    · refine one_ne_zero (α := ZMod 2) ?_
      rw [← hm.2.2 a ha]
      rcases DiscCrossing.sphereLinkingNumber_eq_one_or_neg_one D'.link.toLink
        hab.symm hsm himm hbd hz hs honly htr with h1 | h1 <;> rw [h1] <;> decide

/-- An unknot addition keeps the number of circles. -/
theorem ncard_circles_of_unknot {D D' : KirbyDiagram} {a : Fin D'.numComponents}
    {ι : Fin D.numComponents ↪ Fin D'.numComponents} (ha : a ∉ D'.dotted)
    (hι : range ι = {a}ᶜ) (hlink : D'.link.toLink.sublink ι = D.link.toLink)
    (hfr : ∀ k, D'.link.framing (ι k) = D.link.framing k)
    (hd : ∀ k, ι k ∈ D'.dotted ↔ k ∈ D.dotted) (hfa : D'.link.framing a = 0) :
    (circles D').ncard = (circles D).ncard := by
  have hp : ∀ k l, ((D'.link.toLink.sphereLinkingNumber (ι k) (ι l) : ℤ) : ZMod 2) =
      ((D.link.toLink.sphereLinkingNumber k l : ℤ) : ZMod 2) := fun k l => by
    rw [← Knot.Link.sphereLinkingNumber_sublink, hlink]
  rw [← Set.ncard_image_of_injective (circles D) ι.injective]
  congr 1
  ext k
  by_cases hk : k ∈ range ι
  · obtain ⟨l, rfl⟩ := hk
    rw [ι.injective.mem_set_image]
    refine and_congr (not_congr (hd l)) (and_congr (by rw [hfr]) ⟨fun h d hd' => ?_,
      fun h d hd' => ?_⟩)
    · rw [← hp]
      exact h _ ((hd d).2 hd')
    · by_cases hr : d ∈ range ι
      · obtain ⟨m, rfl⟩ := hr
        rw [hp]
        exact h m ((hd m).1 hd')
      · rw [hι, notMem_compl_iff] at hr
        obtain rfl : d = a := hr
        exact absurd hd' ha
  · refine iff_of_false (fun hm => ?_) fun ⟨l, _, hl⟩ => hk ⟨l, hl⟩
    rw [hι, notMem_compl_iff] at hk
    obtain rfl : k = a := hk
    exact Int.not_odd_zero (hfa ▸ hm.2.1)

open MoveWitness in
/-- A slide changes the number: in the Hopf link with framings `1` and `0` one framing is odd,
after the slide both are. -/
theorem ncard_circles_framedHopf :
    (circles (framedHopf 1 0)).ncard = 1 ∧ (circles (framedHopfSlide 1 3)).ncard = 2 := by
  constructor
  · have : circles (framedHopf 1 0) = ({(0 : Fin 2)} : Set (Fin 2)) := by
      ext k
      change Fin 2 at k
      show (k ∉ (∅ : Set (Fin 2)) ∧ Odd (![(1 : ℤ), 0] k) ∧ ∀ d ∈ (∅ : Set (Fin 2)), _) ↔ k = 0
      fin_cases k <;> simp
    rw [this]
    exact Set.ncard_singleton _
  · have : circles (framedHopfSlide 1 3) = (Set.univ : Set (Fin 2)) := by
      ext k
      change Fin 2 at k
      show (k ∉ (∅ : Set (Fin 2)) ∧ Odd (![(1 : ℤ), 3] k) ∧ ∀ d ∈ (∅ : Set (Fin 2)), _) ↔ k ∈ univ
      fin_cases k <;> simp [show Odd (3 : ℤ) by decide]
    rw [this]
    exact (Set.ncard_univ (Fin 2)).trans (Nat.card_fin 2)

end OddCircles

end HandleCalculus

end
