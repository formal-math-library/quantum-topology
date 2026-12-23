/-
Diagrams of labelled closed braids with named and directed components.
-/
import Canon.Lemmas.FoamCategories.Kirby.Proofs.BandSum.RedirectedWords
import Canon.Lemmas.FoamCategories.Kirby.Proofs.BandSum.SlideLines
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Link

/-!
# Diagrams of labelled closed braids

A diagram of a framed link whose components have names is, after some components are reversed and an
isotopy to a labelled closed braid, a closed word of crossings on a line of named ends.

## Main definitions and results

* `Canon.BraidGroup.closedWord`
* `Canon.BraidGroup.IsLabelledClosure.wordIsotopic_closedWord`,
  `Canon.BraidGroup.IsLabelledClosure.plainIsotopic_closedWord`
* `Canon.BraidGroup.IsLabelledClosure.selfWrithe_closedWord`
-/

namespace Canon

namespace SlicedTangle

/-- Strands that are reversed and renamed along `e`, and then reversed again. -/
theorem map_redirect_colourStrands_redirect {κ κ' κ'' : Type}
    (d : SlicedTangle κ (NoCoupon κ) [] []) (ρ : κ → Bool) (e : κ ≃ κ') (g : κ → κ'') :
    ((d.redirect _root_.id ρ).colourStrands e : SlicedTangle κ' (NoCoupon κ') [] []).slices.map
      (Slice.redirect (fun x => g (e.symm x)) fun x => ρ (e.symm x)) =
        d.slices.map (Slice.colourStrands g) := by
  show (((d.slices.map (Slice.redirect _root_.id ρ)).map (Slice.colourStrands e)).map _) = _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, ← Slice.redirect_false, Slice.redirect_redirect]
  congr 1 <;>
    funext k <;>
    simp

end SlicedTangle

namespace BraidGroup

open SlicedTangle BraidWord BraidLine CableFormula

variable {κ : Type} {n : ℕ} {w : BraidWord (n + 1)} {F : SpatialFramedLink}
  {f : Fin (n + 1) → Fin F.numComponents}

/-- The closed word of a labelled closed braid, read from the other side, in which the strands of
the component `k` have the end `τ k`. -/
def closedWord {m : ℕ} (τ : Fin m → TangleEnd κ) (f : Fin (n + 1) → Fin m) (w : BraidWord (n + 1)) :
    List (Slice κ (NoCoupon κ)) :=
  rightClosure ((List.ofFn (f ∘ Fin.rev)).map τ) (natSlices ((List.ofFn (f ∘ Fin.rev)).map τ)
    (natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))))

/-- A closed word on a line of labels, with new colours and directions, is the closed word on the
line of the new ends. -/
theorem map_redirect_closeUp {κ' : Type} (g : κ' → κ) (σ : κ' → Bool) {c : Fin (n + 1) → κ'}
    {v : BraidWord (n + 1)} (h : topColours c v = c) :
    (closeUp (cutClosure (Coupon := NoCoupon κ') c v h)).slices.map (Slice.redirect g σ) =
      rightClosure ((List.ofFn c).map fun k => (g k, !σ k))
        (natSlices ((List.ofFn c).map fun k => (g k, !σ k)) (natLetters v)) := by
  have hend : redirectEnd g σ ∘ (·, true) = fun k => (g k, !σ k) := by
    funext k
    simp [redirectEnd]
  have hword : natSlices (Coupon := NoCoupon κ') (upEnds c) (natLetters v) = wordSlices c v :=
    (wordSlices_eq_natSlices v c).1.symm
  rw [← hend, ← List.map_map, ← upEnds_eq_map, ← map_redirect_natSlices,
    ← map_redirect_rightClosure, hword]
  simp [slices_closeUp_cutClosure, rightClosure]

private theorem wordIsotopic_redirect (hf : IsLabelledClosure (ofWord w) F f)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (g : Fin F.numComponents → κ) (σ : Fin F.numComponents → Bool) :
    WordIsotopic [] [] (d.slices.map (Slice.redirect g σ))
      (closedWord (fun k => (g k, !σ k)) f w) := by
  obtain ⟨w', hw', hc', hdw'⟩ := hf.exists_isNumberedDiagram
  rw [closedWord, ← map_redirect_closeUp g σ hf.topColours_rev]
  exact (WordIsotopic.trans ⟨d.isPath, _, hd.equivalent hdw'⟩
    (BraidWord.wordIsotopic_closeUp (f ∘ Fin.rev) hw' hc' hf.topColours_rev)).redirect g σ

variable {A : SpatialFramedLink} {ρ : Fin A.numComponents → Bool}
  {e : Fin A.numComponents ≃ Fin F.numComponents}
  {d : SlicedTangle (Fin A.numComponents) (NoCoupon (Fin A.numComponents)) [] []}

/-- A diagram of a framed link is the closed word of the closed braid to which the link is isotopic
after some components are reversed. -/
theorem IsLabelledClosure.wordIsotopic_closedWord (hf : IsLabelledClosure (ofWord w) F f)
    (hd : d.IsNumberedDiagram) (h : (A.reverseComponents ρ).IsIsotopicVia F e)
    (g : Fin A.numComponents → κ) :
    WordIsotopic [] [] (d.slices.map (Slice.colourStrands g))
      (closedWord (fun x => (g (e.symm x), !ρ (e.symm x))) f w) := by
  rw [← map_redirect_colourStrands_redirect d ρ e g]
  exact wordIsotopic_redirect hf ((hd.redirect ρ).colourStrands_of_isIsotopicVia h) _ _

/-- If the closed braid has another framing, the two are isotopic as unframed diagrams. -/
theorem IsLabelledClosure.plainIsotopic_closedWord (hf : IsLabelledClosure (ofWord w) F f)
    {φ : Fin F.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ k, IsFraming (F.curve k) (φ k)} (hd : d.IsNumberedDiagram)
    (h : (A.reverseComponents ρ).IsIsotopicVia ⟨F.toLink, φ, hφ⟩ e) (g : Fin A.numComponents → κ) :
    PlainIsotopic [] [] (d.slices.map (Slice.colourStrands g))
      (closedWord (fun x => (g (e.symm x), !ρ (e.symm x))) f w) := by
  obtain ⟨w', hw', hc', hdw'⟩ := hf.exists_isNumberedDiagram
  rw [← map_redirect_colourStrands_redirect d ρ e g, closedWord,
    ← map_redirect_closeUp (fun x => g (e.symm x)) (fun x => ρ (e.symm x)) hf.topColours_rev]
  exact ((plainIsotopic_of_isNumberedDiagram (M := F.toLink) (φ := φ) (hφ := hφ)
    (φ' := F.framing) (hφ' := F.isFraming) ((hd.redirect ρ).colourStrands_of_isIsotopicVia h)
      hdw').trans (BraidWord.wordIsotopic_closeUp (f ∘ Fin.rev) hw' hc'
        hf.topColours_rev).plain).redirect _ _

/-- The self-writhe of a name in the closed word is the framing number of its component. -/
theorem IsLabelledClosure.selfWrithe_closedWord [DecidableEq κ]
    (hf : IsLabelledClosure (ofWord w) F f) {g : Fin A.numComponents → κ}
    (hg : Function.Injective g) (k : Fin A.numComponents) :
    selfWrithe (g k) (closedWord (fun x => (g (e.symm x), !ρ (e.symm x))) f w) =
      F.framingNumber (e k) := by
  obtain ⟨_, _, _, hd⟩ := hf.exists_isNumberedDiagram
  rw [← (wordIsotopic_redirect hf hd _ _).selfWrithe_eq, ← hd.selfWrithe_eq (e k)]
  simpa using selfWrithe_redirect (g := fun x => g (e.symm x)) (fun x => ρ (e.symm x))
    (hg.comp e.symm.injective) (e k) (closeUp (cutClosure _ _ _)).slices

theorem IsLabelledClosure.selfWrithe_closedWord_of_ne [DecidableEq κ]
    (hf : IsLabelledClosure (ofWord w) F f) {g : Fin A.numComponents → κ} {c : κ}
    (hc : ∀ k, g k ≠ c) :
    selfWrithe c (closedWord (fun x => (g (e.symm x), !ρ (e.symm x))) f w) = 0 := by
  obtain ⟨_, _, _, hd⟩ := hf.exists_isNumberedDiagram
  rw [← (wordIsotopic_redirect hf hd _ _).selfWrithe_eq]
  exact selfWrithe_redirect_of_ne _ (fun x => hc (e.symm x)) _

end BraidGroup

end Canon
