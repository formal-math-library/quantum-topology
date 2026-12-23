/-
Slides of dots are carried along homotopy equivalences.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlaceSlide
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarStage
import Canon.Lemmas.FoamCategories.Kirby.WordMoveSound

/-!
# Slides along equivalences

A dot at a boundary point passes every shifted chain map, so homotopy equivalent complexes have
the same slides, and a word has those of the stack of its two halves.

## Main results

* `FoamCat.DotSlides.of_homotopyEquiv`: slides along a homotopy equivalence.
* `FoamCat.SlidesPlaces.word_append`: slides of a word from its two halves.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {m n b b' : ℕ}

/-- **Homotopy equivalent complexes have the same slides.** -/
theorem DotSlides.of_homotopyEquiv {Z Z' : TangleKom k m} (ε : HomotopyEquiv Z.1 Z'.1)
    {x y : Fin m} {s : ℤ} (hd : DotSlides Z x y s) : DotSlides Z' x y s := by
  intro h q
  have nat : ∀ w, (shiftEquivIso ε h q).hom ≫ toHtpy.map (movedDot Z' w h q) =
      toHtpy.map (movedDot Z w h q) ≫ (shiftEquivIso ε h (q + 2)).hom := fun w =>
    (toHtpy.map_comp _ _).symm.trans
      ((congrArg toHtpy.map (movedDot_shiftHom ε.hom w h q).symm).trans (toHtpy.map_comp _ _))
  rw [← cancel_epi (shiftEquivIso ε h q).hom, Preadditive.comp_zsmul, nat, nat, hd h q,
    Preadditive.zsmul_comp]

/-- Complexes equivalent up to a shift have the same slides. -/
theorem SlidesPlaces.of_shiftEquiv {X : TangleKom k (n + b)} {Y : TangleKom k (n + b')} {d : ℤ}
    (h : IsShiftEquiv k d X Y) {u v : ℕ ⊕ ℕ} {e : ℕ} (hd : SlidesPlaces Y u v e) :
    SlidesPlaces X u v e := by
  obtain ⟨rfl, ⟨ε⟩⟩ := h
  obtain ⟨u', v', hu, hv, hs⟩ := hd.shift d d
  exact ⟨u', v', hu, hv, DotSlides.of_homotopyEquiv ε.symm hs⟩

/-- **A word has the slides of the stack of its two halves.** -/
theorem SlidesPlaces.word_append {v w : List PlanarPiece} {x y : ℕ ⊕ ℕ} {e : ℕ}
    (hd : SlidesPlaces ((wordComplex k (wordAfter n v) w).stack (wordComplex k n v)) x y e) :
    SlidesPlaces (wordComplex k n (v ++ w)) x y e :=
  hd.of_shiftEquiv (isShiftEquiv_wordComplex_append n v w)

end FoamCat

end
