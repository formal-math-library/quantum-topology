import Canon.Bridge.Proofs.Export.Skein.SpaceThreading
import Canon.Lemmas.Links2.Proofs.KauffmanBracket.SpaceBracket
import Canon.Published2.KauffmanBracket.MultiBracket

/-!
# The Kauffman bracket of a coloured framed link

`Canon.Skein.SpaceBracket.threadValue` is the Kauffman bracket of a framed link of `ℝ³` with a
polynomial threaded on each component.  It is the official multi-bracket of the link at these
polynomials.  The official version takes the link as a family of bands; every framed link has such
bands by `Published2.Links.Skein.exists_isBandFamily_longitude`.

## Main result

* `Published2.Links.KauffmanBracket.threadValue_eq`: the two brackets agree.
-/

open Skein
open scoped Manifold

noncomputable section

namespace Published2.Links.KauffmanBracket

/-- **The bracket of a coloured framed link.**  Let the components of the framed link `L` of `ℝ³` be
the middle curves of the bands `b`, framed across the bands.  The bracket of `L` with the polynomial
`P c` threaded on component `c` is the official multi-bracket at `P`. -/
theorem threadValue_eq {R : Type*} [CommRing R] (A : Rˣ)
    (L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {b : Fin L.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily (𝓡 3) b)
    (hL : ∀ c t, L.band c t = Canon.bandLongitude (𝓡 3) (b c) 0 t)
    (P : Fin L.numComponents → Polynomial R) :
    Canon.Skein.SpaceBracket.threadValue A L P = Published2.KauffmanBracket.multiBracket A P b := by
  have key : ∀ B (hB : Canon.IsFramedLinkBand B),
      (B = fun c t => Canon.bandLongitude (𝓡 3) (b c) 0 t) →
      Canon.Skein.SpaceBracket.threadValue A ⟨L.numComponents, B, hB⟩ P =
        Canon.Skein.SpaceBracket.threadValue A (Canon.bandCoreLink hb) P := by
    rintro _ _ rfl
    rfl
  obtain ⟨x, hx⟩ := (OtherBridge.spaceEquivOther A).surjective
    (threadFamily (Manifold.Orientation.euclidean 3) A P b)
  refine (key L.band L.isFramedLinkBand (funext fun c => funext (hL c))).trans
    ((Export.bracketEquiv_threadFamily A hb P).symm.trans ?_)
  rw [Published2.KauffmanBracket.multiBracket, Export.colouredLink, if_pos hb, ← hx,
    spaceBracket_eq]
  exact LinearEquiv.apply_symm_apply _ _

end Published2.Links.KauffmanBracket
