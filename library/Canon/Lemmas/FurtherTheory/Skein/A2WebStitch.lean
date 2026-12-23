/-
Stitching two neighbouring ends of an A2 web.
-/
import Canon.Lemmas.FurtherTheory.Skein.A2WebOperations

/-!
# Stitches of non-elliptic A2 webs

A stitch joins two neighbouring ends of a web by a cap.  What a web contains it still contains
after a stitch, so a web is non-elliptic if a stitch of it is, and the element of the stitched web
is then that of the web followed by the cap of the spider.

## Main definitions

* `FurtherTheory.A2Web.stitchWeb`: the web with two neighbouring ends stitched.

## Main results

* `FurtherTheory.A2Web.isNonElliptic_of_stitch`, `FurtherTheory.A2Web.basisWeb_stitch`.
-/

namespace FurtherTheory.A2Web

open CategoryTheory MonoidalCategory
open Skein Skein.A2 Skein.A2Layers PresentedBicategory

variable {s t : List A2.signature.Colour} {e : ℤˣ}

/-- The web with the neighbouring ends `e` and `-e` stitched. -/
def stitchWeb (d : A2.signature.Web [] (s ++ ([e, -e] ++ t))) : A2.signature.Web [] (s ++ t) :=
  ⟨d.1 ++ [(s, .cap e, t)], d.2.append (isDiag_cons_iff.2 ⟨rfl, rfl, by
    simp [PlanarWebSignature.Piece.dom], isDiag_nil_iff.2 (by
    simp [PlanarWebSignature.Piece.cod])⟩)⟩

/-- A web is non-elliptic if a stitch of it is: what it contains the stitched web contains. -/
theorem isNonElliptic_of_stitch {d : A2.signature.Web [] (s ++ ([e, -e] ++ t))}
    (h : IsNonElliptic (Quot.mk _ (stitchWeb d))) : IsNonElliptic (Quot.mk _ d) := by
  intro d' hd e'
  have hs : ∀ c : A2.signature.Web [] (s ++ ([e, -e] ++ t)),
      strip (stitchWeb c).1 = strip c.1 ++ [((ups s).length, .cap (upOf e))] := fun c => by
    simp [stitchWeb, strip, stripPiece]
  have hi : PlanarWebSignature.Isotopic (stitchWeb d') (stitchWeb d) := by
    refine isotopic_iff_iso.2 ?_
    rw [hs, hs]
    exact (iso_of_isotopic (Quot.eqvGen_exact hd)).append_right _
  have hc : ∀ {s' t' : List A2.signature.Colour} {b : A2.signature.Web s' t'},
      PlanarWebSignature.Contains d' b → PlanarWebSignature.Contains (stitchWeb d') b := by
    intro s' t' b hb
    obtain ⟨u, v, p, q, hp, hq⟩ := exists_iso_of_contains hb
    refine contains_of_iso (q := q ++ [((ups s).length, .cap (upOf e))]) hp ?_
    rw [hs]
    simpa using hq.append_right [((ups s).length, .cap (upOf e))]
  have := h (stitchWeb d') (Quot.eqvGen_sound hi) e'
  exact ⟨fun hb => this.1 (hc hb), fun hb => this.2.1 (hc hb), fun hb => this.2.2 (hc hb)⟩

variable {K : Type*} [CommRing K] (v : Kˣ)

/-- The element of a stitched basis web is that of the web followed by the cap of the spider. -/
theorem basisWeb_stitch (d : A2.signature.Web [] (s ++ ([e, -e] ++ t)))
    (h : IsNonElliptic (Quot.mk _ (stitchWeb d))) :
    basisWeb v ⟨Quot.mk _ d, isNonElliptic_of_stitch h⟩ ≫
        (⟨s⟩ : Spider v) ◁ (PlanarWebCategory.cap (relations v) e ▷ (⟨t⟩ : Spider v)) =
      basisWeb v ⟨_, h⟩ :=
  (Hom₂.comp_mk _ _).trans (Hom₂.mk_congr (by
    simp [stitchWeb, PlanarWebSignature.layerProd, PlanarWebSignature.layer, whisk_ι]))

end FurtherTheory.A2Web
