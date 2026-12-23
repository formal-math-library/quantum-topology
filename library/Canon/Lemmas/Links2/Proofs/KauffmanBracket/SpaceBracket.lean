import Canon.Bridge.Proofs.Skein.SpaceBracket
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Published2.KauffmanBracket.Space

/-!
# The Kauffman bracket on the skein module of space

`Canon.Skein.SpaceBracket.spaceBracket` is the linear form on the skein module of `ℝ³` that gives a
framed link the value of the state sum of its diagrams.  The official form
`Published2.KauffmanBracket.spaceBracket` is the coordinate in the basis of the empty link.  They
agree under the isomorphism of the two skein modules of `ℝ³`, over every ring and for every unit.

## Main results

* `Published2.Links.KauffmanBracket.spaceBracket_eq`: the linear forms.
* `Published2.Links.KauffmanBracket.linkValue_eq`: their values at framed links.
-/

open Skein.OtherBridge
open scoped Manifold

noncomputable section

namespace Published2.Links.KauffmanBracket

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The two Kauffman brackets on the skein module of `ℝ³` agree, under the isomorphism of the two
skein modules that thickens framed links. -/
theorem spaceBracket_eq (x : Canon.SkeinModule (Canon.standardOrientation 3) R A) :
    Published2.KauffmanBracket.spaceBracket A (spaceEquivOther A x) =
      Canon.Skein.SpaceBracket.spaceBracket A x := by
  refine (LinearEquiv.symm_apply_eq _).2 ((Skein.SkeinModule.bracketEquiv A).injective ?_)
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  rw [LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply, map_smul,
    Skein.SkeinModule.bracketEquiv_mk, Skein.FramedLink.bracket_empty, smul_eq_mul, mul_one]
  rfl

/-- The two Kauffman brackets of a framed link of `ℝ³` agree: that of the link given by curves with
a vector field, and the official one of the annuli that thicken it. -/
theorem linkValue_eq {L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {K : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : FramedLink.Thickens K L) :
    Published2.KauffmanBracket.linkValue A K = Canon.Skein.SpaceBracket.linkValue A L := by
  rw [Published2.KauffmanBracket.linkValue, ← spaceEquivOther_mk A h.linkClass_eq,
    spaceBracket_eq, Canon.Skein.SpaceBracket.spaceBracket_mk]

end Published2.Links.KauffmanBracket

end
