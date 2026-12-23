import Canon.Lemmas.Links2.Proofs.KauffmanBracket.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.PlaneSpin

/-!
# The Kauffman bracket of space at `A = 1`

`Canon.Skein.PlaneSpin.spaceForm` is the linear form on the skein module of `ℝ³` at `A = 1` that
gives a framed link with `n` components its framing sign times `(-2) ^ n`.  It is the Kauffman
bracket at `A = 1`, since both forms are `1` at the empty link, which generates the skein module.

## Main results

* `Published2.Links.KauffmanBracket.spaceForm_eq`
-/

open Skein.OtherBridge
open scoped Manifold

namespace Published2.Links.KauffmanBracket

open Canon Canon.Skein

private theorem spaceForm_empty :
    PlaneSpin.spaceForm (SkeinModule.mk (standardOrientation 3) ℂ 1 (FramedLink.emptyLink _ _)) =
      1 := by
  have h : linkTrace FrameParity.frameRep
      (FrameParity.liftLink (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) = 1 :=
    Finset.prod_eq_one fun i _ => i.elim0
  refine (SkeinModule.lift_mk ..).trans ?_
  rw [FrameParity.linkTrace_one, FrameParity.frameSign, h]
  simp [FramedLink.emptyLink]

/-- The framing sign times `(-2) ^ n`, `Canon.Skein.PlaneSpin.spaceForm`, is the Kauffman bracket at
`A = 1`, `Published2.KauffmanBracket.spaceBracket`, under the isomorphism of the two skein modules
of `ℝ³` that thickens framed links. -/
theorem spaceForm_eq (x : SkeinModule (standardOrientation 3) ℂ (1 : ℂˣ)) :
    PlaneSpin.spaceForm x = Published2.KauffmanBracket.spaceBracket 1 (spaceEquivOther 1 x) := by
  have h : x = SpaceBracket.spaceBracket 1 x •
      SkeinModule.mk (standardOrientation 3) ℂ 1 (FramedLink.emptyLink _ _) :=
    sub_eq_zero.1 (SpaceBracket.eq_zero_of_spaceBracket_eq_zero (by
      rw [map_sub, map_smul, SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one, sub_self]))
  rw [spaceBracket_eq, h, map_smul, map_smul, spaceForm_empty, SpaceBracket.spaceBracket_empty]

end Published2.Links.KauffmanBracket
