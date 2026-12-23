import Canon.Lemmas.Links2.Proofs.FramedLink.Image
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Criterion

/-!
# Framed links of an open piece of a manifold

The proofs regard a framed link of an open subset `U` of a manifold as a framed link of the manifold
by `Canon.Skein.pieceLink`. The official version is the image
`Published2.FramedLinks.pushforward` under the inclusion of `U`.

## Main results

* `Published2.Links.FramedLink.Thickens.pieceLink`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inclusion of an open subset sends the points of a framed link to interior points. -/
theorem isInteriorPoint_val {U : TopologicalSpace.Opens M} (K : _root_.Skein.FramedLink I U)
    (x : U) (hx : x ∈ K) : I.IsInteriorPoint (x : M) := by
  have h : x ∈ I.interior U := FramedLinks.isInteriorPoint_of_mem hx
  rwa [ModelWithCorners.interior_open] at h

variable [T2Space M] [IsManifold I ∞ M]

/-- **Links of an open piece**: if annuli in the open subset `U` thicken the framed link `L` of `U`,
then their official image in the manifold thickens the image of `L` there. -/
theorem Thickens.pieceLink {U : TopologicalSpace.Opens M} {K : _root_.Skein.FramedLink I U}
    {L : Canon.FramedLink I U} (h : Thickens K L) :
    Thickens (FramedLinks.pushforward K Subtype.val (.of_forall contMDiff_subtype_val)
        Subtype.val_injective.injOn
        (fun x _ => Canon.injective_mfderiv_opens_val_of_isManifold U x) (isInteriorPoint_val K))
      (Canon.Skein.pieceLink L) :=
  h.pushforward _ _ _ _ _

end Published2.Links.FramedLink
