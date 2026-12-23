/-
Isotopies of framed links in the front boundary induced by families of maps of space.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Map

/-!
# Isotopies of framed links in front boundaries

A smooth family of maps of space, each of which induces an embedding of the front boundary of one
region in that of another, moves every framed link by an isotopy.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsEmbedding.bandIsotopic_mapLink`: the images of a framed
  link at the times `0` and `1` are isotopic.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region.IsEmbedding

variable {R R' : Region} {G : ℝ → Space → Space}

/-- The maps of front boundaries induced by a smooth family of maps of space depend smoothly on the
parameter. -/
theorem contMDiff_map_family (hG : ContDiff ℝ ∞ fun q : ℝ × Space => G q.1 q.2)
    (h : ∀ u, R.IsEmbedding R' (G u)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × R.Front => (h q.1).map q.2 := by
  have hl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id R.toFront : ℝ × R.outside → ℝ × R.Front) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      isLocalDiffeomorph_toFront
  refine (hl.contMDiff_comp_iff (surjective_id.prodMap R.surjective_toFront)).1 ?_
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × R.outside => G q.1 (q.2 : Space) := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : ℝ × R.outside => (q.1, (q.2 : Space)) :=
      contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × Space => G q.1 q.2 := by
      have := hG.contMDiff
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact h1.comp h2
  have ho : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × R.outside => (h q.1).mapOutside q.2 :=
    ((Manifold.isLocalDiffeomorph_subtype_val R'.outside).contMDiff_comp_iff_left
      (hs.continuous.subtype_mk _)).1 hs
  exact isLocalDiffeomorph_toFront.contMDiff.comp ho

/-- A smooth family of maps of space that embed front boundaries moves a framed link by an isotopy
of bands. -/
theorem bandIsotopic_mapLink (hG : ContDiff ℝ ∞ fun q : ℝ × Space => G q.1 q.2)
    (h : ∀ u, R.IsEmbedding R' (G u)) (L : FramedLink (𝓡 3) R.Front) :
    ((h 0).mapLink L).BandIsotopic ((h 1).mapLink L) :=
  FramedLink.bandIsotopic_of_family (L := L) (fun u => (h u).map) (contMDiff_map_family hG h)
    (fun u _ => (h u).injective_map.injOn) (fun u _ x _ => (h u).injective_mfderiv_map x)
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) rfl rfl

end FurtherNotions.RelativeHandlebody.Region.IsEmbedding

end
