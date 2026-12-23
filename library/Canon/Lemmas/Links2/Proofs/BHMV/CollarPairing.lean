/-
The pairing of the skeins of the boundary surface with the links outside, in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Skein.UnionMap
import Canon.Bridge.Proofs.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ComponentPairing

/-!
# The pairing of the skeins of a surface with the links outside

A collar embeds the thickened boundary surface in standard handlebodies in space, and so pairs its
skeins with the framed links outside the handlebodies: a link `L` and `K` pair to the Kauffman
bracket of their union in space.  This is the official bracket of the official union.

## Main results

* `Published2.Links.BHMV.pairing_eq_bracket`: the pairings agree.
-/

open Set Function Canon
open scoped Manifold ContDiff

namespace Published2.Links.BHMV

open Published2.Links.SkeinUnion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [IsManifold I ∞ G]
  {oG : ManifoldOrientation I G} {genera : List ℕ}
  {d : G × openUnitInterval → standardHandlebodyUnion genera}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- **The pairings of a surface with an outside link agree.**  Let `K` be a framed link of space
outside the standard handlebodies, and let the annuli `K'` thicken it outside them.  A framed link
`L` of the thickened surface pairs with `K`, in the sense of the proofs, to the official bracket of
the union of `K'` and the annuli `V` that thicken `L`. -/
theorem pairing_eq_bracket (hd : IsBoundaryCollar (Canon.Skein.thickeningOrientation oG)
      (standardHandlebodyOrientation genera) d)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : Disjoint K.image (range (Subtype.val : standardHandlebodyUnion genera → _)))
    {K' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : IsThickening K K')
    (hK' : Disjoint (range (Subtype.val : standardHandlebodyUnion genera → _))
      (K' : Set (EuclideanSpace ℝ (Fin 3))))
    {o : Manifold.Orientation (I.prod 𝓘(ℝ)) (G × openUnitInterval)}
    (ho : o.toOther = Canon.Skein.thickeningOrientation oG)
    {L : FramedLink (I.prod 𝓘(ℝ)) (G × openUnitInterval)}
    {V : Skein.FramedLink (I.prod 𝓘(ℝ)) (G × openUnitInterval)} (hV : IsThickening L V) :
    IsBoundaryCollar.pairing hd K hK (SkeinAlgebra.mk oG R A L) =
      Skein.SkeinModule.bracket A (Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3)
        R A (Subtype.val ∘ IsBoundaryCollar.upperEmbedding d id) K'
          (Skein.SkeinModule.mk o R A V)) := by
  have hj := hd.contMDiff_upperEmbedding contMDiff_id
  have hi := hd.injective_upperEmbedding injective_id
  have hp := hd.isOrientationPreserving_upperEmbedding contMDiff_id (isOrientationPreserving_id oG)
  have hp' : o.Preserves (Manifold.Orientation.euclidean 3)
      (Subtype.val ∘ IsBoundaryCollar.upperEmbedding d id) := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [ho, Manifold.Orientation.toOther_euclidean]
    exact (isOrientationPreserving_standardHandlebodyOrientation genera).comp hp
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) (hj.mdifferentiable (by simp))
  have hjv := (contMDiff_subtype_val (n := ∞) (I := 𝓡 3) (U := standardHandlebodyUnion genera)).comp
    hj
  have hiv := Subtype.val_injective.comp hi
  have hsub : ((V.map (Subtype.val ∘ IsBoundaryCollar.upperEmbedding d id) :
      Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set _) ⊆
        range (Subtype.val : standardHandlebodyUnion genera → _) := by
    rw [Skein.FramedLink.coe_map hjv hiv hp']
    exact (image_subset_range _ _).trans (range_comp_subset_range _ _)
  have hK'' : Disjoint (range (Subtype.val ∘ IsBoundaryCollar.upperEmbedding d id))
      (K' : Set (EuclideanSpace ℝ (Fin 3))) := hK'.mono_left (range_comp_subset_range _ _)
  have hLK : Disjoint (BHMVPlanar.inSpace (L.map hj hi hp.injective_mfderiv)).image K.image := by
    rw [BHMVPlanar.inSpace, FramedLink.image_map]
    exact (hK.mono_right (image_subset_range _ _)).symm
  have hT : IsThickening (BHMVPlanar.inSpace (L.map hj hi hp.injective_mfderiv))
      (V.map (Subtype.val ∘ IsBoundaryCollar.upperEmbedding d id)) := by
    rw [BHMVPlanar.inSpace, FramedLink.map_map_comp]
    exact hV.map hjv hiv hp' _ (Skein.FramedLink.coe_map hjv hiv hp' V)
  rw [IsBoundaryCollar.pairing_mk, Canon.Skein.joinClass_eq R A hLK,
    Canon.Skein.SpaceBracket.spaceBracket_mk,
    Skein.SkeinModule.unionRight_mk hjv hiv hp' hK'', Skein.SkeinModule.bracket_mk]
  exact (Skein.OtherBridge.bracket_eq_linkValue A (isInterior_union_and_linkClass_eq hT h
    (hK'.mono_left hsub) hLK (Skein.FramedLink.coe_union (hK'.mono_left hsub))).2).symm

end Published2.Links.BHMV
