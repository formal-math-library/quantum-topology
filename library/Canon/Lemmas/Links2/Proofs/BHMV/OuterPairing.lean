/-
The pairing of the vectors of standard handlebodies with the links outside, in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.BHMV.StateSpace
import Canon.Lemmas.Links2.Proofs.Skein.UnionMap
import Canon.Published2.SkeinUnion

/-!
# The pairing of the handlebody vectors with the links outside

A framed link of space outside the standard handlebodies pairs with the vectors of their state
space: the vector of a link `L` pairs with `K` to the class of `L ∪ K` in the skein module of space.
The pairing of the proofs is the official one, under the isomorphisms of the state spaces and of the
skein modules of space.

## Main results

* `Published2.Links.BHMV.outerPairing_eq`: the pairings agree.
-/

open Set Function Canon Canon.BHMVPlanar
open scoped Manifold ContDiff

namespace Published2.Links.BHMV

open Published2.Links.SkeinUnion

variable {genera : List ℕ} {R : Type*} [CommRing R] (A : Rˣ)

/-- Annuli that thicken curves with vector fields are thin bands along the curves. -/
private theorem isThickening_of_thickens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {K : Skein.FramedLink I M} {L : FramedLink I M}
    (h : FramedLink.Thickens K L) : IsThickening L K := by
  obtain ⟨b, hb, hK, hL⟩ := h
  exact ⟨b, ⟨hb.isBandGerm, hL⟩, 1, one_pos, by rwa [Skein.thinBand_one],
    by rwa [Skein.thinBand_one]⟩

/-- **The pairings with a link outside agree.**  Let `K` be a framed link of space outside the
standard handlebodies, and let the annuli `K'` thicken it outside them.  The vector of a skein `x`
of the handlebodies in the official state space pairs with `K`, in the sense of the proofs, to the
official union of `x` and `K'`. -/
theorem outerPairing_eq {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : Disjoint K.image (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))))
    {K' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : IsThickening K K')
    (hK' : Disjoint (range (Subtype.val : Export.standardHandlebodies genera → _))
      (K' : Set (EuclideanSpace ℝ (Fin 3))))
    (x : Skein.SkeinModule (Export.standardHandlebodiesOrientation genera) R A) :
    Skein.OtherBridge.spaceEquivOther A (BHMVPlanar.outerPairing R A K hK
        ((stateSpaceEquiv genera R A).symm (Submodule.Quotient.mk x))) =
      Published2.SkeinUnion.unionMap R A contMDiff_subtype_val Subtype.val_injective
        ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _) K' hK' x := by
  let oE := Manifold.Orientation.euclidean 3
  have hKo : Disjoint (Export.standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      (K' : Set (EuclideanSpace ℝ (Fin 3))) := by rwa [Subtype.range_coe] at hK'
  -- the official pairing on the official state space
  let π : Export.StandardStateSpace genera R A →ₗ[R] Skein.SkeinModule oE R A :=
    (Export.StandardStateSpace.radical genera R A).liftQ
      (Export.StandardStateSpace.pairing genera R A K' hKo) (iInf₂_le K' hKo)
  have key := LinearMap.congr_fun (f := (Skein.OtherBridge.spaceEquivOther A).toLinearMap ∘ₗ
      BHMVPlanar.outerPairing R A K hK) (g := π ∘ₗ (stateSpaceEquiv genera R A).toLinearMap)
    (Submodule.linearMap_qext _ (SkeinModule.hom_ext fun L => ?_))
  · refine (key _).trans ((congrArg π ((stateSpaceEquiv genera R A).apply_symm_apply _)).trans ?_)
    rw [unionMap_eq_unionRight]
    exact LinearMap.congr_fun (Export.StandardStateSpace.pairing_eq_unionRight hKo) x
  obtain ⟨V, hV⟩ := FramedLink.exists_thickens L
  obtain ⟨W, hW⟩ := Export.exists_link_standardHandlebodies V
  have hWK : Subtype.val '' (W : Set (Export.standardHandlebodies genera)) ⊆
      range (Subtype.val : Export.standardHandlebodies genera → _) := image_subset_range _ _
  have hd : Disjoint (inSpace L).image K.image :=
    (hK.mono_right (image_inSpace_subset L)).symm
  have hmap : ((W.map Subtype.val : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set _) =
      Subtype.val '' (W : Set (Export.standardHandlebodies genera)) :=
    Skein.FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective
      (oE.restrictOpens_preserves _) W
  have hunion := isInterior_union_and_linkClass_eq
    ((isThickening_of_thickens hV).map contMDiff_subtype_val Subtype.val_injective
      (oE.restrictOpens_preserves _) _ (hmap.trans hW)) h
    (hK'.mono_left (hmap.subset.trans hWK)) hd
    (P := Export.StandardStateSpace.linkWith genera K' hKo W)
    (congrArg (· ∪ _) hmap.symm)
  have h₁ : BHMVPlanar.outerPairing R A K hK (bhmvStateSpace.vector R A L) = _ :=
    (outerPairing_vector A K hK L).trans (Canon.Skein.joinClass_eq R A hd)
  refine (congrArg (Skein.OtherBridge.spaceEquivOther A) h₁).trans
    ((Skein.OtherBridge.spaceEquivOther_mk A hunion.2).trans ?_)
  exact ((congrArg π (stateSpaceEquiv_vector R A hV hW)).trans
    (Export.StandardStateSpace.pairing_mk hKo W)).symm

end Published2.Links.BHMV
