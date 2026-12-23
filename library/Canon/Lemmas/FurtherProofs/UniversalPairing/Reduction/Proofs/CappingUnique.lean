/-
Manifolds bounded by a surface which have the same capping along equally many spheres.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.TopologicalOrientation
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Capping
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.SphereUnique

/-!
# The capping along spheres determines the manifold

Two connected three-manifolds bounded by the same surface are equivalent if they are cut along the
same number of disjoint spheres and have equivalent cappings.

* `UniversalPairing.isCapping_of_diffeomorph`: an equivalence is a capping along nothing.
* `UniversalPairing.IsCapping.equiv_of_ncard_eq`
-/

open Set Filter Function Topology BordismB KneserMilnor TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B A' B' : SigmaManifold S}

/-- An equivalence is a capping along nothing. -/
theorem isCapping_of_diffeomorph {d : A.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ B.carrier}
    (hd : A.orientation.Preserves B.orientation d)
    (hdS : ∀ p, d (A.boundaryMap p) = B.boundaryMap p) :
    IsCapping ∅ id (∅ : Set A.carrier) d where
  isClosed := isClosed_empty
  isPuncturing := by
    rw [compl_empty]
    exact ⟨d.toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal, by
      rw [image_univ, show range d = univ from d.toEquiv.surjective.range_eq, compl_univ]
      exact finite_empty⟩
  boundaryMap_mem_iff _ := Iff.rfl
  apply_boundaryMap p _ := hdS p
  isLocalDiffeomorphAt x _ := d.isLocalDiffeomorph x
  preservesAt x _ := hd x

/-- The common part of two cappings along spheres. -/
private theorem equiv_of_same_capping [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    {F : Set (Set A.carrier)} {G : Set (Set B.carrier)} (hF : IsSphereFamily F)
    (hG : IsSphereFamily G) (hcard : F.ncard = G.ncard) {f : A.carrier → A'.carrier}
    {g : B.carrier → A'.carrier} (hf : IsCapping ∅ id (⋃₀ F) f) (hg : IsCapping ∅ id (⋃₀ G) g) :
    A.Equiv B := by
  have htop : ∀ C : SigmaManifold S, IsTopologicalManifold 3 C.carrier := fun C =>
    isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have hbd : ∀ C : SigmaManifold S, range C.boundaryMap = boundary 3 C.carrier := fun C => by
    rw [boundary_eq_modelBoundary, C.isBoundary_boundaryMap.2.2.1]
  obtain ⟨oA, hoA⟩ := exists_isTopologicalOrientation (htop A) A.orientation
  obtain ⟨oB, hoB⟩ := exists_isTopologicalOrientation (htop B) B.orientation
  obtain ⟨o, ho⟩ := exists_isTopologicalOrientation (htop A') A'.orientation
  obtain ⟨Φ, hΦo, hΦ⟩ := exists_homeomorph_of_isPuncturing (M := ⟨A.carrier, htop A, oA⟩)
    (M' := ⟨B.carrier, htop B, oB⟩) (Y := ⟨A'.carrier, htop A', o⟩) hF hG hcard hf.isPuncturing
    hg.isPuncturing
    (hoA.preservesOn_of_dense ho (htop A) (htop A') hF.isOpen_cut hf.isPuncturing.1
      fun x hx => subset_closure ⟨hf.isLocalDiffeomorphAt x hx, hf.preservesAt x hx⟩)
    (hoB.preservesOn_of_dense ho (htop B) (htop A') hG.isOpen_cut hg.isPuncturing.1
      fun x hx => subset_closure ⟨hg.isLocalDiffeomorphAt x hx, hg.preservesAt x hx⟩)
  refine equiv_of_homeomorph_of_preservesOn hoA hoB Φ (fun p => ?_) hΦo
  have hx : A.boundaryMap p ∈ boundary 3 A.carrier := hbd A ▸ mem_range_self p
  obtain ⟨q, hq⟩ : Φ (A.boundaryMap p) ∈ range B.boundaryMap :=
    hbd B ▸ (mem_boundary_iff_of_isOpenEmbedding Φ.isOpenEmbedding _).2 hx
  have h1 := hΦ _ hx
  rw [hf.apply_boundaryMap p (notMem_empty p), ← hq, hg.apply_boundaryMap q (notMem_empty q)] at h1
  exact hq.symm.trans (congrArg B.boundaryMap (A'.isBoundary_boundaryMap.2.1.injective h1))

/-- **The capping and the number of spheres determine the manifold.** -/
theorem IsCapping.equiv_of_ncard_eq [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    {F : Set (Set A.carrier)} {G : Set (Set B.carrier)} (hF : IsSphereFamily F)
    (hG : IsSphereFamily G) (hcard : F.ncard = G.ncard) {f : A.carrier → A'.carrier}
    {g : B.carrier → B'.carrier} (hf : IsCapping ∅ id (⋃₀ F) f) (hg : IsCapping ∅ id (⋃₀ G) g)
    (h : A'.Equiv B') : A.Equiv B := by
  obtain ⟨d, hd, hdS⟩ := h
  have h1 := hf.comp (isCapping_of_diffeomorph hd hdS)
  simp only [preimage_empty, union_empty, id_comp] at h1
  exact equiv_of_same_capping hF hG hcard h1 hg

end UniversalPairing
