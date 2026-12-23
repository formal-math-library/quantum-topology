/-
Decompositions of a three-manifold from those of the manifold cut along spheres and capped.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopSigns
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Decompositions

/-!
# Cutting along spheres and capping

When an oriented three-manifold is cut along disjoint spheres and the ends are capped by points,
a decomposition of the result whose spheres miss the new points gives, with the spheres of the
cut, a decomposition of the manifold with the same pieces.

* `UniversalPairing.exists_isDecomposition_avoiding`: decompositions off finitely many points.
* `UniversalPairing.IsCutAlong.isDecomposition`: the decomposition of the manifold.
-/

open Set Metric Filter Function Topology TopManifold KneserMilnor

noncomputable section

namespace UniversalPairing

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The complement of a family of spheres is dense. -/
theorem dense_cut {X : Type*} [TopologicalSpace X] [T2Space X] {F : Set (Set X)}
    (hF : IsSphereFamily F) : Dense (cut F) := by
  intro x
  by_cases hx : x ∈ cut F
  · exact subset_closure hx
  obtain ⟨S, hS, hxS⟩ := not_not.1 hx
  obtain ⟨c, hc, hcS, hcF⟩ := hF.exists_collar hS
  obtain ⟨u, rfl⟩ := hcS.superset hxS
  have h0 : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := dense_compl_singleton 0 0
  have h1 := mem_closure_image (f := fun t => c (u, t)) (s := ({0}ᶜ : Set ℝ)) (x := 0)
    (hc.continuous.comp (Continuous.prodMk_right u)).continuousAt h0
  refine closure_mono ?_ h1
  rintro _ ⟨t, ht, rfl⟩
  exact collar_mem_cut hc hcS hcF u ht

variable {M M' : OrientedManifold.{u} 3}

/-- A decomposition may be moved off finitely many points. -/
theorem exists_isDecomposition_avoiding
    (hchart : ∀ x : M.carrier, ∃ e : E3 → M.carrier, IsOpenEmbedding e ∧ x ∈ range e)
    {F : Set (Set M.carrier)} (hF : IsDecomposition F) {Z : Set M.carrier} (hZ : Z.Finite) :
    ∃ G : Set (Set M.carrier), IsDecomposition G ∧ Z ⊆ cut G := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := hM.locallyPathConnectedSpace
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨F, hF, empty_subset _⟩
  | @insert z Z hz hZf ih =>
    obtain ⟨G, hG, hGZ⟩ := ih
    by_cases hzG : z ∈ cut G
    · exact ⟨G, hG, insert_subset hzG hGZ⟩
    set U := connectedComponentIn Zᶜ z
    have hUo : IsOpen U := hZf.isClosed.isOpen_compl.connectedComponentIn
    have hzU : z ∈ U := mem_connectedComponentIn hz
    obtain ⟨y, hyU, hyG⟩ := (dense_cut hG.isSphereFamily).inter_open_nonempty U hUo ⟨z, hzU⟩
    obtain ⟨φ, hφ, hφy⟩ := exists_isMove_apply_eq hUo isPreconnected_connectedComponentIn
      (fun x _ => hchart x) hyU hzU
    obtain ⟨hG', -, -⟩ := hG.image φ (hφ.preservesOn hM M.orientation)
    have hcut : cut ((φ '' ·) '' G) = φ '' cut G := by
      rw [cut, cut, φ.image_compl, image_sUnion]
    refine ⟨_, hG', hcut ▸ insert_subset ⟨y, hyG, hφy⟩ fun w hw => ⟨w, hGZ hw, ?_⟩⟩
    exact hφ.apply_of_notMem fun h => connectedComponentIn_subset _ _ h hw

/-- The manifold `M'` is `M` cut along the family of spheres, with the ends capped by points. -/
structure IsCutAlong (F : Set (Set M.carrier)) (g : M.carrier → M'.carrier) : Prop where
  /-- The family consists of disjoint spheres. -/
  isSphereFamily : IsSphereFamily F
  /-- All but finitely many points come from the cut manifold. -/
  isPuncturing : IsPuncturing (cut F) g
  /-- Orientation is preserved. -/
  preservesOn : M.orientation.PreservesOn M'.orientation g (cut F)

namespace IsCutAlong

variable {F : Set (Set M.carrier)} {g : M.carrier → M'.carrier} (h : IsCutAlong F g)
  {G : Set (Set M'.carrier)}
include h

/-- The part of the cut manifold over an open set is a copy of it. -/
theorem isPuncturedCopy {P : Set M'.carrier} (hP : IsOpen P) :
    IsPuncturedCopy g (cut F ∩ g ⁻¹' P) P := by
  have := M.isTopologicalManifold.t2Space
  have hU := h.isSphereFamily.isOpen_cut
  have hQ : IsOpen (cut F ∩ g ⁻¹' P) := h.isPuncturing.continuousOn.isOpen_inter_preimage hU hP
  refine ⟨hQ, isOpenEmbedding_domRestrict_mono hU h.isPuncturing.1 hQ inter_subset_left,
    preservesOn_mono M.isTopologicalManifold h.preservesOn hU hQ inter_subset_left,
    fun x hx => hx.2, h.isPuncturing.2.subset ?_⟩
  rintro y ⟨hy, hyQ⟩ ⟨x, hx, rfl⟩
  exact hyQ ⟨x, ⟨hx, hy⟩, rfl⟩

omit h in
/-- Off the new points a set is the image of its part of the cut manifold. -/
theorem image_part {S : Set M'.carrier} (hS : S ⊆ g '' cut F) : g '' (cut F ∩ g ⁻¹' S) = S := by
  rw [image_inter_preimage, inter_eq_right]
  exact hS

/-- The spheres of the cut and those of the capped manifold. -/
theorem isSphereFamily_union (hG : IsSphereFamily G) (hGg : (g '' cut F)ᶜ ⊆ cut G) :
    IsSphereFamily (F ∪ (fun S => cut F ∩ g ⁻¹' S) '' G) := by
  have := M.isTopologicalManifold.t2Space
  have hU := h.isSphereFamily.isOpen_cut
  have hGs : ∀ S ∈ G, S ⊆ g '' cut F := fun S hS x hx => not_not.1 fun hxg =>
    hGg hxg ⟨S, hS, hx⟩
  refine ⟨h.isSphereFamily.finite.union (hG.finite.image _), pairwiseDisjoint_union.2
    ⟨h.isSphereFamily.pairwiseDisjoint, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
    exact ((hG.pairwiseDisjoint hS hT fun e => hne (by rw [e])).preimage g).mono
      inter_subset_right inter_subset_right
  · rintro S hS _ ⟨T, -, rfl⟩ -
    exact disjoint_left.2 fun x hx hxT => hxT.1 ⟨S, hS, hx⟩
  · rintro _ (hS | ⟨S, hS, rfl⟩)
    · exact h.isSphereFamily.isBicollared _ hS
    · obtain ⟨c, hc, hcS, hcr⟩ := (hG.isBicollared S hS).exists_collar_subset
        (h.isPuncturing.isOpen_image Subset.rfl hU) (hGs S hS)
      choose d hd hdc using fun q => hcr ⟨q, rfl⟩
      let d' : _ → cut F := fun q => ⟨d q, hd q⟩
      have hd' : IsOpenEmbedding d' := .of_comp _ h.isPuncturing.1 (show IsOpenEmbedding
        ((cut F).domRestrict g ∘ d') from (funext hdc : (cut F).domRestrict g ∘ d' = c) ▸ hc)
      refine ⟨d, hU.isOpenEmbedding_subtypeVal.comp hd', ?_⟩
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨hd _, hcS.subset ⟨v, (hdc _).symm⟩⟩
      · rintro ⟨hx, hxS⟩
        obtain ⟨v, hv⟩ := hcS.superset hxS
        exact ⟨v, h.isPuncturing.injOn (hd _) hx ((hdc _).trans hv)⟩

/-- The pieces are those of the capped manifold. -/
theorem cutComponents_union (hG : IsSphereFamily G) :
    cutComponents (F ∪ (fun S => cut F ∩ g ⁻¹' S) '' G) =
      (fun P => cut F ∩ g ⁻¹' P) '' cutComponents G := by
  have := M'.isTopologicalManifold.t2Space
  have := M'.isTopologicalManifold.locallyPathConnectedSpace
  refine cutComponents_eq_of_partition ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩
    exact (h.isPuncturedCopy (hG.isOpen_of_mem hP)).isOpen
  · rintro _ ⟨P, hP, rfl⟩
    exact (h.isPuncturedCopy (hG.isOpen_of_mem hP)).isPreconnected (hG.isOpen_of_mem hP)
      (cutComponents_spec hP).1
  · rintro _ ⟨P, hP, rfl⟩
    exact (h.isPuncturedCopy (hG.isOpen_of_mem hP)).nonempty (hG.isOpen_of_mem hP)
      (cutComponents_spec hP).2.1
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩ hne
    exact ((pairwiseDisjoint_cutComponents hP hP' fun e => hne (by rw [e])).preimage g).mono
      inter_subset_right inter_subset_right
  · have hG' : ⋃₀ cutComponents G = cut G := sUnion_cutComponents
    ext x
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, hx, hxP⟩ ⟨_, hS | ⟨S, hS, rfl⟩, hxS⟩
      · exact hx ⟨_, hS, hxS⟩
      · exact hG'.subset ⟨P, hP, hxP⟩ ⟨S, hS, hxS.2⟩
    · intro hx
      have hxF : x ∈ cut F := fun ⟨S, hS, hxS⟩ => hx ⟨S, .inl hS, hxS⟩
      obtain ⟨P, hP, hxP⟩ := hG'.superset (show g x ∈ cut G from fun ⟨S, hS, hxS⟩ =>
        hx ⟨_, .inr ⟨S, hS, rfl⟩, hxF, hxS⟩)
      exact ⟨_, ⟨P, hP, rfl⟩, hxF, hxP⟩

/-- **A decomposition of the capped manifold** gives one of the manifold, with the spheres of the
cut as further spheres and the same pieces. -/
theorem isDecomposition (hG : IsDecomposition G) (hGg : (g '' cut F)ᶜ ⊆ cut G) :
    ∃ H : Set (Set M.carrier), IsDecomposition H ∧ H.ncard = F.ncard + G.ncard ∧
      (cutComponents H).ncard = (cutComponents G).ncard ∧
      ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) → capCount H Y = capCount G Y := by
  have := M'.isTopologicalManifold.t2Space
  have := M'.isTopologicalManifold.locallyPathConnectedSpace
  have hH := h.isSphereFamily_union hG.isSphereFamily hGg
  have hcomp := h.cutComponents_union hG.isSphereFamily
  have hcopy : ∀ P ∈ cutComponents G, IsPuncturedCopy g (cut F ∩ g ⁻¹' P) P := fun P hP =>
    h.isPuncturedCopy (hG.isSphereFamily.isOpen_of_mem hP)
  have hinj : InjOn (fun P => cut F ∩ g ⁻¹' P) (cutComponents G) := by
    intro P hP P' hP' e
    by_contra hne
    obtain ⟨x, hx⟩ := (hcopy P hP).nonempty (hG.isSphereFamily.isOpen_of_mem hP)
      (cutComponents_spec hP).2.1
    exact disjoint_left.1 (pairwiseDisjoint_cutComponents hP hP' hne) hx.2 (e.subset hx).2
  refine ⟨_, ⟨hH, ?_⟩, ?_, ?_, fun Y hY => ?_⟩
  · rw [hcomp]
    rintro _ ⟨P, hP, rfl⟩
    exact (hcopy P hP).isGoodPiece (hG.isSphereFamily.isOpen_of_mem hP) (hG.isGoodPiece P hP)
  · rw [ncard_union_eq ?_ h.isSphereFamily.finite (hG.isSphereFamily.finite.image _),
      InjOn.ncard_image]
    · intro S hS T hT e
      rw [← image_part (S := S) fun x hx => not_not.1 fun hxg => hGg hxg ⟨S, hS, hx⟩,
        ← image_part (S := T) fun x hx => not_not.1 fun hxg => hGg hxg ⟨T, hT, hx⟩]
      exact congrArg (g '' ·) e
    · refine disjoint_left.2 ?_
      rintro _ hS ⟨T, -, rfl⟩
      obtain ⟨x, hx⟩ := (h.isSphereFamily.isBicollared _ hS).isConnected.nonempty
      exact hx.1 ⟨_, hS, hx⟩
  · rw [hcomp, hinj.ncard_image]
  · have hset : {P ∈ (fun P => cut F ∩ g ⁻¹' P) '' cutComponents G | CapsTo P Y} =
        (fun P => cut F ∩ g ⁻¹' P) '' {P ∈ cutComponents G | CapsTo P Y} := by
      have hiff : ∀ P ∈ cutComponents G, CapsTo (cut F ∩ g ⁻¹' P) Y ↔ CapsTo P Y := fun P hP =>
        (hcopy P hP).capsTo_iff (hG.isSphereFamily.isOpen_of_mem hP) (cutComponents_spec hP).1
          (cutComponents_spec hP).2.1 (hG.isGoodPiece P hP) hY
      ext P
      constructor
      · rintro ⟨⟨P, hP, rfl⟩, hPY⟩
        exact ⟨P, ⟨hP, (hiff P hP).1 hPY⟩, rfl⟩
      · rintro ⟨P, ⟨hP, hPY⟩, rfl⟩
        exact ⟨⟨P, hP, rfl⟩, (hiff P hP).2 hPY⟩
    rw [capCount, hcomp, hset, (hinj.mono fun P hP => hP.1).ncard_image, capCount]

end IsCutAlong

end UniversalPairing
