/-
Decompositions of three-manifolds by spheres, in two parts and after puncturing.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopGlue
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Family

/-!
# Decompositions of possibly disconnected manifolds

A decomposition by spheres (`KneserMilnor.IsDecomposition`) of a manifold in two parts is one of
each part, and its counts are the sums of theirs.

## Main definitions and results

* `UniversalPairing.IsPuncturedCopy g Q P`: the map makes `Q` the set `P` less finitely many
  points.
-/

open Set Metric Filter Function Topology TopManifold KneserMilnor

noncomputable section

namespace UniversalPairing

universe u

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

variable {M M' Y : OrientedManifold.{u} 3} {g : M.carrier → M'.carrier} {Q : Set M.carrier}
  {P : Set M'.carrier}

/-- The map embeds the open set `Q` onto `P` less finitely many points and preserves
orientation. -/
structure IsPuncturedCopy (g : M.carrier → M'.carrier) (Q : Set M.carrier)
    (P : Set M'.carrier) : Prop where
  /-- The first set is open. -/
  isOpen : IsOpen Q
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding (Q.domRestrict g)
  /-- Orientation is preserved. -/
  preservesOn : M.orientation.PreservesOn M'.orientation g Q
  /-- The image lies in the second set. -/
  mapsTo : MapsTo g Q P
  /-- Finitely many points are missing. -/
  finite : (P \ g '' Q).Finite

namespace IsPuncturedCopy

/-- Puncturings of the larger set puncture the smaller. -/
theorem isPuncturing_comp (h : IsPuncturedCopy g Q P) {Z : Type*} [TopologicalSpace Z]
    (hP : IsOpen P) {e : M'.carrier → Z} (he : IsPuncturing P e) : IsPuncturing Q (e ∘ g) := by
  constructor
  · let k : Q → P := fun x => ⟨g x, h.mapsTo x.2⟩
    have hk : IsOpenEmbedding k := .of_comp _ hP.isOpenEmbedding_subtypeVal h.isOpenEmbedding
    exact he.1.comp hk
  · refine (he.2.union (h.finite.image e)).subset fun y hy => ?_
    by_cases hyP : y ∈ e '' P
    · obtain ⟨x, hx, rfl⟩ := hyP
      refine .inr ⟨x, ⟨hx, fun hxg => hy ?_⟩, rfl⟩
      rw [image_comp]
      exact mem_image_of_mem e hxg
    · exact .inl hyP

/-- A trivial piece has trivial copies. -/
theorem isTrivialPiece (h : IsPuncturedCopy g Q P) (hP : IsOpen P) :
    IsTrivialPiece P → IsTrivialPiece Q := fun ⟨e, he⟩ => ⟨e ∘ g, h.isPuncturing_comp hP he⟩

/-- Copies are capped as the piece is. -/
theorem capsTo (h : IsPuncturedCopy g Q P) (hP : IsOpen P) : CapsTo P Y → CapsTo Q Y :=
  fun ⟨hY, e, he, ho⟩ => ⟨hY, e ∘ g, h.isPuncturing_comp hP he,
    preservesOn_comp M'.isTopologicalManifold hP h.preservesOn ho fun _ hx _ => h.mapsTo hx⟩

/-- The image is the second set less the missing points. -/
theorem image_eq (h : IsPuncturedCopy g Q P) : g '' Q = P \ (P \ g '' Q) := by
  rw [sdiff_sdiff_right_self]
  exact (inter_eq_right.2 h.mapsTo.image_subset).symm

/-- A copy of a connected set is connected. -/
theorem isPreconnected (h : IsPuncturedCopy g Q P) (hP : IsOpen P) (hPc : IsPreconnected P) :
    IsPreconnected Q := by
  have h1 := isPreconnected_diff_finite M'.isTopologicalManifold hP hPc h.finite
  rw [← h.image_eq] at h1
  have h2 : IsPreconnected (univ : Set Q) := by
    rw [← h.isOpenEmbedding.isInducing.isPreconnected_image, image_univ, range_domRestrict]
    exact h1
  have h3 := h2.image _ continuous_subtype_val.continuousOn
  rwa [image_univ, Subtype.range_coe] at h3

/-- A copy of a nonempty set is nonempty. -/
theorem nonempty (h : IsPuncturedCopy g Q P) (hP : IsOpen P) (hPn : P.Nonempty) : Q.Nonempty := by
  obtain ⟨y, hyP, hy⟩ := (dense_compl_finite M'.isTopologicalManifold h.finite).inter_open_nonempty
    P hP hPn
  obtain ⟨x, hx, -⟩ : y ∈ g '' Q := by_contra fun hyg => hy ⟨hyP, hyg⟩
  exact ⟨x, hx⟩

/-- Copies of good pieces are good. -/
theorem isGoodPiece (h : IsPuncturedCopy g Q P) (hP : IsOpen P) (hg : IsGoodPiece P) :
    IsGoodPiece Q :=
  hg.imp (h.isTrivialPiece hP) fun ⟨Y, hY, hi⟩ => ⟨Y, h.capsTo hP hY, hi⟩

/-- A good piece and its copy are capped by the same manifolds other than the sphere. -/
theorem capsTo_iff (h : IsPuncturedCopy g Q P) (hP : IsOpen P) (hPc : IsPreconnected P)
    (hPn : P.Nonempty) (hg : IsGoodPiece P) (hY : ¬ Nonempty (Y.carrier ≃ₜ S3)) :
    CapsTo Q Y ↔ CapsTo P Y := by
  refine ⟨fun hQ => ?_, h.capsTo hP⟩
  rcases hg with ht | ⟨Y₀, hY₀, -⟩
  · exact absurd (hQ.nonempty_homeomorph_of_trivial (h.isTrivialPiece hP ht)) hY
  · exact hY₀.of_homeomorphic ((h.capsTo hP hY₀).unique h.isOpen (h.isPreconnected hP hPc)
      (h.nonempty hP hPn) hQ)

end IsPuncturedCopy

/-- An open embedding makes an open set a copy of its image. -/
theorem isPuncturedCopy_image (hi : IsOpenEmbedding g)
    (ho : M.orientation.PreservesOn M'.orientation g univ) (hQ : IsOpen Q) :
    IsPuncturedCopy g Q (g '' Q) :=
  ⟨hQ, hi.comp hQ.isOpenEmbedding_subtypeVal,
    preservesOn_mono M.isTopologicalManifold ho isOpen_univ hQ (subset_univ Q), mapsTo_image g Q,
    by simp⟩

/-- An open embedding makes the image of an open set a copy of the set. -/
theorem exists_isPuncturedCopy_of_image (hi : IsOpenEmbedding g)
    (ho : M.orientation.PreservesOn M'.orientation g univ) (hQ : IsOpen Q) (hQn : Q.Nonempty) :
    ∃ k : M'.carrier → M.carrier, IsPuncturedCopy k (g '' Q) Q := by
  have : Nonempty M.carrier := ⟨hQn.some⟩
  have he : IsOpenEmbedding (Q.domRestrict g) := hi.comp hQ.isOpenEmbedding_subtypeVal
  obtain ⟨k, hk, hke, hki⟩ := exists_leftInverse hQ he
  exact ⟨k, hi.isOpenMap Q hQ, hke, preservesOn_leftInverse hQ he
    (preservesOn_mono M.isTopologicalManifold ho isOpen_univ hQ (subset_univ Q)) hk,
    fun y hy => hki ▸ mem_image_of_mem k hy, by rw [hki]; simp⟩

variable {A B : OrientedManifold.{u} 3} {i : A.carrier → M.carrier} {j : B.carrier → M.carrier}
  {F : Set (Set A.carrier)} {G : Set (Set B.carrier)}

/-- An oriented manifold consists of two disjoint open parts. -/
structure IsTwoParts (i : A.carrier → M.carrier) (j : B.carrier → M.carrier) : Prop where
  /-- The first part is embedded. -/
  left : IsOpenEmbedding i
  /-- The second part is embedded. -/
  right : IsOpenEmbedding j
  /-- The first part has its own orientation. -/
  preservesOn_left : A.orientation.PreservesOn M.orientation i univ
  /-- The second part has its own orientation. -/
  preservesOn_right : B.orientation.PreservesOn M.orientation j univ
  /-- The parts are disjoint. -/
  disjoint : Disjoint (range i) (range j)
  /-- The parts cover the manifold. -/
  cover : range i ∪ range j = univ

/-- The families of two parts as a family of the whole. -/
def sumFamily (i : A.carrier → M.carrier) (j : B.carrier → M.carrier) (F : Set (Set A.carrier))
    (G : Set (Set B.carrier)) : Set (Set M.carrier) :=
  (i '' ·) '' F ∪ (j '' ·) '' G

namespace IsTwoParts

variable (h : IsTwoParts i j)
include h

/-- The two parts may be exchanged. -/
theorem symm : IsTwoParts j i :=
  ⟨h.right, h.left, h.preservesOn_right, h.preservesOn_left, h.disjoint.symm,
    (union_comm _ _).trans h.cover⟩

/-- The images of sets in the two parts are disjoint. -/
theorem disjoint_image (S : Set A.carrier) (T : Set B.carrier) : Disjoint (i '' S) (j '' T) :=
  h.disjoint.mono (image_subset_range i S) (image_subset_range j T)

/-- Families of nonempty sets of the two parts are disjoint. -/
theorem disjoint_families (hF : ∀ S ∈ F, S.Nonempty) :
    Disjoint ((i '' ·) '' F) ((j '' ·) '' G) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨S, hS, rfl⟩ ⟨T, -, hT⟩
  have hd := h.disjoint_image S T
  rw [show j '' T = i '' S from hT] at hd
  exact ((hF S hS).image i).ne_empty (disjoint_self.1 hd)

/-- The number of sets of the whole is the sum of the numbers of the parts. -/
theorem ncard_sumFamily (hF : ∀ S ∈ F, S.Nonempty) (hFf : F.Finite) (hGf : G.Finite) :
    (sumFamily i j F G).ncard = F.ncard + G.ncard := by
  rw [sumFamily, ncard_union_eq (h.disjoint_families hF) (hFf.image _) (hGf.image _),
    ncard_image_of_injective _ (image_injective.2 h.left.injective),
    ncard_image_of_injective _ (image_injective.2 h.right.injective)]

/-- Families of spheres of the parts give one of the whole. -/
theorem isSphereFamily (hF : IsSphereFamily F) (hG : IsSphereFamily G) :
    IsSphereFamily (sumFamily i j F G) := by
  have key : ∀ {A : OrientedManifold.{u} 3} {i : A.carrier → M.carrier} {F : Set (Set A.carrier)},
      IsOpenEmbedding i → IsSphereFamily F → IsSphereFamily ((i '' ·) '' F) := by
    intro A i F hi hF
    refine ⟨hF.finite.image _, ?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
      exact disjoint_image_of_injective hi.injective
        (hF.pairwiseDisjoint hS hT fun e => hne (congrArg (i '' ·) e))
    · rintro _ ⟨S, hS, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hF.isBicollared S hS
      exact ⟨i ∘ c, hi.comp hc, range_comp i fun x => c (x, (0 : ℝ))⟩
  have h1 := key h.left hF
  have h2 := key h.right hG
  refine ⟨h1.finite.union h2.finite, ?_, fun S hS => hS.elim (h1.isBicollared S)
    (h2.isBicollared S)⟩
  refine pairwiseDisjoint_union.2 ⟨h1.pairwiseDisjoint, h2.pairwiseDisjoint, ?_⟩
  rintro _ ⟨S, -, rfl⟩ _ ⟨T, -, rfl⟩ -
  exact h.disjoint_image S T

/-- The pieces of the whole are those of the parts. -/
theorem cutComponents_sumFamily (hF : IsSphereFamily F) (hG : IsSphereFamily G) :
    cutComponents (sumFamily i j F G) = sumFamily i j (cutComponents F) (cutComponents G) := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.locallyPathConnectedSpace
  have := B.isTopologicalManifold.locallyPathConnectedSpace
  refine cutComponents_eq_of_partition ?_ ?_ ?_ ?_ ?_
  · rintro _ (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact h.left.isOpenMap P (hF.isOpen_of_mem hP)
    · exact h.right.isOpenMap P (hG.isOpen_of_mem hP)
  · rintro _ (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact (cutComponents_spec hP).1.image i h.left.continuous.continuousOn
    · exact (cutComponents_spec hP).1.image j h.right.continuous.continuousOn
  · rintro _ (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact (cutComponents_spec hP).2.1.image i
    · exact (cutComponents_spec hP).2.1.image j
  · refine pairwiseDisjoint_union.2 ⟨?_, ?_, ?_⟩
    · rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩ hne
      exact disjoint_image_of_injective h.left.injective
        (pairwiseDisjoint_cutComponents hP hP' fun e => hne (congrArg (i '' ·) e))
    · rintro _ ⟨P, hP, rfl⟩ _ ⟨P', hP', rfl⟩ hne
      exact disjoint_image_of_injective h.right.injective
        (pairwiseDisjoint_cutComponents hP hP' fun e => hne (congrArg (j '' ·) e))
    · rintro _ ⟨P, -, rfl⟩ _ ⟨P', -, rfl⟩ -
      exact h.disjoint_image P P'
  · rw [sumFamily, sUnion_union, ← image_sUnion, ← image_sUnion, sUnion_cutComponents,
      sUnion_cutComponents, cut, cut, cut, sumFamily, sUnion_union, ← image_sUnion, ← image_sUnion]
    refine eq_compl_iff_isCompl.2 ⟨?_, ?_⟩
    · exact disjoint_union_left.2 ⟨disjoint_union_right.2
        ⟨disjoint_image_of_injective h.left.injective disjoint_compl_left, h.disjoint_image _ _⟩,
        disjoint_union_right.2 ⟨(h.disjoint_image _ _).symm,
          disjoint_image_of_injective h.right.injective disjoint_compl_left⟩⟩
    · refine codisjoint_iff.2 (show _ ∪ _ = univ from ?_)
      rw [union_union_union_comm, ← image_union, ← image_union, compl_union_self,
        compl_union_self, image_univ, image_univ, h.cover]

/-- Every family of spheres of the whole comes from the parts. -/
theorem exists_eq_sumFamily {H : Set (Set M.carrier)} (hH : IsSphereFamily H) :
    ∃ (F : Set (Set A.carrier)) (G : Set (Set B.carrier)), IsSphereFamily F ∧ IsSphereFamily G ∧
      H = sumFamily i j F G := by
  have key : ∀ {A : OrientedManifold.{u} 3} {i : A.carrier → M.carrier}, IsOpenEmbedding i →
      IsSphereFamily ((i '' ·) ⁻¹' H) := by
    intro A i hi
    refine ⟨hH.finite.preimage (image_injective.2 hi.injective).injOn, ?_, fun S hS => ?_⟩
    · exact fun S hS T hT hne => (disjoint_image_iff hi.injective).1
        (hH.pairwiseDisjoint hS hT fun e => hne (image_injective.2 hi.injective e))
    · obtain ⟨c, hc, hcS, hcr⟩ := (hH.isBicollared _ hS).exists_collar_subset hi.isOpen_range
        (image_subset_range i S)
      choose d hd using fun q => hcr ⟨q, rfl⟩
      refine ⟨d, .of_comp _ hi (show IsOpenEmbedding (i ∘ d) from (funext hd : i ∘ d = c) ▸ hc), ?_⟩
      exact image_injective.2 hi.injective ((range_comp i fun x => d (x, 0)).symm.trans
        ((congrArg range (funext fun x => hd (x, 0))).trans hcS))
  refine ⟨(i '' ·) ⁻¹' H, (j '' ·) ⁻¹' H, key h.left, key h.right, subset_antisymm ?_ ?_⟩
  · intro S hS
    rcases (hH.isBicollared S hS).isConnected.isPreconnected.subset_or_subset h.left.isOpen_range
      h.right.isOpen_range h.disjoint (h.cover ▸ subset_univ S) with hs | hs
    · exact .inl ⟨i ⁻¹' S, by simpa [image_preimage_eq_of_subset hs] using hS,
        image_preimage_eq_of_subset hs⟩
    · exact .inr ⟨j ⁻¹' S, by simpa [image_preimage_eq_of_subset hs] using hS,
        image_preimage_eq_of_subset hs⟩
  · rintro _ (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩) <;> exact hS

/-- A family of spheres decomposes the whole exactly when it decomposes both parts. -/
theorem isDecomposition_sumFamily_iff (hF : IsSphereFamily F) (hG : IsSphereFamily G) :
    IsDecomposition (sumFamily i j F G) ↔ IsDecomposition F ∧ IsDecomposition G := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.locallyPathConnectedSpace
  have := B.isTopologicalManifold.locallyPathConnectedSpace
  constructor
  · intro hH
    refine ⟨⟨hF, fun P hP => ?_⟩, ⟨hG, fun P hP => ?_⟩⟩
    · have hPo := hF.isOpen_of_mem hP
      exact (isPuncturedCopy_image h.left h.preservesOn_left hPo).isGoodPiece
        (h.left.isOpenMap P hPo) (hH.isGoodPiece _
          (h.cutComponents_sumFamily hF hG ▸ .inl ⟨P, hP, rfl⟩))
    · have hPo := hG.isOpen_of_mem hP
      exact (isPuncturedCopy_image h.right h.preservesOn_right hPo).isGoodPiece
        (h.right.isOpenMap P hPo) (hH.isGoodPiece _
          (h.cutComponents_sumFamily hF hG ▸ .inr ⟨P, hP, rfl⟩))
  · rintro ⟨hF', hG'⟩
    refine ⟨h.isSphereFamily hF hG, fun P hP => ?_⟩
    rw [h.cutComponents_sumFamily hF hG] at hP
    rcases hP with ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩
    · have hPo := hF.isOpen_of_mem hP
      obtain ⟨k, hk⟩ := exists_isPuncturedCopy_of_image h.left h.preservesOn_left hPo
        (cutComponents_spec hP).2.1
      exact hk.isGoodPiece hPo (hF'.isGoodPiece P hP)
    · have hPo := hG.isOpen_of_mem hP
      obtain ⟨k, hk⟩ := exists_isPuncturedCopy_of_image h.right h.preservesOn_right hPo
        (cutComponents_spec hP).2.1
      exact hk.isGoodPiece hPo (hG'.isGoodPiece P hP)

/-- The number of pieces capped by a manifold is the sum of the numbers for the parts. -/
theorem capCount_sumFamily (hF : IsSphereFamily F) (hG : IsSphereFamily G)
    (hFf : (cutComponents F).Finite) (hGf : (cutComponents G).Finite) (Y : OrientedManifold.{u} 3) :
    capCount (sumFamily i j F G) Y = capCount F Y + capCount G Y := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.locallyPathConnectedSpace
  have := B.isTopologicalManifold.locallyPathConnectedSpace
  have hset : {P ∈ cutComponents (sumFamily i j F G) | CapsTo P Y} =
      sumFamily i j {P ∈ cutComponents F | CapsTo P Y} {P ∈ cutComponents G | CapsTo P Y} := by
    rw [h.cutComponents_sumFamily hF hG]
    ext P
    constructor
    · rintro ⟨⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩, hY⟩
      · exact .inl ⟨P, ⟨hP, (isPuncturedCopy_image h.left h.preservesOn_left
          (hF.isOpen_of_mem hP)).capsTo (h.left.isOpenMap P (hF.isOpen_of_mem hP)) hY⟩, rfl⟩
      · exact .inr ⟨P, ⟨hP, (isPuncturedCopy_image h.right h.preservesOn_right
          (hG.isOpen_of_mem hP)).capsTo (h.right.isOpenMap P (hG.isOpen_of_mem hP)) hY⟩, rfl⟩
    · rintro (⟨P, ⟨hP, hY⟩, rfl⟩ | ⟨P, ⟨hP, hY⟩, rfl⟩)
      · obtain ⟨k, hk⟩ := exists_isPuncturedCopy_of_image h.left h.preservesOn_left
          (hF.isOpen_of_mem hP) (cutComponents_spec hP).2.1
        exact ⟨.inl ⟨P, hP, rfl⟩, hk.capsTo (hF.isOpen_of_mem hP) hY⟩
      · obtain ⟨k, hk⟩ := exists_isPuncturedCopy_of_image h.right h.preservesOn_right
          (hG.isOpen_of_mem hP) (cutComponents_spec hP).2.1
        exact ⟨.inr ⟨P, hP, rfl⟩, hk.capsTo (hG.isOpen_of_mem hP) hY⟩
  rw [capCount, hset, h.ncard_sumFamily (fun P hP => (cutComponents_spec hP.1).2.1)
    (hFf.subset fun P hP => hP.1) (hGf.subset fun P hP => hP.1)]
  rfl

/-- The number of spheres less that of pieces is the sum of those for the parts. -/
theorem excess_sumFamily (hF : IsDecomposition F) (hG : IsDecomposition G)
    (hFf : (cutComponents F).Finite) (hGf : (cutComponents G).Finite) :
    excess (sumFamily i j F G) = excess F + excess G - 1 := by
  rw [excess, excess, excess, h.cutComponents_sumFamily hF.isSphereFamily hG.isSphereFamily,
    h.ncard_sumFamily (fun S hS => (hF.isSphereFamily.isBicollared S hS).isConnected.nonempty)
      hF.isSphereFamily.finite hG.isSphereFamily.finite,
    h.ncard_sumFamily (fun P hP => (cutComponents_spec hP).2.1) hFf hGf]
  push_cast
  ring

end IsTwoParts

/-- The manifold has decompositions, and all of them have finitely many pieces and the same
counts. -/
structure HasCounts (M : OrientedManifold.{u} 3) : Prop where
  /-- There is a decomposition. -/
  exists_isDecomposition : ∃ F : Set (Set M.carrier), IsDecomposition F
  /-- There are finitely many pieces. -/
  finite_cutComponents : ∀ F : Set (Set M.carrier), IsDecomposition F → (cutComponents F).Finite
  /-- The counts agree. -/
  isEquivalent : ∀ F G : Set (Set M.carrier), IsDecomposition F → IsDecomposition G →
    IsEquivalent F G

/-- A manifold in two parts has counts when its parts do. -/
theorem IsTwoParts.hasCounts (h : IsTwoParts i j) (hA : HasCounts A) (hB : HasCounts B) :
    HasCounts M := by
  have hsplit : ∀ H : Set (Set M.carrier), IsDecomposition H → ∃ (F : Set (Set A.carrier))
      (G : Set (Set B.carrier)), IsDecomposition F ∧ IsDecomposition G ∧ H = sumFamily i j F G := by
    intro H hH
    obtain ⟨F, G, hF, hG, rfl⟩ := h.exists_eq_sumFamily hH.isSphereFamily
    obtain ⟨hF', hG'⟩ := (h.isDecomposition_sumFamily_iff hF hG).1 hH
    exact ⟨F, G, hF', hG', rfl⟩
  refine ⟨?_, fun H hH => ?_, fun H H' hH hH' => ?_⟩
  · obtain ⟨F, hF⟩ := hA.exists_isDecomposition
    obtain ⟨G, hG⟩ := hB.exists_isDecomposition
    exact ⟨_, (h.isDecomposition_sumFamily_iff hF.isSphereFamily hG.isSphereFamily).2 ⟨hF, hG⟩⟩
  · obtain ⟨F, G, hF, hG, rfl⟩ := hsplit H hH
    rw [h.cutComponents_sumFamily hF.isSphereFamily hG.isSphereFamily]
    exact ((hA.finite_cutComponents F hF).image _).union ((hB.finite_cutComponents G hG).image _)
  · obtain ⟨F, G, hF, hG, rfl⟩ := hsplit H hH
    obtain ⟨F', G', hF', hG', rfl⟩ := hsplit H' hH'
    have hx := fun {F G} hF hG => h.excess_sumFamily (F := F) (G := G) hF hG
      (hA.finite_cutComponents F hF) (hB.finite_cutComponents G hG)
    obtain ⟨h1, h2⟩ := hA.isEquivalent F F' hF hF'
    obtain ⟨h3, h4⟩ := hB.isEquivalent G G' hG hG'
    refine ⟨by rw [hx hF hG, hx hF' hG', h1, h3], fun Y hY => ?_⟩
    rw [h.capCount_sumFamily hF.isSphereFamily hG.isSphereFamily (hA.finite_cutComponents F hF)
      (hB.finite_cutComponents G hG), h.capCount_sumFamily hF'.isSphereFamily hG'.isSphereFamily
      (hA.finite_cutComponents F' hF') (hB.finite_cutComponents G' hG'), h2 Y hY, h4 Y hY]

end UniversalPairing
