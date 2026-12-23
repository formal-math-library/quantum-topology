/-
The vertices at the boundary of two manifolds agree in the common completion of their groups.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Conclusion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.Rigidity
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Bands
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.BoundaryVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.LeastCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Surface

/-!
# The vertices at the boundary in the common completion

Two three-manifolds with the same boundary surface are cut along least families of tori.  An arc
from the base point to a component of the surface gives a vertex of the tree of the cut, a leaf over
a torus and a lifted piece otherwise.  If the components of the surface are conjugate in a common
completion of the groups of the manifolds, then the conjugating elements carry the elements that
move one of these vertices to another in the one tree to those in the other tree.

## Main results

* `UniversalPairing.boundaryInclusion_mem_torusBoundary_iff`: the boundary tori.
* `UniversalPairing.exists_smul_boundaryVertex_iff`: the vertices agree.
-/

noncomputable section

open Set Function Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Manifold3 (IsTorusDecomposition SeifertFibration)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- The boundary tori are the components of the surface that are tori. -/
theorem boundaryInclusion_mem_torusBoundary_iff {s : S.carrier} :
    boundaryInclusion A s ∈ torusBoundary A.carrier ↔
      Nonempty (connectedComponent s ≃ₜ Circle × Circle) := by
  have hb : boundaryInclusion A s ∈ Canon.manifoldBoundary 3 A.carrier := (boundaryHomeomorph A s).2
  let ψ : connectedComponentIn (Canon.manifoldBoundary 3 A.carrier) (boundaryInclusion A s) ≃ₜ
      connectedComponent s :=
    ((Homeomorph.setCongr (connectedComponentIn_eq_image hb)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
        ((boundaryHomeomorph A).subtype fun y =>
          (apply_mem_connectedComponent_iff (boundaryHomeomorph A)).symm).symm
  exact ⟨fun ⟨_, ⟨e⟩⟩ => ⟨ψ.symm.trans e⟩, fun ⟨e⟩ => ⟨hb, ⟨ψ.trans e⟩⟩⟩

/-- The boundary lies off the collar of a least cut. -/
theorem IsLeastCut.boundaryInclusion_mem {C : TwoSidedCut A.carrier} (h : IsLeastCut C)
    (s : S.carrier) : boundaryInclusion A s ∈ cutSet C.collar := fun ⟨p, _, hp⟩ =>
  (𝓡∂ 3).disjoint_interior_boundary.le_bot ⟨h.range_subset_interior ⟨p, hp⟩,
    A.isBoundary_boundaryMap.2.2.1 ▸ mem_range_self s⟩

section Leaf

variable {C : TwoSidedCut A.carrier} {a : A.carrier} {s t : S.carrier}
  (g : Path a (boundaryInclusion A s)) (g' : Path a (boundaryInclusion A t))

/-- The vertices of components that are no tori are lifted pieces. -/
theorem boundaryVertex_of_isEmpty (h : boundaryInclusion A s ∈ C.surfaceᶜ)
    (hs : IsEmpty (connectedComponent s ≃ₜ Circle × Circle)) :
    boundaryVertex h g = .inl (Piece.of h (qmk g)) :=
  boundaryVertex_of_notMem _ (fun h => not_isEmpty_iff.2
    (boundaryInclusion_mem_torusBoundary_iff.1 h) hs) g

/-- The vertices of tori are leaves. -/
theorem boundaryVertex_of_nonempty (h : boundaryInclusion A s ∈ C.surfaceᶜ)
    (hs : Nonempty (connectedComponent s ≃ₜ Circle × Circle)) :
    boundaryVertex h g = .inr (Piece.of (boundaryInclusion_mem_torusBoundary_iff.2 hs) (qmk g)) :=
  boundaryVertex_of_mem _ _ g

/-- Leaves over different tori are not equivalent. -/
theorem mem_connectedComponent_of_smul_eq (hs : boundaryInclusion A s ∈ torusBoundary A.carrier)
    (ht : boundaryInclusion A t ∈ torusBoundary A.carrier) {x : FundamentalGroup A.carrier a}
    (hx : x • Piece.of hs (qmk g) = Piece.of ht (qmk g')) : t ∈ connectedComponent s := by
  obtain ⟨η, hη, -⟩ := (smul_of_eq_of_iff hs ht g g' x).1 hx
  let η' : Path (boundaryHomeomorph A s) (boundaryHomeomorph A t) :=
    ⟨⟨fun t => ⟨η t, (hη t).1⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  exact (apply_mem_connectedComponent_iff (boundaryHomeomorph A)).1
    ((isPreconnected_range η'.continuous).subset_connectedComponent ⟨0, η'.source⟩ ⟨1, η'.target⟩)

end Leaf

variable [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]

/-- The pieces of a least cut at the components of the surface that are no tori have no essential
tori. -/
theorem IsLeastCut.isGeomAtoroidal_outerPiece (hA : Manifold3.IsIrreducible A.carrier)
    (hAi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    {C : TwoSidedCut A.carrier} (h : IsLeastCut C) {F : TopBandFamily A.carrier}
    (hF : F.cut = cutSet C.collar) (v : OuterPiece A F) : IsGeomAtoroidal v.1 := by
  have := secondCountableTopology_carrier A
  obtain ⟨_, i, rfl⟩ := v
  have hx := h.boundaryInclusion_mem (Quotient.out i.1)
  have hb := (boundaryHomeomorph A (Quotient.out i.1)).2
  have hP := h.isTorusPiece ⟨A.orientation⟩ hA
    (isPi1Injective_boundary (s := id) (fun x => ⟨x, mem_connectedComponent⟩) hAi) ⟨_, hb⟩ hx
  have hint := h.range_subset_interior
  obtain ⟨𝒯, h, -, hC⟩ := h
  have h1 := hP.isGeomAtoroidal h hC hint hx fun hsub => not_isEmpty_iff.2
    (boundaryInclusion_mem_torusBoundary_iff.1 (hsub ⟨mem_connectedComponentIn hx, hb⟩)) i.2
  rwa [piece, ← hF] at h1

/-- **The vertices at the boundary agree in the common completion.**  Let the components of the
surface be conjugate in the common completion of the groups of two manifolds, by elements `q k`.
Then these carry the elements of the one group that move one vertex at the boundary to another to
such elements of the other group. -/
theorem exists_smul_boundaryVertex_iff (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hAi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    (hBi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion B) s))
    {C : TwoSidedCut A.carrier} {C' : TwoSidedCut B.carrier} (hC : IsLeastCut C)
    (hC' : IsLeastCut C') {a : A.carrier} {b : B.carrier}
    {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
    (hj : IsCompletionMap j)
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    (d : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c)))
    {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
    (hq : ∀ c l, j (peripheral (boundaryInclusion B) (d c) l) =
      q c * toPermLimit _ (peripheral (boundaryInclusion A) (g c) l) * (q c)⁻¹)
    (h : ∀ c : ConnectedComponents S.carrier, boundaryInclusion A (Quotient.out c) ∈ C.surfaceᶜ)
    (h' : ∀ c : ConnectedComponents S.carrier, boundaryInclusion B (Quotient.out c) ∈ C'.surfaceᶜ)
    (k l : ConnectedComponents S.carrier) (p : permLimit (FundamentalGroup A.carrier a)) :
    (∃ x, x • boundaryVertex (h k) (g k) = boundaryVertex (h l) (g l) ∧ toPermLimit _ x = p) ↔
      ∃ y, y • boundaryVertex (h' k) (d k) = boundaryVertex (h' l) (d l) ∧
        j y = q l * p * (q k)⁻¹ := by
  have : Nonempty S.carrier := ⟨Quotient.out k⟩
  by_cases hk : k ∈ nonTori S <;> by_cases hl : l ∈ nonTori S
  · rw [boundaryVertex_of_isEmpty _ _ hk, boundaryVertex_of_isEmpty _ _ hl,
      boundaryVertex_of_isEmpty _ _ hk, boundaryVertex_of_isEmpty _ _ hl]
    obtain ⟨F, hF, -⟩ : ∃ F : TopBandFamily A.carrier, F.cut = cutSet C.collar ∧ _ := by
      obtain ⟨𝒯, h, -, h'⟩ := id hC
      exact exists_topBandFamily_of_collar h h' hC.range_subset_interior
    obtain ⟨F', hF', -⟩ : ∃ F : TopBandFamily B.carrier, F.cut = cutSet C'.collar ∧ _ := by
      obtain ⟨𝒯, h, -, h'⟩ := id hC'
      exact exists_topBandFamily_of_collar h h' hC'.range_subset_interior
    have h1 := mem_image_outerPiece_iff hA hB hAi hBi (hC.isGeomAtoroidal_outerPiece hA hAi hF)
      (hC'.isGeomAtoroidal_outerPiece hB hBi hF') hj g d hq ⟨k, hk⟩ ⟨l, hl⟩ p
    rw [show (outerPiece A F ⟨k, hk⟩).1 = piece C (boundaryInclusion A (Quotient.out k)) from
        congrArg (connectedComponentIn · _) hF,
      show (outerPiece B F' ⟨k, hk⟩).1 = piece C' (boundaryInclusion B (Quotient.out k)) from
        congrArg (connectedComponentIn · _) hF'] at h1
    simpa only [mem_image, Sum.smul_inl, Sum.inl.injEq, mem_pieceArcs_piece_iff
      (hC.boundaryInclusion_mem _) (hC.boundaryInclusion_mem _), mem_pieceArcs_piece_iff
      (hC'.boundaryInclusion_mem _) (hC'.boundaryInclusion_mem _)] using h1
  · have hl' := not_isEmpty_iff.1 hl
    rw [boundaryVertex_of_isEmpty _ _ hk, boundaryVertex_of_nonempty _ _ hl',
      boundaryVertex_of_isEmpty _ _ hk, boundaryVertex_of_nonempty _ _ hl']
    simp
  · have hk' := not_isEmpty_iff.1 hk
    rw [boundaryVertex_of_isEmpty _ _ hl, boundaryVertex_of_nonempty _ _ hk',
      boundaryVertex_of_isEmpty _ _ hl, boundaryVertex_of_nonempty _ _ hk']
    simp
  · have hk' := not_isEmpty_iff.1 hk
    have hl' := not_isEmpty_iff.1 hl
    rw [boundaryVertex_of_nonempty _ _ hk', boundaryVertex_of_nonempty _ _ hl',
      boundaryVertex_of_nonempty _ _ hk', boundaryVertex_of_nonempty _ _ hl']
    simp only [Sum.smul_inr, Sum.inr.injEq]
    have hkl : Quotient.out l ∈ connectedComponent (Quotient.out k) → k = l := fun h => by
      rw [← Quotient.out_eq k, ← Quotient.out_eq l]
      exact (ConnectedComponents.coe_eq_coe'.2 h).symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain rfl := hkl (mem_connectedComponent_of_smul_eq _ _ _ _ hx)
      obtain ⟨c, rfl⟩ := (smul_leaf_iff _ _ _).1 hx
      exact ⟨_, (smul_leaf_iff _ _ _).2 ⟨c, rfl⟩, hq k c⟩
    · rintro ⟨y, hy, h⟩
      obtain rfl := hkl (mem_connectedComponent_of_smul_eq _ _ _ _ hy)
      obtain ⟨c, rfl⟩ := (smul_leaf_iff _ _ _).1 hy
      refine ⟨_, (smul_leaf_iff _ _ _).2 ⟨c, rfl⟩, ?_⟩
      rw [hq] at h
      exact mul_left_cancel (mul_right_cancel h)

end UniversalPairing
