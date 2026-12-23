/-
Seifert vertices whose fibre moves into the surface see a torus.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.CuspVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Fibres
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.LeastCut

/-!
# Visible tori in three-manifolds over a surface

A three-manifold over a surface is cut along a least family of tori.  If a power of the fibre of a
Seifert vertex is freely homotopic to a loop in the surface, then the vertex of this component of
the surface is a neighbour, and the torus between the two vertices is visible.

## Main results

* `UniversalPairing.IsTorusSide.adj_boundaryVertex`: the neighbour.
* `UniversalPairing.IsTorusSide.exists_seesTorus`: visible tori.
-/

noncomputable section

open Set Function Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- What keeps a lifted component of the boundary keeps its vertex. -/
theorem smul_boundaryVertex {M : Type*} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ y : M}
    {W : Set M} (hW : W ⊆ manifoldBoundary 3 M) (hC : W ⊆ C.surfaceᶜ) (hy : y ∈ W) {γ : Path x₀ y}
    {x : FundamentalGroup M x₀} (hx : x • Piece.of hy (qmk γ) = Piece.of hy (qmk γ)) :
    x • boundaryVertex (hC hy) γ = boundaryVertex (hC hy) γ := by
  obtain ⟨η, hη, rfl⟩ := (smul_of_eq_of_iff hy hy γ γ x).1 hx
  by_cases hyt : y ∈ torusBoundary M
  · rw [boundaryVertex_of_mem _ hyt]
    exact congrArg Sum.inr ((smul_of_eq_of_iff hyt hyt γ γ _).2 ⟨η, fun r => subset_torusBoundary
      (isPreconnected_range η.continuous) (range_subset_iff.2 fun r => hW (hη r))
        ⟨y, ⟨0, η.source⟩, hyt⟩ ⟨r, rfl⟩, rfl⟩)
  · rw [boundaryVertex_of_notMem _ hyt]
    exact congrArg Sum.inl ((smul_of_eq_of_iff _ _ γ γ _).2 ⟨η, fun r => hC (hη r), rfl⟩)

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  (h : IsTorusSide C g)

namespace IsTorusSide

include h in
theorem range_subset_compl : range (boundaryInclusion A) ⊆ C.surfaceᶜ :=
  range_subset_iff.2 fun p => cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem p)

/-- What keeps a lifted component of the surface keeps a vertex at the boundary. -/
theorem smul_boundaryVertex {y : A.carrier} (hy : y ∈ range (boundaryInclusion A)) {γ : Path a y}
    {x : FundamentalGroup A.carrier a} (hx : x • Piece.of hy (qmk γ) = Piece.of hy (qmk γ)) :
    x • boundaryVertex (h.range_subset_compl hy) γ = boundaryVertex (h.range_subset_compl hy) γ :=
  UniversalPairing.smul_boundaryVertex (range_boundaryMap A).subset h.range_subset_compl hy hx

variable [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} {t : FundamentalGroup A.carrier a}
  (hv : IsSeifertVertex h.tree v t)
include hv

/-- **A loop in the surface** that has a power in common with the fibre of a Seifert vertex belongs
to a neighbour of this vertex. -/
theorem adj_boundaryVertex {y : A.carrier} (hy : y ∈ range (boundaryInclusion A)) {γ : Path a y}
    {x : FundamentalGroup A.carrier a} (hx : x • Piece.of hy (qmk γ) = Piece.of hy (qmk γ))
    (hxt : PowerClass.mk x = .mk t) :
    h.tree.Adj v (boundaryVertex (h.range_subset_compl hy) γ) := by
  have := h.infinite
  have := secondCountableTopology_carrier A
  obtain ⟨p, rfl⟩ := id hy
  obtain ⟨m, n, hm, hn, e⟩ := PowerClass.mk_eq_mk.1 hxt
  exact hv.adj_of_zpow_smul_eq h.isTorusTree (fun w => by
      rcases h.mem_boundaryVertices_or w with hw | hw | hw
      exacts [.inl (h.isCuspVertex hw), .inl (hw.isCuspVertex h.isTorusTree), .inr hw])
    (fun _ _ _ _ => h.isLeastCut.mk_ne_mk_of_adj ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective)
    (fun _ _ _ _ _ => h.isLeastCut.mk_ne_mk_of_isKleinVertex ⟨A.orientation⟩ h.isIrreducible
      h.isPi1Injective) (h.isCuspVertex (h.boundaryVertex_mem _ γ)) hn
    (e ▸ mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 (h.smul_boundaryVertex hy hx)) m))

/-- **Visible tori.**  If a power of the fibre of a Seifert vertex keeps a lifted component of the
surface, then the vertex sees one of its tori. -/
theorem exists_seesTorus {e : Piece a (range (boundaryInclusion A))}
    (he : (PowerClass.mk t).Meets (stabilizer (FundamentalGroup A.carrier a) e)) :
    ∃ b, h.tree.Adj v b ∧ SeesTorus (FundamentalGroup A.carrier a) h.tree v b t := by
  have := h.infinite
  have := secondCountableTopology_carrier A
  obtain ⟨m, hm, hme⟩ := PowerClass.meets_mk.1 he
  obtain ⟨y, hy, q, rfl⟩ := e.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hb : range (boundaryInclusion A) = manifoldBoundary 3 A.carrier := range_boundaryMap A
  have hmy : t ^ m • Piece.of (hb.subset hy) (qmk q) = Piece.of (hb.subset hy) (qmk q) :=
    have ⟨η, hη, h⟩ := (smul_of_eq_of_iff _ _ q q _).1 (mem_stabilizer_iff.1 hme)
    (smul_of_eq_of_iff _ _ q q _).2 ⟨η, fun r => hb.subset (hη r), h⟩
  have hadj := h.adj_boundaryVertex hv hy hme (PowerClass.mk_zpow t hm)
  exact ⟨_, hadj, h.isLeastCut.seesTorus ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective hv _ _ hm
    hmy hadj⟩

end IsTorusSide

end UniversalPairing
