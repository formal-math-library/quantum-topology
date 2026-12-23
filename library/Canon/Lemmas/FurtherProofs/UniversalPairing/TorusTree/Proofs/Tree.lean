/-
The tree of a torus decomposition, with leaves over the boundary tori.
-/
import Canon.Bridge.Proofs.Manifold3.SaturatedPart
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Irreducible
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.LeafPlanes
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Pieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Finiteness
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Tori

/-!
# The tree of a torus decomposition

The group of a three-manifold with incompressible boundary acts on the tree of a torus
decomposition.  With a leaf for every lifted boundary torus it is a tree of tori: every edge is a
lifted torus, in the interior or in the boundary.

## Main definitions

* `UniversalPairing.torusTree`: the tree.

## Main results

* `UniversalPairing.isTorusTree_torusTree`: the group acts on it as on a tree of tori.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Manifold3 (IsTorusDecomposition)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

/-- **The stabiliser of a lifted component** of an injective set is the group of the component. -/
theorem nonempty_stabilizer_mulEquiv {M G : Type*} [TopologicalSpace M] [Group G] {x₀ : M}
    {B : Set M} (hinj : Canon.IsPi1Injective B)
    (hG : ∀ y : B, Nonempty (FundamentalGroup B y ≃* G)) (b : Piece x₀ B) :
    Nonempty (stabilizer (FundamentalGroup M x₀) b ≃* G) := by
  obtain ⟨y, hy, q, rfl⟩ := b.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨e⟩ := hG ⟨y, hy⟩
  let ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M)) ⟨y, hy⟩)
  have hψ : Injective ψ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp (hinj ⟨y, hy⟩)
  have heq : stabilizer (FundamentalGroup M x₀) (Piece.of hy (qmk γ)) = ψ.range :=
    Subgroup.ext fun g => mem_stabilizer_iff.trans (Piece.smul_mk_eq_iff g hy γ)
  exact ⟨((MulEquiv.subgroupCongr heq).trans (MonoidHom.ofInjective hψ).symm).trans e⟩

/-- A connected part of the boundary that meets a boundary torus consists of boundary tori. -/
theorem subset_torusBoundary {M : Type*} [TopologicalSpace M] {S : Set M} (hS : IsPreconnected S)
    (hSb : S ⊆ Canon.manifoldBoundary 3 M) (hne : (S ∩ torusBoundary M).Nonempty) :
    S ⊆ torusBoundary M := fun z hz => by
  obtain ⟨y, hyS, hy⟩ := hne
  exact ⟨hSb hz, connectedComponentIn_eq (hS.subset_connectedComponentIn hyS hSb hz) ▸ hy.2⟩

/-- The boundary tori are the components of their union. -/
theorem connectedComponentIn_torusBoundary {M : Type*} [TopologicalSpace M] {y : M}
    (hy : y ∈ torusBoundary M) : connectedComponentIn (torusBoundary M) y =
      connectedComponentIn (Canon.manifoldBoundary 3 M) y :=
  Subset.antisymm (connectedComponentIn_mono y fun _ hz => hz.1)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy.1) (subset_torusBoundary isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) ⟨y, mem_connectedComponentIn hy.1, hy⟩))

/-- The groups of the boundary tori are free abelian of rank two. -/
theorem nonempty_mulEquiv_torusBoundary {M : Type*} [TopologicalSpace M] (y : torusBoundary M) :
    Nonempty (FundamentalGroup (torusBoundary M) y ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨e⟩ := connectedComponentIn_torusBoundary hy ▸ hy.2
  have hy' := mem_connectedComponentIn hy
  obtain ⟨f⟩ := nonempty_mulEquiv_torus (e ⟨y, hy'⟩)
  exact ⟨(MulEquiv.ofBijective _ (Canon.bijective_map_inclusion_of_connectedComponentIn_subset
    (connectedComponentIn_subset (torusBoundary M) y) hy' subset_rfl)).symm.trans
      ((MulEquiv.ofBijective _ (Canon.fundamentalGroup_map_bijective_of_homeomorph e _)).trans f)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The union of the boundary tori is closed. -/
theorem isClosed_torusBoundary : IsClosed (torusBoundary M) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hb : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  have hcl : IsClosed (Canon.manifoldBoundary 3 M) :=
    hb ▸ (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)
  refine isClosed_iff_frequently.2 fun y hy => ?_
  by_contra hn
  have hyb : y ∈ Canon.manifoldBoundary 3 M :=
    hcl.mem_of_frequently_of_tendsto (hy.mono fun z hz => hz.1) Filter.tendsto_id
  have hm := Manifold.connectedComponentIn_boundary_mem_nhdsWithin (I := 𝓡∂ 3)
    (mem_connectedComponentIn (hb ▸ hyb))
  obtain ⟨z, hz, hzt⟩ := (hy.and_eventually (mem_nhdsWithin_iff_eventually.1 hm)).exists
  rw [← hb] at hzt
  exact hn (subset_torusBoundary isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) ⟨z, hzt hz.1, hz⟩ (mem_connectedComponentIn hyb))

variable [CompactSpace M] [ConnectedSpace M]

/-- The lifted boundary tori form finitely many orbits. -/
theorem exists_finite_torusBoundary (x₀ : M) :
    ∃ s : Finset (Piece x₀ (torusBoundary M)), ∀ b, ∃ g : FundamentalGroup M x₀, g • b ∈ s := by
  classical
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hb : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  obtain ⟨t, ht⟩ := isClosed_torusBoundary.isCompact.elim_nhdsWithin_subcover'
    (fun (y : M) _ => connectedComponentIn (torusBoundary M) y) fun y hy => by
      rw [connectedComponentIn_torusBoundary hy]
      refine nhdsWithin_mono y (fun _ hz => hz.1) (hb ▸ ?_)
      exact Manifold.connectedComponentIn_boundary_mem_nhdsWithin
        (mem_connectedComponentIn (hb ▸ hy.1))
  refine ⟨t.image fun y : torusBoundary M =>
    Piece.of y.2 (qmk (PathConnectedSpace.somePath x₀ (y : M))), fun b => ?_⟩
  obtain ⟨y, hy, q, rfl⟩ := b.exists_of
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
  obtain ⟨e⟩ := connectedComponentIn_torusBoundary z.2 ▸ z.2.2
  have hj : JoinedIn (torusBoundary M) y z := by
    let η := PathConnectedSpace.somePath (e ⟨y, hyz⟩) (e ⟨z, mem_connectedComponentIn z.2⟩)
    exact ⟨(η.map (continuous_subtype_val.comp e.symm.continuous)).cast (by simp) (by simp),
      fun t => connectedComponentIn_subset _ _ (e.symm (η t)).2⟩
  obtain ⟨g, hg⟩ := exists_smul_of_joinedIn hj hy z.2 q
    (qmk (PathConnectedSpace.somePath x₀ (z : M)))
  exact ⟨g, hg ▸ Finset.mem_image_of_mem _ hz⟩

/-- The tree of a cut manifold with a leaf for every lifted boundary torus. -/
def torusTree (C : TwoSidedCut M) (x₀ : M) (hB : torusBoundary M ⊆ C.surfaceᶜ) :
    SimpleGraph (Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M)) :=
  addLeaves (C.graph x₀) (leafVertex x₀ hB)

/-- **The group acts on the tree of a torus decomposition as on a tree of tori.** -/
theorem isTorusTree_torusTree [T2Space M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M))
    {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) {C : TwoSidedCut M}
    (hC : C.surface = ⋃₀ 𝒯) (hB : torusBoundary M ⊆ C.surfaceᶜ) (x₀ : M)
    [Infinite (FundamentalGroup M x₀)] :
    IsTorusTree (FundamentalGroup M x₀) (torusTree C x₀ hB) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hsurf := nonempty_stabilizer_mulEquiv (x₀ := x₀) (isPi1Injective_sUnion_tori h)
    (nonempty_mulEquiv_sUnion_tori h)
  rw [← hC] at hsurf
  have htor := nonempty_stabilizer_mulEquiv (x₀ := x₀) (B := torusBoundary M)
    (Manifold3.isPi1Injective_of_saturated hinj (fun z hz => hz.1)
      fun S hS hSb hne => subset_torusBoundary hS hSb hne) nonempty_mulEquiv_torusBoundary
  have hedge : ∀ e : Piece x₀ C.surface, ∀ g : FundamentalGroup M x₀,
      g • C.minus e = C.minus e ∧ g • C.plus e = C.plus e ↔ g • e = e := fun e g => by
    rw [← C.minus_smul, ← C.plus_smul]
    exact ⟨fun hg => C.ends_injective exists_nhds_loops_null hg.1 hg.2, fun hg => by simp [hg]⟩
  refine
    { isTree := isTree_addLeaves (C.isTree_graph exists_nhds_loops_null)
      smul_adj := fun g a b hab => smul_addLeaves (fun g _ _ h => C.preservesAdj g h)
        (leafVertex_smul hB) g hab
      smul_ne := fun g a b hab => smul_ne_addLeaves (fun g a b hab h1 h2 =>
        C.noInversion exists_nhds_loops_null g hab h1 h2) g hab
      finite_edges := exists_finite_addLeaves (exists_finite_edges h hC)
        (exists_finite_torusBoundary x₀) (leafVertex_smul hB)
      edge := fun {a b} hab => ?_
      torsionFree := fun g => Manifold3.eq_one_of_isOfFinOrder_of_irreducible hM hirr }
  have hcongr : ∀ {H K : Subgroup (FundamentalGroup M x₀)}, (∀ g, g ∈ H ↔ g ∈ K) →
      Nonempty (K ≃* Multiplicative (ℤ × ℤ)) → Nonempty (H ≃* Multiplicative (ℤ × ℤ)) :=
    fun h ⟨e⟩ => ⟨(MulEquiv.subgroupCongr (Subgroup.ext h)).trans e⟩
  have hl : ∀ {b : Piece x₀ (torusBoundary M)} {g : FundamentalGroup M x₀}, g • b = b →
      g • leafVertex x₀ hB b = leafVertex x₀ hB b := fun {b g} hg => by
    rw [← leafVertex_smul, hg]
  rcases a with v | b' <;> rcases b with w | b
  · rcases (C.graph_adj_iff exists_nhds_loops_null).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · refine hcongr (fun g => ?_) (hsurf e)
      simpa [Subgroup.mem_inf, mem_stabilizer_iff] using hedge e g
    · refine hcongr (fun g => ?_) (hsurf e)
      simpa [Subgroup.mem_inf, mem_stabilizer_iff, and_comm] using hedge e g
  · obtain rfl : leafVertex x₀ hB b = v := hab
    refine hcongr (fun g => ?_) (htor b)
    simpa [Subgroup.mem_inf, mem_stabilizer_iff] using hl
  · obtain rfl : leafVertex x₀ hB b' = w := hab
    refine hcongr (fun g => ?_) (htor b')
    simpa [Subgroup.mem_inf, mem_stabilizer_iff] using hl
  · exact hab.elim

end UniversalPairing
