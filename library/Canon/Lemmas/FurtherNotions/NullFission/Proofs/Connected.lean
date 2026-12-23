/-
Fission of a connected null clasper into null Y-graphs.
-/
import Canon.Lemmas.FurtherTheory.NullMove.OffKnot
import Canon.Lemmas.FurtherNotions.NullFission.Basic
import Canon.Lemmas.FurtherNotions.NullFission.Proofs.CommonResult
import Canon.Lemmas.FurtherNotions.NullFission.Proofs.PieceLeaves
import Canon.Lemmas.FurtherNotions.NullFission.Replace

/-!
# Fission of a connected null clasper

The edges between nodes are cut in the neighbourhood which the atlas of the clasper covers.  A new
leaf lies in a ball around its edge, so it is null like the leaves of the clasper.

## Main results

* `FurtherNotions.NullFission.exists_isNullFission_of_isConnected`
-/

open Set Filter Topology Metric TopologicalSpace Clasper Canon.Clasper FiniteTypeFoundations
open FurtherTheorems.LMOFunctor
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullFission

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}

/-- **A connected null clasper splits into null Y-graphs**, one for each node. -/
theorem exists_isNullFission_of_isConnected [PathConnectedSpace K.complement]
    {G : GraphClasper o K.carrier} (hG : G.IsNullClasper K) (hc : IsConnected G.carrier) {U : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) :
    ∃ (S : Fin G.numNodes → GraphClasper o K.carrier) (V : Fin G.numNodes → Set M)
      (θ : ∀ v, Fin (S v).numEdges × Bool → ℝ × ℂ → M), IsNullFission K U κ S V θ := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ha, hn, hnull⟩ := isNullClasper_iff_forall_mem_leaf.1 hG
  let O : Opens M := ⟨U, hκ.isOpen⟩
  have hne : Nonempty O := hc.nonempty.elim fun w hw => ⟨⟨w, hκ.carrier_subset_tube hw⟩⟩
  have hKO := FurtherTheory.NullMove.disjoint_of_isSurgeryTube ha.1 hκ
  have hκ' := hκ
  obtain ⟨ends, twist, χ, hχ, hU, hχκ⟩ := hκ
  have hO : ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ O := fun c p hp => by
    show χ c p ∈ U
    exact hU.symm ▸ mem_iUnion.2 ⟨c, p, hp, rfl⟩
  have h₀ := hχ.restrictOpens O hO
  rw [show (Subtype.val ⁻¹' K.carrier : Set O) = ∅ from
    eq_empty_of_forall_notMem fun x hx => disjoint_left.1 hKO x.2 hx] at h₀
  let G₀ : GraphClasper (o.restrictOpens O) (∅ : Set O) :=
    { numLeaves := G.numLeaves
      numDiskLeaves := G.numDiskLeaves
      numNodes := G.numNodes
      numEdges := G.numEdges
      leaf := _
      diskLeaf := _
      node := _
      edge := _
      exists_atlas' := ⟨ends, twist, _, h₀⟩ }
  have hc₀ : IsConnected G₀.carrier := by
    rw [show G₀.carrier = Subtype.val ⁻¹' G.carrier from
      GraphClasper.carrier_restrictOpens (U := O) G (hκ'.exists_isAtlas_of_subset subset_rfl)]
    exact hc.preimage_of_isOpenMap Subtype.val_injective O.isOpen.isOpenMap_subtype_val
      fun y hy => ⟨⟨y, hκ'.carrier_subset_tube hy⟩, rfl⟩
  have ha₀ : G₀.IsAllowable := (GraphClasper.isAllowable_iff_of_isConnected hc₀).2 ⟨ha.1, hn⟩
  obtain ⟨τ, hl, hτ⟩ := Cutting.exists_circleTubes h₀
  have hQ := (Cutting.exists_toOtherClasper_gluing (G := G₀) hc₀ ha₀ h₀ hl hτ).2.1
  obtain ⟨k, τm, σm, φ, B, hk⟩ := Cutting.exists_isEdgeSplit
  obtain ⟨V, θ, W, _, _, _, _, oW, ψ, ψ', ν₁, ν₂, hS, hV, h₁, h₂, he⟩ :=
    exists_common_result (G := G₀) hc₀ ha₀ h₀ (κ := fun x => opensLift O (κ x))
      (fun x t w hw => congrArg (Function.invFun (Subtype.val : O → M)) (hχκ x t w hw)) hk hQ
  have hv : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : O → M) := contMDiff_subtype_val
  have hint : ∀ x : O, (x : M) ∈ (𝓡 3).interior M := fun x => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  have hγ : ∀ x : O, (x : M) ∈ K.carrier ↔ x ∈ (∅ : Set O) := fun x =>
    iff_of_false (fun hx => disjoint_left.1 hKO x.2 hx) (notMem_empty x)
  refine ⟨fun u => (Cutting.pieceClasper hk.isEdgeCut hQ (boxNode h₀ u)).map o K.carrier
    (Subtype.val : O → M) hv Subtype.val_injective (o.restrictOpens_preserves O) hint hγ,
    fun u => Subtype.val '' V u, fun u x => Subtype.val ∘ θ u x, ?_⟩
  have hY : ∀ u, ((Cutting.pieceClasper hk.isEdgeCut hQ (boxNode h₀ u)).map o K.carrier
      (Subtype.val : O → M) hv Subtype.val_injective (o.restrictOpens_preserves O) hint
        hγ).IsYGraph := fun u => by
    obtain ⟨h1, h2, h3, h4⟩ := (hS u).1
    refine ⟨h1, h2, h3, ?_⟩
    rw [GraphClasper.carrier_map]
    exact h4.image _ continuous_subtype_val.continuousOn
  have hT := fun u => (hS u).2.map hv Subtype.val_injective (o.restrictOpens_preserves O) hint hγ
  have hd : Pairwise fun u v => Disjoint (Subtype.val '' V u : Set M) (Subtype.val '' V v) :=
    fun u v huv => (disjoint_image_iff Subtype.val_injective).2 (hV huv)
  refine ⟨hY, fun u => isNullClasper_iff_forall_mem_leaf.2
    ⟨(GraphClasper.isAllowable_iff_of_isConnected (hY u).2.2.2).2 ⟨(hY u).2.2.1, ?_⟩, ?_,
      fun i g hg => ?_⟩, hT, ?_, hd, fun {ι μ M'} _ _ _ _ {o' f ν} hμ h => ?_⟩
  · exact one_pos.trans_eq (hY u).1.symm
  · exact one_pos.trans_eq (hY u).1.symm
  · refine loopClass_eq_zero_of_mem_leaf_piece h₀ ha.1 (fun x hx => ?_) (fun l g hg => ?_)
      hk.isEdgeCut hQ u i g hg
    · exact (Knot.Link.mem_complement K x).2 fun i t e =>
        disjoint_left.1 hKO hx (mem_iUnion.2 ⟨i, t, e⟩)
    · refine hnull l g fun z => ?_
      obtain ⟨x, hx, e⟩ := hg z
      exact e ▸ hx
  · rintro u _ ⟨x, -, rfl⟩
    exact x.2
  · refine exists_isFramedSurgery_replace (O := O) hμ (isFramedTubes_sigma hT hd) h₁ h₂ he
      (FurtherTheory.NullMove.isFramedSurgery_congr h fun x t w hw => ?_)
    rcases x with i | x
    · rfl
    · exact coe_opensLift (U := O) (hκ'.apply_mem x t hw)

end FurtherNotions.NullFission

end
