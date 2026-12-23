/-
The surgery on a connected clasper and that on the Y-graphs at its nodes have a common result.
-/
import Canon.Lemmas.FurtherTheory.NullMove.Existence
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionBeside

/-!
# Fission in an open manifold

The surgery along the solid tori of a connected clasper in an oriented 3-manifold, which need not be
compact, and the surgery along those of the Y-graphs at its nodes have a common result, by maps
which agree outside a compact set.

Route: the split of a clasper at its edges, as in `FurtherTheory.SurgeryBracket.exists_fission`, for
smooth surgeries instead of surgeries in cobordisms.

## Main results

* `FurtherNotions.NullFission.exists_common_result`
-/

open Set Filter Topology Metric TopologicalSpace Clasper Canon.Clasper FiniteTypeFoundations
open FurtherTheorems.LMOFunctor
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullFission

/-- Surgery on a framed link does not depend on the numbering of its components. -/
theorem isFramedSurgeryGluing_comp_equiv {M N : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
    {o : Canon.ManifoldOrientation (𝓡 3) M} {o' : Canon.ManifoldOrientation (𝓡 3) N}
    {ι ι' : Type*} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}
    (h : Canon.IsFramedSurgeryGluing o o' τ σ ψ) (e : ι' ≃ ι) :
    Canon.IsFramedSurgeryGluing o o' (τ ∘ e) (σ ∘ e) ψ := by
  have hτ : (⋃ i, Canon.coreCircle ((τ ∘ e) i)) = ⋃ i, Canon.coreCircle (τ i) :=
    e.surjective.iUnion_comp fun i => Canon.coreCircle (τ i)
  have hσ : (⋃ i, Canon.coreCircle ((σ ∘ e) i)) = ⋃ i, Canon.coreCircle (σ i) :=
    e.surjective.iUnion_comp fun i => Canon.coreCircle (σ i)
  have hp : ∀ p, (∀ i, p ∉ Canon.coreCircle ((τ ∘ e) i)) → ∀ i, p ∉ Canon.coreCircle (τ i) :=
    fun p hp i => by simpa using hp (e.symm i)
  have := h.link.finite
  exact
    { link := ⟨fun i => h.link.tube (e i), fun i j hij => h.link.disjoint (e.injective.ne hij),
        Finite.of_equiv ι e.symm⟩
      newTube_isOpenEmbedding := fun i => h.newTube_isOpenEmbedding (e i)
      newTube_isLocalDiffeomorph := fun i => h.newTube_isLocalDiffeomorph (e i)
      newTube_disjoint := fun i j hij => h.newTube_disjoint (e.injective.ne hij)
      contMDiffOn := hτ ▸ h.contMDiffOn
      injOn := hτ ▸ h.injOn
      image_compl := by rw [hτ, hσ, h.image_compl]
      orientation := fun p hp' => h.orientation p (hp p hp')
      gluing := fun i => h.gluing (e i)
      nhds_le_map := fun p hp' => h.nhds_le_map p (hp p hp') }

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Fission in an open manifold**: the surgery along the solid tori of a connected clasper and the
surgery along those of the Y-graphs at its nodes have a common result, by maps which agree outside a
compact set. -/
theorem exists_common_result {G : GraphClasper o (∅ : Set M)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hχ : IsAtlas o ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {K : Bool → Space → Space} {τm σm : Bool → Circle × ℂ → Space} {φ : Space → Space}
    {B : Set Space} (hsplit : Cutting.IsEdgeSplit K τm σm φ B) (hQ : (boxClasper hχ).IsAllowable) :
    ∃ (V : Fin G.numNodes → Set M)
      (θ : ∀ u, Fin (Cutting.pieceClasper hsplit.isEdgeCut hQ (boxNode hχ u)).numEdges × Bool →
        ℝ × ℂ → M)
      (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : ChartedSpace Space W)
      (_ : IsManifold (𝓡 3) ∞ W) (oW : Manifold.Orientation (𝓡 3) W) (ψ ψ' : M → W)
      (ν : Fin G.numEdges × Bool → ℝ × ℂ → W)
      (ν' : (Σ u, Fin (Cutting.pieceClasper hsplit.isEdgeCut hQ (boxNode hχ u)).numEdges × Bool) →
        ℝ × ℂ → W),
      (∀ u, (Cutting.pieceClasper hsplit.isEdgeCut hQ (boxNode hχ u)).IsYGraph ∧
        (Cutting.pieceClasper hsplit.isEdgeCut hQ (boxNode hχ u)).IsSurgeryTube (V u) (θ u)) ∧
      Pairwise (fun u v => Disjoint (V u) (V v)) ∧
      IsFramedSurgery o κ oW ψ ν ∧
      IsFramedSurgery o (fun x : Σ u, Fin (Cutting.pieceClasper hsplit.isEdgeCut hQ
        (boxNode hχ u)).numEdges × Bool => θ x.1 x.2) oW ψ' ν' ∧
      ψ' =ᶠ[cocompact M] ψ := by
  obtain ⟨τ, hl, hτ⟩ := Cutting.exists_circleTubes hχ
  have hto := Cutting.exists_toOtherClasper_gluing hc ha hχ hl hτ
  have : Nonempty (Fin G.numEdges × Bool) :=
    ⟨ends (.inr (.inr (⟨0, ha.numNodes_pos hc.nonempty⟩, 0)))⟩
  obtain ⟨W, _, _, _, _, oW, σ, ψ, hg⟩ := Cutting.exists_open_gluing hl
  obtain ⟨ρ, σ₁, ψ₁, hρ, hg₁, hψ₁⟩ := hto.2.2 (o' := Manifold.Orientation.ofOther oW) hg
  obtain ⟨η, hR, hd, ⟨σ₂, ψ₂, hg₂, hψ₂⟩, -⟩ := Cutting.exists_splitPiece_gluing hsplit hto.1 hQ
    (Equiv.ofBijective _ (bijective_boxNode hχ)) hρ hg₁
  obtain ⟨θ, hS, hV, hmove⟩ := Cutting.exists_starFamily hR hd
    (fun _ => Cutting.starNumbering) fun _ => Cutting.starKind_starNumbering
  obtain ⟨σ₃, ψ₃, hg₃, hψ₃⟩ := hmove Finset.univ (isFramedSurgeryGluing_comp_equiv hg₂
    (Equiv.sigmaCongrLeft (β := fun _ => Fin 3 × Bool)
      (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)))
  refine ⟨_, fun u x => Canon.solidTorusCover (θ u x), W, _, ‹_›, _, ‹_›,
    Manifold.Orientation.ofOther oW, ψ, ψ₃, _, _, hS, hV,
    FurtherTheory.NullMove.isFramedSurgery_congr hg.isFramedSurgery fun x t w hw => ?_,
    hg₃.isFramedSurgery.reindex (Equiv.sigmaCongrLeft (β := fun _ => Fin 3 × Bool)
      (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)).symm, hψ₃.trans (hψ₂.trans hψ₁)⟩
  obtain ⟨x, rfl⟩ := ends.surjective x
  exact (hκ x t w hw).trans (hτ x t w hw).symm

end FurtherNotions.NullFission

end
