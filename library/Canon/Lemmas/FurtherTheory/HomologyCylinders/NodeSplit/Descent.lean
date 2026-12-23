/-
Surgery of degree k + 1 on cobordisms is surgery of degree k.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph
import Canon.Lemmas.FiniteTypeFoundations.Topology.DisjointSurgeries
import Canon.Lemmas.FiniteTypeFoundations.Topology.RegluingReplace
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryUnique
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.EdgeRemoval

/-!
# Degree `k + 1` gives degree `k`

A connected graph clasper with `k + 1` nodes, `k ≥ 1`, has a node which may be split into leaves.
This does not change the framed link.  The edges from this node to other nodes belong to a connected
clasper with `k` nodes, and surgery on the other edges at the node gives the cobordism back.  So
surgery on the whole link is surgery on the clasper with `k` nodes.

## Main results

* `FurtherTheory.HomologyCylinders.isSurgeryAlong_self`: surgery inside an interior piece.
* `FurtherTheory.HomologyCylinders.exists_isYkSurgery_of_succ`: degree `k + 1` gives degree `k`.
* `FurtherTheory.HomologyCylinders.ykEquivalent_of_le`: the relations are nested.
-/

open Set Metric Topology Filter Clasper FiniteTypeFoundations FiniteTypeFoundations.Cobordism
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.HomologyCylinders

/-- A surgery realised inside a 3-manifold without boundary is a topological regluing. -/
theorem isTopologicalRegluing_of_isTubeExchange {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) 1 W]
    {o : Manifold.Orientation (𝓡 3) W} {ι : Type*} {κ ν : ι → ℝ × ℂ → W} {F : W → W}
    (h : IsTubeExchange o κ ν F) (hc : IsClosed (GraphClasper.tubeCores κ)) :
    IsTopologicalRegluing κ F ν := by
  obtain ⟨h1, h2, -, h4, -, h6, h7, h8, h9⟩ := h
  have hW : ∀ p : W, ∃ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 3), p ∈ ψ.source :=
    fun p => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩
  refine ⟨.of_continuous_injective_isOpenMap h1.continuousOn.domRestrict h2.injective
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_subtype_val Subtype.val_injective (fun p => ?_)
      hW h1.continuousOn.domRestrict h2.injective), isOpenSolidTori_of_injective hW
    (fun x => (h4 x).continuousOn) h6, h7, h8, h9⟩
  have : Nonempty ↥(GraphClasper.tubeCores κ)ᶜ := ⟨p⟩
  exact ⟨(hc.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
    (chartAt _ p.1), by simp⟩

variable {g f : ℕ} {M N : Cobordism g f}

/-- **Surgery realised inside an interior piece gives the cobordism back.** -/
theorem isSurgeryAlong_self {P : M.InteriorPiece} {ι : Type} {κ ν : ι → ℝ × ℂ → P.space.carrier}
    {F : P.space.carrier → P.space.carrier} {S : Set P.space.carrier}
    (hκ : IsFramedTubes P.space.orientation κ)
    (h : IsSupportedExchange P.space.orientation κ ν F S) : M.IsSurgeryAlong P κ M := by
  have := M.isTopologicalManifold.2.1
  have hj := P.isOrientedPiece.1
  let κ₀ : Empty → ℝ × ℂ → P.space.carrier := isEmptyElim
  have hc₀ : GraphClasper.tubeCores κ₀ = ∅ := iUnion_of_empty _
  have h₀ : IsTopologicalRegluing κ₀ id κ₀ := by
    refine ⟨?_, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, ?_, isEmptyElim⟩
    · rw [hc₀, compl_empty]
      exact (Homeomorph.Set.univ _).isOpenEmbedding
    · rw [hc₀, compl_empty, iUnion_of_empty, union_empty, image_id]
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  refine IsSurgeryRelBoundary.of_eventuallyEq hj ⟨isEmptyElim, isEmptyElim⟩ h₀
    (isOpenSolidTori_comp_of_isFramedTubes hκ (Homeomorph.refl _).isOpenEmbedding)
    (isTopologicalRegluing_of_isTubeExchange h.exchange h.isClosed_cores)
    (mem_cocompact.2 ⟨S, h.isCompact, fun p hp => h.apply_of_notMem p hp⟩)
    (hc₀ ▸ isCompact_empty) (h.isCompact.of_isClosed_subset h.isClosed_cores h.cores_subset)
    (fun u ⟨w, hw⟩ => ?_) (isSurgeryRelBoundary_self_of_isEmpty _ _)
  obtain ⟨-, hint, -⟩ := P.isOrientedPiece.2 w
  have hb : M.param u ∈ TopManifold.manifoldBoundary 3 M.carrier :=
    M.range_param ▸ mem_range_self u
  exact hint (hw ▸ hb)

/-- **Degree `k + 1` gives degree `k`**: a result of surgery along a connected clasper with `k + 1`
nodes is, up to equivalence, one along a connected clasper with `k` nodes. -/
theorem exists_isYkSurgery_of_succ {k : ℕ} (hk : 1 ≤ k) (h : M.IsYkSurgery (k + 1) N) :
    ∃ R : Cobordism g f, M.IsYkSurgery k R ∧ R.Equivalent N := by
  classical
  obtain ⟨P, G, hc, ha, hn, U, κ, hκ, hN⟩ := h
  obtain ⟨ends, twist, χ, hA, -, hκ'⟩ := id hκ
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsEmpty (Fin G.numDiskLeaves) := by
    rw [((GraphClasper.isAllowable_iff_of_connected hc).1 ha).1]
    infer_instance
  obtain ⟨v, G', e, U', hc', hd', hn', hT, hav⟩ :=
    exists_splitClasper hA (hA.connected_incidenceGraph hc) (by omega) hκ'
  have hF := hκ.isFramedTubes
  let κ₀ : {e // ¬ IsKept ends v e} × Bool → ℝ × ℂ → P.space.carrier := fun z => κ (z.1, z.2)
  have hκ₀ : IsFramedTubes P.space.orientation κ₀ := by
    refine ⟨inferInstance, fun x => hF.2.1 _, fun x => hF.2.2.1 _, fun x x' q hq q' hq' =>
      (hF.2.2.2 _ _ q hq q' hq').trans (and_congr_left' ?_)⟩
    simp only [Prod.ext_iff, Subtype.ext_iff]
  have hself : M.IsSurgeryAlong P κ₀ M := by
    cases isEmpty_or_nonempty {e // ¬ IsKept ends v e}
    · exact isSurgeryRelBoundary_self_of_isEmpty _ _
    · obtain ⟨ν, F, S, h⟩ := exists_exchange_notKept hA (hA.connected_incidenceGraph hc) (by omega)
        (v := v) hκ'
      exact isSurgeryAlong_self hκ₀ h
  obtain ⟨R, hR, hR'⟩ := hself.exists_isYkSurgery hκ₀ hc'
    ((GraphClasper.isAllowable_iff_of_connected hc').2 ⟨hd', by omega⟩) hT
    fun x q hq => hav (x.1, x.2) x.1.2 q.1 q.2 (mem_ball_zero_iff.1 hq.2).le
  let i : ({e // ¬ IsKept ends v e} × Bool) ⊕ (Fin G'.numEdges × Bool) ≃ Fin G.numEdges × Bool :=
    (Equiv.sumProdDistrib _ _ _).symm.trans
      (((Equiv.sumComm _ _).trans ((e.symm.sumCongr (Equiv.refl _)).trans
        (Equiv.sumCompl (IsKept ends v)))).prodCongr (Equiv.refl Bool))
  have hi : (fun x => P.map ∘ κ (i x)) =
      fun x => P.map ∘ Sum.elim κ₀ (fun z => κ ((e.symm z.1).1, z.2)) x := by
    funext x
    rcases x with x | x <;> rfl
  refine ⟨R, (by omega : G'.numNodes = k) ▸ hR,
    IsSurgeryAlong.equivalent_of_isFramedTubes hF ?_ hN⟩
  have h : IsSurgeryRelBoundary (fun x => P.map ∘ κ (i x)) M.param R.param := hi ▸ hR'
  have h' := h.reindex i.symm
  simp only [Equiv.apply_symm_apply] at h'
  exact h'

/-- **The relations are nested**: `Y_l`-equivalent classes are `Y_k`-equivalent for `1 ≤ k ≤ l`. -/
theorem ykEquivalent_of_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) {a b : CobordismClass g f}
    (h : YkEquivalent l a b) : YkEquivalent k a b := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l hl ih =>
    refine ih ?_
    clear ih
    induction h with
    | rel a b h =>
      obtain ⟨M, N, rfl, rfl, h⟩ := h
      obtain ⟨R, hR, e⟩ := exists_isYkSurgery_of_succ (hk.trans hl) h
      exact .rel _ _ ⟨M, R, rfl, Quot.sound e, hR⟩
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end FurtherTheory.HomologyCylinders

end
