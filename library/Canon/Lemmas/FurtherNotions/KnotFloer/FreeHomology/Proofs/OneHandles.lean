/-
Lemmas only: one-handles keep crossed systems.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.CrossedSystems
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.HandleDiagram

/-!
# Crossed systems and one-handles

The diagram of genus one of the three-sphere has crossed systems, and a diagram of a one-handle next
to the basepoint keeps them: its two new circles are joined.  So all results of surgeries on framed
zero-spheres, starting from the three-sphere, have diagrams with crossed systems.

## Main results

* `FurtherNotions.KnotFloer.HasCrossedSystems.of_areLevel`: level diagrams.
* `FurtherNotions.KnotFloer.HasCrossedSystems.of_isNearHandle`: one-handles.
* `FurtherNotions.KnotFloer.exists_hasCrossedSystems`: the results of the surgeries.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab
open FloerAnalysis.OneHandle FurtherProofs FurtherProofs.RibbonDiagrams
open FurtherProofs.InvolutiveCobordism
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {D E : PointedDiagram}

/-- What a system is joined with is a system. -/
theorem isSystem_of_systemsJoined {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {avoid : Set X} {n : ℕ} {γ γ' : Fin n → Circle → X} (h : SystemsJoined avoid γ γ')
    (hγ : IsSystem avoid γ) : IsSystem avoid γ' := by
  rcases h.cases_tail with rfl | ⟨_, -, h⟩
  exacts [hγ, h.2.1]

/-- Level diagrams have crossed systems together. -/
theorem HasCrossedSystems.of_areLevel (hk : D.k = 1) (h : AreLevel D E)
    (hD : HasCrossedSystems D) : HasCrossedSystems E := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real E.Surface
  obtain ⟨hd, φ, hφ, hw, hl, hu⟩ := h
  obtain ⟨γ, γ', i, h1, h2, h3⟩ := hD
  have hs : IsSystem (range D.w ∪ ∅) D.lower := isSystem_lower hk fun _ => disjoint_empty _
  have hs' : IsSystem (range D.w ∪ ∅) D.upper := isSystem_upper hk fun _ => disjoint_empty _
  rw [union_empty] at hs hs'
  have hγ := isSystem_of_systemsJoined h1 hs
  have hγ' := isSystem_of_systemsJoined h2 hs'
  have hjl := RibbonDiagrams.systemsJoined_cast hd.symm (hl.symm.trans (hw ▸ h1.map φ))
  have hju := RibbonDiagrams.systemsJoined_cast hd.symm (hu.symm.trans (hw ▸ h2.map φ))
  refine ⟨_, _, Fin.cast hd i, hjl, hju, fun j hj => ?_, ?_, ?_⟩
  · rw [h3.eq_of_ne _ fun h => hj (by rw [← h]; rfl)]
  · obtain ⟨p, hp⟩ := h3.exists_inter_eq
    refine ⟨φ p, ?_⟩
    show range (φ ∘ γ i) ∩ range (φ ∘ γ' i) = _
    rw [range_comp, range_comp, ← image_inter (f := φ) φ.injective, hp, image_singleton]
  · exact crosses_comp (n := 1) (a := fun _ => γ i) (b := fun _ => γ' i) φ
      (fun _ => (hγ.isSmoothEmbedding i).contMDiff) (fun _ => (hγ'.isSmoothEmbedding i).contMDiff)
      (fun _ _ => h3.transverse) 0 0

/-- On the connected sum with a torus, off the systems, they stay crossed once. -/
theorem CrossesOnceAt.modelCircles {c : BoundaryCoordinates D.Surface 1}
    {γ γ' : Fin D.d → Circle → D.Surface} {i : Fin D.d} (h : CrossesOnceAt i γ γ')
    (hγ : ∀ j t, γ j t ∈ (oldMap c).source) (hγ' : ∀ j t, γ' j t ∈ (oldMap c).source)
    (δ : Circle → HeegaardFloer.AngleTorus) :
    CrossesOnceAt i.castSucc (modelCircles D c γ δ) (modelCircles D c γ' δ) := by
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · induction j using Fin.lastCases with
    | last => simp only [Stab.modelCircles, Fin.snoc_last]
    | cast j =>
      simp only [Stab.modelCircles, Fin.snoc_castSucc]
      rw [h.eq_of_ne j fun h => hj (congrArg _ h)]
  · obtain ⟨p, hp⟩ := h.exists_inter_eq
    refine ⟨oldMap c p, ?_⟩
    simp only [Stab.modelCircles, Fin.snoc_castSucc]
    rw [range_comp, range_comp, ← (oldMap c).injOn.image_inter (range_subset_iff.2 (hγ i))
      (range_subset_iff.2 (hγ' i)), hp, image_singleton]
  · simp only [Stab.modelCircles, Fin.snoc_castSucc]
    intro s t hst
    rw [velocity_oldMap_comp c (hγ i), velocity_oldMap_comp c (hγ' i)]
    exact h.transverse s t ((oldMap c).injOn (hγ i s) (hγ' i t) hst)

/-- **One-handles keep crossed systems.** -/
theorem HasCrossedSystems.of_isNearHandle (hk : D.k = 1) (hD : HasCrossedSystems D)
    (h : IsNearHandle D E) : HasCrossedSystems E := by
  obtain ⟨γ, γ', i, h1, h2, h3⟩ := hD
  obtain ⟨T, hT, hTw, hj⟩ := exists_systemsJoined_modelCircles hk h1
  obtain ⟨T', hT', hTw', hj'⟩ := exists_systemsJoined_modelCircles hk h2
  have hs : IsSystem (range D.w ∪ ∅) D.lower := isSystem_lower hk fun _ => disjoint_empty _
  have hs' : IsSystem (range D.w ∪ ∅) D.upper := isSystem_upper hk fun _ => disjoint_empty _
  rw [union_empty] at hs hs'
  have hγ := isSystem_of_systemsJoined h1 hs
  have hγ' := isSystem_of_systemsJoined h2 hs'
  obtain ⟨c, hc, hdis, hcT, hm⟩ := exists_nearCoordinates D (⟨0, by omega⟩ : Fin D.k)
    ((hT.union hT').union ((isClosed_iUnion_range hγ).union (isClosed_iUnion_range hγ')))
    ((hTw.union_left hTw').union_left ((disjoint_iUnion_left.2 hγ.disjoint_avoid).union_left
      (disjoint_iUnion_left.2 hγ'.disjoint_avoid)))
  obtain ⟨hcT, hcγ⟩ := disjoint_union_right.1 hcT
  obtain ⟨hcT, hcT'⟩ := disjoint_union_right.1 hcT
  obtain ⟨hcγ, hcγ'⟩ := disjoint_union_right.1 hcγ
  have hw : Disjoint (c.coord 0).source (range D.w) := hdis.mono_right subset_union_right
  have hnear : IsNearHandle D (oneHandleDiagram D c hc hdis) :=
    ⟨c, hc, hdis, _, connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_left) hm,
      .refl _⟩
  refine HasCrossedSystems.of_areLevel (D := oneHandleDiagram D c hc hdis) hk
    (hnear.areLevel hk (.refl D) h) ?_
  have hjl := hj c hc (disjoint_union_right.2 ⟨hcT, hw⟩) _ isTorusCircle_torusLower
  have hju := (systemsJoined_handleUpper hk hc hw.symm (isSystem_upper hk fun i =>
    disjoint_left.2 fun x hx h =>
      disjoint_left.1 hdis h (.inl (.inr (mem_iUnion.2 ⟨i, hx⟩))))).symm.trans
      (hj' c hc (disjoint_union_right.2 ⟨hcT', hw⟩) _ isTorusCircle_torusLower)
  rw [← range_comp] at hjl hju
  have hsrc : ∀ {β : Fin D.d → Circle → D.Surface},
      Disjoint (c.coord 0).source (⋃ j, range (β j)) → ∀ j t, β j t ∈ (oldMap c).source :=
    fun h j t => oldMap_source c ▸ notMem_small_disc c fun hx =>
      disjoint_left.1 h hx (mem_iUnion.2 ⟨j, t, rfl⟩)
  exact ⟨_, _, i.castSucc, hjl, hju, h3.modelCircles (hsrc hcγ) (hsrc hcγ') _⟩

/-- The diagram of genus one of the three-sphere has crossed systems. -/
theorem hasCrossedSystems_clifford : HasCrossedSystems CliffordDiagram.diagram := by
  refine ⟨_, _, 0, .refl _ _, .refl _ _, fun j hj => absurd (Subsingleton.elim j 0) hj, ?_, ?_⟩
  · refine ⟨HeegaardFloer.AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi), ?_⟩
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩)
    rintro p ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    exact Prod.ext (congrArg Prod.fst hv).symm rfl
  · exact CliffordDiagram.diagram.transverse 0 0

/-- **Surgeries on framed zero-spheres lead from the three-sphere to manifolds that have diagrams
with crossed systems.** -/
theorem exists_hasCrossedSystems {N : BordismB.ClosedOrientedManifold 3}
    (h : Relation.ReflTransGen IsOneHandleSurgery
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } N) :
    ∃ D, IsBasedDiagramOf N D ∧ HasCrossedSystems D := by
  induction h with
  | refl => exact ⟨CliffordDiagram.diagram, ⟨Subtype.connectedSpace (isConnected_sphere
      (by simp [← Module.finrank_eq_rank]) 0 zero_le_one), rfl, _, _, _,
      CliffordDiagram.isComplexHeegaardDiagram⟩, hasCrossedSystems_clifford⟩
  | tail _ hs ih =>
    obtain ⟨D, hD, hc⟩ := ih
    obtain ⟨E, hE, hb⟩ := exists_isNearHandle_isBasedDiagramOf hs hD
    exact ⟨E, hb, hc.of_isNearHandle hD.2.1 hE⟩

end FurtherNotions.KnotFloer

end
