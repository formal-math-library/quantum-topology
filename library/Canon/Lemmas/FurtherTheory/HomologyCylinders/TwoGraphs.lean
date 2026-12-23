/-
Surgeries in the two factors of a composite as one surgery along a clasper with two components.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositePiece

/-!
# Claspers in the two factors of a composite

Surgeries on the two factors of a composite along claspers with `k` and `l` nodes are together one
surgery along an allowable clasper with `k + l` nodes, which is not connected.

## Main results

* `FurtherTheory.HomologyCylinders.exists_sum_surgery`.
-/

open Set Topology TopManifold Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g h f k l : ℕ} {M M' : Cobordism g h} {N N' : Cobordism h f} {P P' : Cobordism g f}

/-- **Surgeries on the two factors of a composite** as one surgery along an allowable clasper. -/
theorem exists_sum_surgery (hM : M.IsYkSurgery k M') (hN : N.IsYkSurgery l N')
    (hP : Cobordism.IsComposite M N P) (hP' : Cobordism.IsComposite M' N' P') :
    ∃ (T : P.InteriorPiece) (G : GraphClasper T.space.orientation (∅ : Set T.space.carrier)),
      G.IsAllowable ∧ G.numNodes = k + l ∧
        ∃ (U : Set T.space.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → T.space.carrier),
          G.IsSurgeryTube U κ ∧ P.IsSurgeryAlong T κ P' := by
  obtain ⟨i, j, hi, hj, hcov, hm, ht, hbo, hu, hd⟩ := hP
  obtain ⟨Q₁, G₁, hc₁, ha₁, rfl, U₁, κ₁, hκ₁, hs₁⟩ := hM
  obtain ⟨Q₂, G₂, hc₂, ha₂, rfl, U₂, κ₂, hκ₂, hs₂⟩ := hN
  obtain ⟨hiO, hio⟩ := Cobordism.preservesOn_upper hi hcov hm ht
  obtain ⟨hjO, hjo⟩ := Cobordism.preservesOn_lower hj hcov hm hd
  let T := (Q₁.comp hiO hio).sum (Q₂.comp hjO hjo) (disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ => by
    obtain ⟨w, hw, -⟩ := (hm _ _).1 (ha.trans hb.symm)
    exact Q₁.map_notMem_range a (hw ▸ mem_range_self _))
  have : IsManifold (𝓡 3) 1 Q₁.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 Q₂.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 T.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hint : ∀ x : T.space.carrier, x ∈ (𝓡 3).interior T.space.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  let R₁ := G₁.map T.space.orientation ∅ Sum.inl ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl _ _) (fun x => hint _) fun _ => Iff.rfl
  let R₂ := G₂.map T.space.orientation ∅ Sum.inr ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr _ _) (fun x => hint _) fun _ => Iff.rfl
  have h₁ : R₁.IsSurgeryTube (Sum.inl '' U₁) fun x => Sum.inl ∘ κ₁ x :=
    GraphClasper.IsSurgeryTube.map ContMDiff.inl Sum.inl_injective
      (Manifold.Orientation.preserves_inl _ _) (fun x => hint _) (fun _ => Iff.rfl) hκ₁
  have h₂ : R₂.IsSurgeryTube (Sum.inr '' U₂) fun x => Sum.inr ∘ κ₂ x :=
    GraphClasper.IsSurgeryTube.map ContMDiff.inr Sum.inr_injective
      (Manifold.Orientation.preserves_inr _ _) (fun x => hint _) (fun _ => Iff.rfl) hκ₂
  have hdis : Disjoint (Sum.inl '' U₁ : Set T.space.carrier) (Sum.inr '' U₂) :=
    disjoint_left.2 fun x ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
  have hex : ∃ (N₁ : Set T.space.carrier) (κ₁ : Fin R₁.numEdges × Bool → ℝ × ℂ → T.space.carrier)
      (N₂ : Set T.space.carrier) (κ₂ : Fin R₂.numEdges × Bool → ℝ × ℂ → T.space.carrier),
      R₁.IsSurgeryTube N₁ κ₁ ∧ R₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂ := ⟨_, _, _, _, h₁, h₂, hdis⟩
  have hR₁ : IsConnected R₁.carrier := by
    have e : R₁.carrier = Sum.inl '' G₁.carrier := by
      simp only [GraphClasper.carrier, image_union, image_iUnion]
      rfl
    exact e ▸ hc₁.image _ continuous_inl.continuousOn
  have hR₂ : IsConnected R₂.carrier := by
    have e : R₂.carrier = Sum.inr '' G₂.carrier := by
      simp only [GraphClasper.carrier, image_union, image_iUnion]
      rfl
    exact e ▸ hc₂.image _ continuous_inr.continuousOn
  have hn₁ := (GraphClasper.isAllowable_iff_of_isConnected hc₁).1 ha₁
  have hn₂ := (GraphClasper.isAllowable_iff_of_isConnected hc₂).1 ha₂
  refine ⟨T, R₁.sum R₂ hex, ⟨?_, fun x hx => ?_⟩, rfl, _, _,
    GraphClasper.IsSurgeryTube.sum hex h₁ h₂ hdis, ?_⟩
  · show G₁.numDiskLeaves + G₂.numDiskLeaves = 0
    rw [hn₁.1, hn₂.1]
  · have hnode : ∀ {R : GraphClasper T.space.orientation (∅ : Set T.space.carrier)} (v),
        R.node v ⊆ R.carrier := fun v y hy => Or.inl (Or.inr (mem_iUnion.2 ⟨v, hy⟩))
    rw [GraphClasper.carrier_sum] at hx ⊢
    rcases hx with hx | hx
    · refine ⟨Fin.castAdd _ ⟨0, hn₁.2⟩, ?_⟩
      show Fin.append R₁.node R₂.node _ ⊆ _
      rw [Fin.append_left]
      exact (hnode _).trans (hR₁.isPreconnected.subset_connectedComponentIn hx subset_union_left)
    · refine ⟨Fin.natAdd _ ⟨0, hn₂.2⟩, ?_⟩
      show Fin.append R₁.node R₂.node _ ⊆ _
      rw [Fin.append_right]
      exact (hnode _).trans (hR₂.isPreconnected.subset_connectedComponentIn hx subset_union_right)
  · have h := (Cobordism.isSurgeryRelBoundary_composite hi hj hcov hm ht hbo hu hd hP' hs₁ hs₂
      (fun _ _ _ => Q₁.map_notMem_range _) fun _ _ _ => Q₂.map_notMem_range _).reindex
        (edgeSplit (e₁ := G₁.numEdges) (e₂ := G₂.numEdges))
    have e : ∀ z : (Fin G₁.numEdges × Bool) ⊕ (Fin G₂.numEdges × Bool),
        Sum.elim (fun x => i ∘ Q₁.map ∘ κ₁ x) (fun y => j ∘ Q₂.map ∘ κ₂ y) z =
          T.map ∘ Sum.elim (fun x => Sum.inl ∘ κ₁ x) (fun x => Sum.inr ∘ κ₂ x) z := by
      rintro (y | y) <;> rfl
    exact (congrArg (IsSurgeryRelBoundary · P.param P'.param) (funext fun x => e _)).mp h

end FurtherTheory.HomologyCylinders

end
