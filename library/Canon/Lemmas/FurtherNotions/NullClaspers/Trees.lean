/-
Surgery on a null tree clasper as surgery on a null Y-graph near it.
-/
import Canon.Lemmas.Clasper.PieceComponents
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.SplitClasper
import Canon.Lemmas.FurtherNotions.NullClaspers.OneNode
import Canon.Lemmas.FurtherNotions.NullFission.AlternatingSum

/-!
# Surgery on null tree claspers

The surgery on a null tree clasper is one on a null Y-graph near it.

## Main results

* `FurtherNotions.NullClaspers.exists_yGraph_of_isTree`
-/

open Set Clasper Function
open FurtherTheory.NullMove FurtherTheory.HomologyCylinders
open FurtherNotions.NullFission
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}

/-- A connected clasper with one node and no disk-leaves is a Y-graph or has one leaf. -/
theorem isYGraph_or_numLeaves_eq_one {γ : Set M} {C : GraphClasper o γ}
    (hc : IsConnected C.carrier) (hd : C.numDiskLeaves = 0) (hn : C.numNodes = 1) :
    C.IsYGraph ∨ C.numLeaves = 1 := by
  obtain ⟨ends, twist, χ, h⟩ := C.exists_atlas'
  have : IsEmpty (Fin C.numDiskLeaves) := by
    rw [hd]
    infer_instance
  have : Subsingleton (Fin C.numNodes) := by
    rw [hn]
    infer_instance
  have hcon := h.connected_incidenceGraph hc
  have hcard := C.two_mul_numEdges_eq
  choose u k hk using fun l => exists_node_of_place hcon (by omega) (.inl l)
  have hinj : Injective k := fun l l' e => by
    have h2 : (ends (.inl l)).1 = (ends (.inl l')).1 := by
      rw [← hk l, ← hk l', e, Subsingleton.elim (u l) (u l')]
    by_contra hne
    have h3 : (ends (.inl l)).2 ≠ (ends (.inl l')).2 := fun h3 =>
      hne (Sum.inl_injective (ends.injective (Prod.ext h2 h3)))
    have h4 : (ends (.inr (.inr (u l, k l)))).2 ≠ (ends (.inl l)).2 := fun h4 =>
      Sum.inr_ne_inl (ends.injective (Prod.ext (hk l) h4))
    have h5 : (ends (.inr (.inr (u l, k l)))).2 ≠ (ends (.inl l')).2 := fun h5 =>
      Sum.inr_ne_inl (ends.injective (Prod.ext ((hk l).trans h2) h5))
    revert h3 h4 h5
    generalize (ends (.inr (.inr (u l, k l)))).2 = a
    generalize (ends (.inl l)).2 = b
    generalize (ends (.inl l')).2 = c
    revert a b c
    decide
  have hle := Fintype.card_le_of_injective k hinj
  simp only [Fintype.card_fin] at hle
  obtain h1 | h3 : C.numLeaves = 1 ∨ C.numLeaves = 3 := by omega
  exacts [.inr h1, .inl ⟨hn, h3, hd, hc⟩]

/-- **A null tree clasper gives the same surgery as a null Y-graph** near it. -/
theorem exists_yGraph_of_isTree [PathConnectedSpace K.complement] {G : GraphClasper o K.carrier}
    (hG : G.IsNullClasper K) (ht : G.IsTree) {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube U κ) :
    ∃ (C : GraphClasper o K.carrier) (V : Set M) (θ : Fin C.numEdges × Bool → ℝ × ℂ → M),
      C.IsYGraph ∧ C.IsNullClasper K ∧ C.IsSurgeryTube V θ ∧ V ⊆ U ∧ IsReplacement o U κ θ := by
  obtain ⟨C, V, θ, hn, hl, hc, hC, hθ, hV, hr⟩ := exists_oneNode hG ht.1 hκ
  have := ht.numLeaves_add_numDiskLeaves
  have := hG.1.1
  exact ⟨C, V, θ, (isYGraph_or_numLeaves_eq_one hc hC.1.1 hn).resolve_right (by omega), hC, hθ, hV,
    hr⟩

omit [T2Space M] in
/-- A null Y-graph which replaces solid tori splits them. -/
theorem IsReplacement.isNullFission {U V : Set M} {α : Type} {κ : α → ℝ × ℂ → M}
    {C : GraphClasper o K.carrier} {θ : Fin C.numEdges × Bool → ℝ × ℂ → M} (hY : C.IsYGraph)
    (hC : C.IsNullClasper K) (hθ : C.IsSurgeryTube V θ) (hV : V ⊆ U) (h : IsReplacement o U κ θ) :
    IsNullFission K U κ (fun _ : Fin 1 => C) (fun _ => V) fun _ => θ where
  isYGraph _ := hY
  isNullClasper _ := hC
  isSurgeryTube _ := hθ
  subset _ := hV
  disjoint _ _ h := absurd (Subsingleton.elim _ _) h
  exists_isFramedSurgery {ι μ M'} _ _ _ _ {o' f ν} hμ hf := by
    obtain ⟨f', ν', h', hf'⟩ := h hμ hf
    obtain ⟨ν'', h''⟩ := exists_isFramedSurgery_of_equiv
      (κ₁ := Sum.elim μ fun x : Σ _ : Fin 1, Fin C.numEdges × Bool => θ x.2) h'
      ((Equiv.refl ι).sumCongr (Equiv.uniqueSigma _)) (by
        rintro (i | ⟨j, x⟩)
        · rfl
        · obtain rfl := Subsingleton.elim j 0
          rfl)
    exact ⟨f', ν'', h'', hf'⟩

end FurtherNotions.NullClaspers

end
