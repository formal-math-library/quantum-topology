/-
Circles on the side of the cap with given crossings.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.CapCircles

/-!
# Circles of the cap with given crossings

The circles that complete the β-circles of a capped diagram can be chosen with small circles each
of which meets one lower circle: the α-circles of the cap and all but one of half of the glued arcs,
which are given in advance.

## Main results

* `FurtherProofs.BorderedRigid.exists_isCapSystem_of_card`: these circles.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z)

/-- An α-circle of the cap or a glued arc. -/
def capIndex {F : Finset (Fin (2 * k))} :
    Fin C.alphaCount ⊕ F → (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k) :=
  Sum.map Sum.inl (↑)

/-- They are different lower circles. -/
theorem capIndex_injective {F : Finset (Fin (2 * k))} : Injective (capIndex C H (F := F)) :=
  Sum.map_injective.2 ⟨Sum.inl_injective, Subtype.val_injective⟩

/-- **Circles of the cap with given crossings**: the collar, and small circles on the side of the
cap, each of which meets one lower circle, an α-circle of the cap or one of the given arcs. -/
theorem exists_isCapSystem_of_card {F : Finset (Fin (2 * k))} (hF : F.card + 1 = k) :
    ∃ (c : Fin C.genus → Circle → GluedSurface C H) (l₀ : Fin C.genus)
      (ι : {l // l ≠ l₀} ≃ Fin C.alphaCount ⊕ F), IsCapSystem C H c ∧ c l₀ = collar C H ∧
        ∀ (l : {l // l ≠ l₀}) i,
          (∃ t, c l t ∈ range (lowerCircle C H i)) ↔ i = capIndex C H (ι l) := by
  classical
  have hg : C.genus = k + C.alphaCount := rfl
  set l₀ : Fin C.genus := ⟨0, by omega⟩
  obtain ⟨ι⟩ : Nonempty ({l // l ≠ l₀} ≃ Fin C.alphaCount ⊕ F) := by
    refine Fintype.card_eq.1 ?_
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  set κ : {l // l ≠ l₀} → (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k) := fun l =>
    capIndex C H (ι l)
  have hκ : Injective κ := (capIndex_injective C H).comp ι.injective
  choose s hs using fun l => exists_lower_mem_capSide C H (κ l) fun j => by
    simp only [κ, capIndex]
    cases ι l <;> simp
  set p : {l // l ≠ l₀} → GluedSurface C H := fun l => lowerCircle C H (κ l) (s l)
  have hdis := (lowerCircle_spec C H).2
  have hp : Injective p := fun l l' h => hκ <| by
    by_contra hne
    exact Set.disjoint_left.1 (hdis hne) (mem_range_self (s l)) ⟨s l', h.symm⟩
  obtain ⟨U, hU, hUd⟩ := (finite_range p).t2_separation
  -- the neighbourhoods
  set V : {l // l ≠ l₀} → Set (GluedSurface C H) := fun l =>
    (U (p l) ∩ capSide C H) ∩ ⋂ i ∈ {i | i ≠ κ l}, (range (lowerCircle C H i))ᶜ
  have hV : ∀ l, V l ∈ 𝓝 (p l) := fun l => by
    refine Filter.inter_mem (Filter.inter_mem ((hU _).2.mem_nhds (hU _).1)
      ((isOpen_capSide C H).mem_nhds (hs l))) ((Filter.biInter_mem (toFinite _)).2 fun i hi => ?_)
    exact (isCompact_range ((lowerCircle_spec C H).1 i).isEmbedding.continuous).isClosed
      |>.isOpen_compl.mem_nhds (Set.disjoint_left.1 (hdis (Ne.symm hi)) (mem_range_self (s l)))
  choose e he heV hmeet hcross using fun l =>
    exists_smallCircle ((lowerCircle_spec C H).1 (κ l)) (s l) (hV l)
  have hother : ∀ l i t u, lowerCircle C H i t = e l u → i = κ l := fun l i t u h => by
    by_contra hne
    exact mem_iInter₂.1 (heV l (mem_range_self u)).2 i hne ⟨t, h⟩
  have hcol : ∀ {l}, Disjoint (range (collar C H)) (range (e l)) := fun {l} =>
    Set.disjoint_left.2 fun y hy hy' => (heV l hy').1.2 (.inr hy)
  refine ⟨fun l => if h : l = l₀ then collar C H else e ⟨l, h⟩, l₀, ι, ⟨fun l => ?_,
    fun l l' h => ?_, ⟨l₀, dif_pos rfl, fun l hl t => ?_⟩, fun i l t u h => ?_, fun l => ?_,
    fun i => ?_⟩, dif_pos rfl, fun l i => ?_⟩
  · split_ifs
    exacts [isSmoothEmbedding_collar C H, he _]
  · dsimp only
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) h
    · exact hcol
    · exact hcol.symm
    · exact (hUd (mem_range_self _) (mem_range_self _)
        (hp.ne fun h' => h (congrArg Subtype.val h'))).mono
          (fun y hy => (heV _ hy).1.1) fun y hy => (heV _ hy).1.1
  · rw [dif_neg hl]
    exact (heV _ (mem_range_self t)).1.2
  · split_ifs at h ⊢ with h1
    · exact crosses_collar C H i t u h
    · obtain rfl := hother _ i t u h
      exact hcross _ t u h
  · split_ifs
    · exact ⟨_, exists_collar_crossing C H ⟨0, by omega⟩⟩
    · obtain ⟨t, u, htu⟩ := hmeet ⟨l, ‹_›⟩
      exact ⟨u, mem_iUnion.2 ⟨κ _, t, htu⟩⟩
  · obtain ⟨t, u, htu⟩ := hmeet (ι.symm (.inl i))
    refine ⟨ι.symm (.inl i), u, ?_⟩
    rw [dif_neg (ι.symm (.inl i)).2]
    refine ⟨t, ?_⟩
    rw [← htu]
    simp [κ, capIndex]
  · simp only [dif_neg l.2]
    constructor
    · rintro ⟨u, t, ht⟩
      exact hother _ i t u ht
    · rintro rfl
      obtain ⟨t, u, htu⟩ := hmeet l
      exact ⟨u, t, htu⟩

end FurtherProofs.BorderedRigid

end
