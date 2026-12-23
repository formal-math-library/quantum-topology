import Canon.Lemmas.Links2.FatGraphMoves.Edge
import Canon.Lemmas.Links2.Graph.GraphMap
import Canon.Published2.FatGraphMove

/-!
# The map of a fat graph to the fat graph with one edge contracted

## Main results

* `Published2.FatGraphMoves.contractMap`: the map that contracts an edge.
* `Published2.FatGraphMoves.isChain_mapPath_contractMap`: it carries boundary walks to boundary
  walks.
-/

namespace Published2.FatGraphMoves

open FatGraphMove Classical

variable {V L : Type*} (Γ : FatGraph V L) (e : L) (he : Γ.source e ≠ Γ.target e)

variable {Γ e} in
/-- The vertex that comes from `x` is a vertex of the fat graph in which `e` is contracted. -/
theorem ite_source_ne (he : Γ.source e ≠ Γ.target e) (x : V) :
    (if x = Γ.source e then Γ.target e else x) ≠ Γ.source e := by
  split_ifs with h
  exacts [he.symm, h]

/-- The map from a fat graph to the fat graph in which the edge `e` is contracted. -/
noncomputable def contractMap : GraphMap Γ.toLinkGraph (contract Γ e he).toLinkGraph where
  onVertex x := ⟨if x = Γ.source e then Γ.target e else x, ite_source_ne he x⟩
  onEdge i := if h : i = e ∨ i = Γ.reverse e then [] else [⟨i, h⟩]
  isEdgePath_onEdge i := by
    by_cases h : i = e ∨ i = Γ.reverse e
    · rw [dif_pos h]
      refine Subtype.ext ?_
      have h1 : Γ.source (Γ.reverse e) = Γ.target e := congrArg Γ.target (Γ.reverse_reverse e)
      have h2 : Γ.target (Γ.reverse e) = Γ.source e := rfl
      obtain rfl | rfl := h
      · exact (if_pos rfl).trans (if_neg he.symm).symm
      · exact (if_neg (h1 ▸ he.symm)).trans (h1.trans (if_pos h2).symm)
    · rw [dif_neg h]
      exact ⟨rfl, rfl⟩
  onEdge_reverse i := by
    by_cases h : i = e ∨ i = Γ.reverse e
    · rw [dif_pos h, dif_pos (Γ.reverse_eq_or_eq_iff.2 h)]
      rfl
    · rw [dif_neg h, dif_neg (mt Γ.reverse_eq_or_eq_iff.1 h)]
      rfl

variable {Γ e he}

/-- The link that follows a link on its face after the contraction of `e`. -/
theorem facePerm_contract (k : {i : L // ¬ (i = e ∨ i = Γ.reverse e)}) :
    ((contract Γ e he).facePerm k).1 = Γ.facePerm k ∨
      (Γ.facePerm k = e ∨ Γ.facePerm k = Γ.reverse e) ∧
        (((contract Γ e he).facePerm k).1 = Γ.facePerm (Γ.facePerm k) ∨
          (Γ.facePerm (Γ.facePerm k) = e ∨ Γ.facePerm (Γ.facePerm k) = Γ.reverse e) ∧
            ((contract Γ e he).facePerm k).1 = Γ.facePerm (Γ.facePerm (Γ.facePerm k))) := by
  have h0 : ((contract Γ e he).facePerm k).1 = Γ.reverse (Γ.joinNext e k) := rfl
  have hs : ∀ i, Γ.facePerm i = Γ.reverse (Γ.next i) := fun _ => rfl
  by_cases h1 : Γ.next k = e
  · refine .inr ⟨.inr (by rw [hs, h1]), ?_⟩
    rw [h0, Γ.joinNext_apply_of_next_eq k.2 h1, hs k, h1]
    split_ifs with h2
    · refine .inr ⟨.inl (by rw [hs, h2, Γ.reverse_reverse]), ?_⟩
      rw [hs (Γ.reverse e), h2, Γ.reverse_reverse, hs]
    · exact .inl (hs _).symm
  by_cases h2 : Γ.next k = Γ.reverse e
  · refine .inr ⟨.inl (by rw [hs, h2, Γ.reverse_reverse]), ?_⟩
    rw [h0, Γ.joinNext_apply_of_next_eq_reverse k.2 h2, hs k, h2, Γ.reverse_reverse]
    split_ifs with h3
    · refine .inr ⟨.inr (by rw [hs, h3]), ?_⟩
      rw [hs e, h3, hs]
    · exact .inl (hs _).symm
  · exact .inl (by rw [h0, Γ.joinNext_apply_of_ne k.2 h1 h2, hs])

/-- The boundary walks of the faces become boundary walks when the links of `e` are left out. -/
theorem isChain_mapPath_contractMap (i : L) (n : ℕ) :
    ((contractMap Γ e he).mapPath (List.iterate Γ.facePerm i n)).IsChain
      fun k k' => k' = (contract Γ e he).facePerm k := by
  have hpos : ∀ i n, i = e ∨ i = Γ.reverse e →
      (contractMap Γ e he).mapPath (List.iterate Γ.facePerm i (n + 1)) =
        (contractMap Γ e he).mapPath (List.iterate Γ.facePerm (Γ.facePerm i) n) := fun i n h => by
    rw [List.iterate, GraphMap.mapPath_cons]
    exact congrArg (· ++ _) (dif_pos h)
  have hneg : ∀ i n (h : ¬ (i = e ∨ i = Γ.reverse e)),
      (contractMap Γ e he).mapPath (List.iterate Γ.facePerm i (n + 1)) =
        ⟨i, h⟩ :: (contractMap Γ e he).mapPath (List.iterate Γ.facePerm (Γ.facePerm i) n) :=
    fun i n h => by
      rw [List.iterate, GraphMap.mapPath_cons]
      exact congrArg (· ++ _) (dif_neg h)
  have hhead : ∀ i n, ¬ (i = e ∨ i = Γ.reverse e) →
      ∀ y ∈ ((contractMap Γ e he).mapPath (List.iterate Γ.facePerm i n)).head?, i = y.1 := by
    rintro i (_ | n) h y hy
    · simp [GraphMap.mapPath] at hy
    · rw [hneg i n h] at hy
      exact congrArg Subtype.val (Option.some_inj.1 hy)
  suffices h : ∀ n i, ((contractMap Γ e he).mapPath (List.iterate Γ.facePerm i n)).IsChain
      (fun k k' => k' = (contract Γ e he).facePerm k) ∧ ∀ k : {i : L // ¬ (i = e ∨ i = Γ.reverse e)},
        Γ.facePerm k = i → ∀ y ∈ ((contractMap Γ e he).mapPath (List.iterate Γ.facePerm i n)).head?,
          y = (contract Γ e he).facePerm k from (h n i).1
  intro n
  induction n with
  | zero => exact fun i => ⟨.nil, fun _ _ y hy => by simp [GraphMap.mapPath] at hy⟩
  | succ n ih =>
    intro i
    by_cases h : i = e ∨ i = Γ.reverse e
    · rw [hpos i n h]
      refine ⟨(ih _).1, ?_⟩
      rintro k rfl y hy
      obtain h1 | ⟨-, h1 | ⟨h1, h2⟩⟩ := facePerm_contract (he := he) k
      · exact (((contract Γ e he).facePerm k).2 (h1 ▸ h)).elim
      · exact Subtype.ext ((hhead _ n (h1 ▸ ((contract Γ e he).facePerm k).2) y hy).symm.trans h1.symm)
      · cases n with
        | zero => simp [GraphMap.mapPath] at hy
        | succ n =>
          rw [hpos _ n h1] at hy
          exact Subtype.ext ((hhead _ n (h2 ▸ ((contract Γ e he).facePerm k).2) y hy).symm.trans h2.symm)
    · rw [hneg i n h]
      refine ⟨List.isChain_cons.2 ⟨(ih _).2 ⟨i, h⟩ rfl, (ih _).1⟩, ?_⟩
      rintro k rfl y hy
      obtain h1 | ⟨h1, -⟩ := facePerm_contract (he := he) k
      · exact Subtype.ext ((congrArg Subtype.val (Option.some_inj.1 hy)).symm.trans h1.symm)
      · exact (h h1).elim

end Published2.FatGraphMoves
