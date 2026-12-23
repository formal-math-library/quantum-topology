import Canon.Lemmas.Graph.EdgeListTutte

/-!
# Relabelling the vertices of an edge list

The Tutte polynomial of the multigraph of an edge list does not change when the vertices are
renamed by a map that is injective on the ends of the edges: vertices that are an end of no edge
may be dropped, added or identified.
-/

namespace Graph

open MvPolynomial

variable {α α' : Type*} [DecidableEq α] [DecidableEq α']

/-- The number of the pairs of a list that join two different labels at the moment they are
merged, starting from the labelling `l`. -/
def mergeCount (l : α → α) : List (α × α) → ℕ
  | [] => 0
  | p :: ps => (if l p.1 = l p.2 then 0 else 1) + mergeCount (mergeLabel l p) ps

/-- A pair whose entries have the same label merges nothing. -/
theorem mergeLabel_of_eq {l : α → α} {p : α × α} (h : l p.1 = l p.2) : mergeLabel l p = l := by
  funext w
  simp only [mergeLabel]
  split_ifs with hw
  · rw [h, hw]
  · rfl

/-- A pair whose entries have different labels removes the label of its second entry. -/
theorem image_mergeLabel_of_ne [Fintype α] {l : α → α} {p : α × α} (h : l p.1 ≠ l p.2) :
    Finset.univ.image (mergeLabel l p) = (Finset.univ.image l).erase (l p.2) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, mergeLabel]
  constructor
  · rintro ⟨w, rfl⟩
    split_ifs with hw
    · exact ⟨h, p.1, rfl⟩
    · exact ⟨hw, w, rfl⟩
  · rintro ⟨hx, w, rfl⟩
    exact ⟨w, if_neg hx⟩

/-- Merging along a list of pairs removes one label for every pair that joins two different
labels. -/
theorem card_image_foldl_mergeLabel_add [Fintype α] (ps : List (α × α)) (l : α → α) :
    (Finset.univ.image (ps.foldl mergeLabel l)).card + mergeCount l ps =
      (Finset.univ.image l).card := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, mergeCount, ← add_assoc, add_right_comm, ih]
    by_cases h : l p.1 = l p.2
    · rw [if_pos h, mergeLabel_of_eq h, add_zero]
    · rw [if_neg h, image_mergeLabel_of_ne h]
      exact Finset.card_erase_add_one (Finset.mem_image_of_mem l (Finset.mem_univ _))

/-- The number of effective merges along a list of pairs is at most the length of the list. -/
theorem mergeCount_le_length (l : α → α) (ps : List (α × α)) : mergeCount l ps ≤ ps.length := by
  induction ps generalizing l with
  | nil => exact le_rfl
  | cons p ps ih =>
    have h := ih (mergeLabel l p)
    rw [mergeCount, List.length_cons]
    split_ifs <;> omega

/-- The number of effective merges does not change under a map of the vertices that is injective
on a set which contains the entries of the pairs and is stable under the labelling. -/
theorem mergeCount_map {φ : α → α'} {S : Set α} (hφ : Set.InjOn φ S) (ps : List (α × α))
    (hps : ∀ p ∈ ps, p.1 ∈ S ∧ p.2 ∈ S) (l : α → α) (l' : α' → α')
    (hl : ∀ x ∈ S, l x ∈ S) (hl' : ∀ x ∈ S, l' (φ x) = φ (l x)) :
    mergeCount l' (ps.map (Prod.map φ φ)) = mergeCount l ps := by
  induction ps generalizing l l' with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp1, hp2⟩ := hps p List.mem_cons_self
    have hiff : ∀ x ∈ S, l' (φ x) = l' (φ p.2) ↔ l x = l p.2 := fun x hx => by
      rw [hl' x hx, hl' p.2 hp2]
      exact hφ.eq_iff (hl x hx) (hl p.2 hp2)
    rw [List.map_cons, mergeCount, mergeCount]
    congr 1
    · simp only [Prod.map_fst, Prod.map_snd]
      rw [if_congr (hiff p.1 hp1) rfl rfl]
    · refine ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ _ ?_ ?_
      · intro x hx
        simp only [mergeLabel]
        split_ifs
        · exact hl _ hp1
        · exact hl _ hx
      · intro x hx
        simp only [mergeLabel, Prod.map_fst, Prod.map_snd]
        rw [if_congr (hiff x hx) rfl rfl, hl' p.1 hp1, hl' x hx]
        split_ifs <;> rfl

/-- The pairs of the list `es` at the positions in `A`, in the order of the list. -/
def edgeListSelect {n : ℕ} (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    List (Fin n × Fin n) :=
  ((List.finRange es.length).filter (· ∈ A)).map fun i => es[i]

/-- The rank of a set of positions of an edge list, `n` minus the number of labels left, is the
number of effective merges along the pairs at these positions. -/
theorem sub_edgeListComponents_eq_mergeCount {n : ℕ} (es : List (Fin n × Fin n))
    (A : Finset (Fin es.length)) :
    n - edgeListComponents es A = mergeCount id (edgeListSelect es A) := by
  have h := card_image_foldl_mergeLabel_add (edgeListSelect es A) (id : Fin n → Fin n)
  rw [Finset.image_id, Finset.card_univ, Fintype.card_fin] at h
  have h' : edgeListComponents es A =
      (Finset.univ.image ((edgeListSelect es A).foldl mergeLabel id)).card := rfl
  omega

/-- The rank of a set of positions of an edge list is at most the number of the positions. -/
theorem sub_edgeListComponents_le_card {n : ℕ} (es : List (Fin n × Fin n))
    (A : Finset (Fin es.length)) : n - edgeListComponents es A ≤ A.card := by
  rw [sub_edgeListComponents_eq_mergeCount]
  refine (mergeCount_le_length _ _).trans (le_of_eq ?_)
  have hnd : ((List.finRange es.length).filter (· ∈ A)).Nodup :=
    (List.nodup_finRange _).filter _
  have hA : ((List.finRange es.length).filter (· ∈ A)).toFinset = A := by
    ext j
    simp
  rw [edgeListSelect, List.length_map, ← List.toFinset_card_of_nodup hnd, hA]

/-- The numbers below the length of a mapped list are those below the length of the list. -/
theorem finRange_length_map {β β' : Type*} (ψ : β → β') (es : List β) :
    List.finRange (es.map ψ).length =
      (List.finRange es.length).map (finCongr (List.length_map ψ).symm) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_finRange, List.getElem_finRange]
  rfl

/-- Selecting positions commutes with renaming the vertices. -/
theorem edgeListSelect_map {n n' : ℕ} (φ : Fin n → Fin n') (es : List (Fin n × Fin n))
    (A : Finset (Fin es.length)) :
    edgeListSelect (es.map (Prod.map φ φ))
        (A.map (finCongr (List.length_map (Prod.map φ φ)).symm).toEmbedding) =
      (edgeListSelect es A).map (Prod.map φ φ) := by
  unfold edgeListSelect
  rw [finRange_length_map, List.filter_map, List.map_map, List.map_map]
  congr 1
  · funext i
    simp
  · congr 1
    funext i
    simp

/-- The effective merges of a renamed edge list are those of the list, when the renaming is
injective on the ends of the edges. -/
theorem mergeCount_edgeListSelect_map {n n' : ℕ} (φ : Fin n → Fin n')
    (es : List (Fin n × Fin n)) (hφ : Set.InjOn φ {v | ∃ p ∈ es, v = p.1 ∨ v = p.2})
    (A : Finset (Fin es.length)) :
    mergeCount id (edgeListSelect (es.map (Prod.map φ φ))
        (A.map (finCongr (List.length_map (Prod.map φ φ)).symm).toEmbedding)) =
      mergeCount id (edgeListSelect es A) := by
  rw [edgeListSelect_map]
  refine mergeCount_map hφ _ (fun p hp => ?_) id id (fun x hx => hx) fun x _ => rfl
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  exact ⟨⟨es[i], List.getElem_mem _, Or.inl rfl⟩, ⟨es[i], List.getElem_mem _, Or.inr rfl⟩⟩

/-- **Relabelling the vertices of an edge list.** The Tutte polynomial of the multigraph of an
edge list does not change when the vertices are renamed by a map that is injective on the ends
of the edges; the numbers of vertices may differ, since vertices that are an end of no edge do
not count. -/
theorem tuttePolynomialB_toGraph_map {n n' : ℕ} (es : List (Fin n × Fin n))
    (φ : Fin n → Fin n')
    (hφ : ∀ p ∈ es, ∀ q ∈ es, ∀ x ∈ [p.1, p.2], ∀ y ∈ [q.1, q.2], φ x = φ y → x = y) :
    (Code.toGraph (es.map fun p => (φ p.1, φ p.2))).tuttePolynomialB =
      (Code.toGraph es).tuttePolynomialB := by
  have hinj : Set.InjOn φ {v | ∃ p ∈ es, v = p.1 ∨ v = p.2} := by
    rintro x ⟨p, hp, hx⟩ y ⟨q, hq, hy⟩ hxy
    exact hφ p hp q hq x (by simpa using hx) y (by simpa using hy) hxy
  change (Code.toGraph (es.map (Prod.map φ φ))).tuttePolynomialB = _
  rw [tuttePolynomial_toGraph, tuttePolynomial_toGraph]
  simp only [sub_edgeListComponents_eq_mergeCount]
  let e : Fin es.length ≃ Fin (es.map (Prod.map φ φ)).length :=
    finCongr (List.length_map (Prod.map φ φ)).symm
  have huniv : (Finset.univ : Finset (Fin (es.map (Prod.map φ φ)).length)) =
      Finset.univ.map e.toEmbedding := (Finset.map_univ_equiv e).symm
  symm
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun A => ?_
  rw [Equiv.finsetCongr_apply, huniv, mergeCount_edgeListSelect_map φ es hinj,
    mergeCount_edgeListSelect_map φ es hinj, Finset.card_map]

end Graph
