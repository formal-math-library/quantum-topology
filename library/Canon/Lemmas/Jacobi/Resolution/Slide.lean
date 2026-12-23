import Canon.Lemmas.Jacobi.Resolution.Ends

/-!
# Moving a closed block past an end

Values of states do not change when a block of ends, all whose edges stay among the block and a
set of vertices left to resolve, is moved past a neighbouring end. Without vertices this is the
generalised four-term relation among chord diagrams; in general it follows by resolving one
vertex after the other, provided the values do not depend on the sites chosen.

## Main statements

* `Jacobi.Diagram.resolve_of_isRotated`: rotating the ends does not change the value.
* `Jacobi.Diagram.resolve_slide`: a closed block moves past a neighbour.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] {G : Diagram V L}
variable {k : Type*} [CommRing k]

omit [DecidableEq V] [DecidableEq L] in
/-- With no vertex left the ends are paired among themselves. -/
theorem IsState.pair_mem_of_empty {ls : List (HalfEdge V L)} (hS : G.IsState ∅ ls)
    {x : HalfEdge V L} (hx : x ∈ ls) : G.pair x ∈ ls := by
  rcases hS.closed x (Or.inl hx) with h | ⟨t, ht, -⟩
  · exact h
  · exact absurd ht (Finset.notMem_empty _)

/-- The independence of the sites, one vertex lower. -/
theorem IndependentUpTo.mono {m n : ℕ} (h : G.IndependentUpTo k n) (hmn : m ≤ n) :
    G.IndependentUpTo k m :=
  fun R ls hR => h R ls (hR.trans hmn)

/-- Rotating the ends does not change the value of a state. -/
theorem resolve_of_isRotated {n : ℕ} (hind : G.IndependentUpTo k n) :
    ∀ {R : Finset V} {ls ls' : List (HalfEdge V L)}, R.card ≤ n → G.IsState R ls → ls ~r ls' →
      G.resolve k R ls' = G.resolve k R ls := by
  induction n with
  | zero =>
    intro R ls ls' hR hS hr
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hR), resolve_empty, resolve_empty]
    exact Space.ofWords_of_isRotated k fun _ => hr.map _
  | succ n ih =>
    intro R ls ls' hR hS hr
    by_cases h : ∃ s, G.IsSite R ls s
    · obtain ⟨s, hs⟩ := h
      have hS' := hS.perm hr.perm
      have hs' : G.IsSite R ls' s := hs.of_mem_iff fun _ => hr.mem_iff
      have hc : (R.erase s.1).card ≤ n := by
        rw [Finset.card_erase_of_mem hs.1]; omega
      rw [hind R ls hR hS s hs, hind R ls' hR hS' s hs', resolveAt, resolveAt,
        ih (hind.mono n.le_succ) hc (hS.resolve hs) (isRotated_replaceEnd _ _ hr),
        ih (hind.mono n.le_succ) hc (hS.resolve_reverse hs) (isRotated_replaceEnd _ _ hr)]
    · by_cases hR0 : R = ∅
      · subst hR0
        rw [resolve_empty, resolve_empty]
        exact Space.ofWords_of_isRotated k fun _ => hr.map _
      · rw [G.resolve_eq_zero k hR0 (not_exists.mp h),
          G.resolve_eq_zero k hR0 fun s hs => h ⟨s, hs.of_mem_iff fun _ => hr.symm.mem_iff⟩]

/-- Moving a closed block past a neighbour when no vertex is left: the generalised four-term
relation. -/
theorem resolve_slide_empty {X W Y : List (HalfEdge V L)} {q : HalfEdge V L}
    (hS : G.IsState ∅ (X ++ W ++ q :: Y)) (hW : ∀ x ∈ W, G.pair x ∈ W) :
    G.resolve k ∅ (X ++ W ++ q :: Y) = G.resolve k ∅ (X ++ q :: (W ++ Y)) := by
  have hnd : W.Nodup := hS.nodup.of_append_left.of_append_right
  have hcode : ∀ a ∈ W.map G.edgeName, (W.map G.edgeName).count a = 2 :=
    G.isCode_map_of_closed hnd hW fun x _ y _ => G.edgeName_eq_iff x y
  have hrot₁ : W ++ q :: (Y ++ X) ~r X ++ W ++ q :: Y := by
    have := List.isRotated_append (l := W ++ q :: Y) (l' := X)
    simpa [List.append_assoc] using this
  have hrot₂ : q :: (W ++ (Y ++ X)) ~r X ++ q :: (W ++ Y) := by
    have := List.isRotated_append (l := q :: (W ++ Y)) (l' := X)
    simpa [List.append_assoc] using this
  have hall : ∀ a ∈ (W ++ q :: (Y ++ X)).map G.edgeName,
      ((W ++ q :: (Y ++ X)).map G.edgeName).count a = 2 :=
    G.isCode_map_of_closed (hrot₁.perm.nodup_iff.mpr hS.nodup)
      (fun x hx => hrot₁.mem_iff.mpr (hS.pair_mem_of_empty (hrot₁.mem_iff.mp hx)))
      fun x _ y _ => G.edgeName_eq_iff x y
  set U := W.map G.edgeName with hU
  set T := (Y ++ X).map G.edgeName with hT
  set a := G.edgeName q with ha
  have e : ∀ l : List ℕ, Function.update (fun _ : Fin 1 => U ++ T) 0 l = fun _ => l := fun l => by
    funext c
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [Function.update_self]
  have hins : insertAt (fun _ : Fin 1 => U ++ T) 0 U.length a = fun _ => U ++ a :: T := by
    unfold insertAt
    rw [e, insertIdx_append_length]
  have hmiss : IsCodeMissing (fun _ : Fin 1 => U ++ T) a := by
    refine IsCodeMissing.of_isCode_insertAt (c := 0) (p := U.length) (by simp) ?_
    rw [hins, isCode_iff_flat, flat_fin_one]
    simpa [hU, hT, ha] using hall
  have key := Space.ofWords_update_slide k hmiss 0 U T rfl fun z hz _ => hcode z hz
  rw [e, e] at key
  rw [resolve_empty, resolve_empty, chordWord, chordWord,
    Space.ofWords_of_isRotated k fun _ => hrot₁.map G.edgeName,
    Space.ofWords_of_isRotated k fun _ => hrot₂.map G.edgeName]
  simpa [hU, hT, ha] using key

/-- A closed block moves past a neighbour. The block `W` is closed together with the vertices
`U`: the edges at its ends and at the slots of `U` lead to ends of the block and to slots of
`U`. -/
theorem resolve_slide {n : ℕ} (hind : G.IndependentUpTo k n) :
    ∀ {R U : Finset V} {X W Y : List (HalfEdge V L)} {q : HalfEdge V L}, R.card ≤ n →
      G.IsState R (X ++ W ++ q :: Y) → U ⊆ R → G.IsLiveClosed U W →
      G.resolve k R (X ++ W ++ q :: Y) = G.resolve k R (X ++ q :: (W ++ Y)) := by
  induction n with
  | zero =>
    intro R U X W Y q hR hS hUR hW
    obtain rfl : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hR)
    obtain rfl : U = ∅ := Finset.subset_empty.mp hUR
    exact resolve_slide_empty hS fun x hx => (hW x (Or.inl hx)).elim id fun ⟨t, ht, _⟩ =>
      absurd ht (Finset.notMem_empty _)
  | succ n ih =>
    intro R U X W Y q hR hS hUR hW
    have hp : (X ++ W ++ q :: Y).Perm (X ++ q :: (W ++ Y)) := by
      rw [List.append_assoc]
      exact List.perm_middle.append_left X
    by_cases h : ∃ s, G.IsSite R (X ++ W ++ q :: Y) s
    swap
    · by_cases hR0 : R = ∅
      · subst hR0
        obtain rfl : U = ∅ := Finset.subset_empty.mp hUR
        exact resolve_slide_empty hS fun x hx => (hW x (Or.inl hx)).elim id fun ⟨t, ht, _⟩ =>
          absurd ht (Finset.notMem_empty _)
      · rw [G.resolve_eq_zero k hR0 (not_exists.mp h),
          G.resolve_eq_zero k hR0 fun s hs => h ⟨s, hs.of_mem_iff fun _ => hp.symm.mem_iff⟩]
    obtain ⟨s, hs⟩ := h
    have hind' := hind.mono n.le_succ
    have hc : (R.erase s.1).card ≤ n := by
      rw [Finset.card_erase_of_mem hs.1]; omega
    rw [hind R _ hR hS s hs,
      hind R _ hR (hS.perm hp) s (hs.of_mem_iff fun _ => hp.mem_iff), resolveAt, resolveAt]
    have hnd := hS.nodup
    have hsW : Sum.inl s ∉ W := fun e => hS.notMem s hs.1 (by simp [e])
    have hnW : ∀ t : V × Fin 3, t.1 ∈ U → Sum.inl t ∉ W := fun t ht e =>
      hS.notMem t (hUR ht) (by simp [e])
    -- an edge from a slot of `U` stays in the block
    have hUW : s.1 ∈ U → G.pair (Sum.inl s) ∈ W := fun hU => by
      rcases hW _ (Or.inr ⟨s, hU, rfl⟩) with e | ⟨t, ht, e⟩
      · exact e
      · exact absurd (e ▸ hs.2) (hS.notMem t (hUR ht))
    have step : ∀ l : List (HalfEdge V L), l.Perm (newEnds s) →
        G.IsState (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) l (X ++ W ++ q :: Y)) →
        G.resolve k (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) l (X ++ W ++ q :: Y)) =
          G.resolve k (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) l (X ++ q :: (W ++ Y))) := by
      intro l hl hst
      rw [replaceEnd_append, replaceEnd_append, replaceEnd_cons] at hst ⊢
      rw [replaceEnd_append, replaceEnd_cons, replaceEnd_append]
      by_cases hq : q = G.pair (Sum.inl s)
      · -- the neighbour is replaced by two neighbours
        rw [if_pos hq] at hst ⊢
        have hqW : G.pair (Sum.inl s) ∉ W := fun e => by
          rw [← hq] at e
          exact List.disjoint_of_nodup_append hnd (List.mem_append_right X e) List.mem_cons_self
        rw [replaceEnd_of_notMem l hqW] at hst ⊢
        have hsub : U ⊆ R.erase s.1 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun e => hqW (hUW (e ▸ hx)), hUR hx⟩
        obtain ⟨a, b, rfl⟩ : ∃ a b, l = [a, b] := by
          have hlen := hl.length_eq
          match l, hlen with
          | [a, b], _ => exact ⟨a, b, rfl⟩
        set X' := replaceEnd (G.pair (Sum.inl s)) [a, b] X
        set Y' := replaceEnd (G.pair (Sum.inl s)) [a, b] Y
        have hst' : G.IsState (R.erase s.1) (X' ++ W ++ a :: (b :: Y')) := by simpa using hst
        have h1 := ih hind' hc hst' hsub hW
        have hst'' : G.IsState (R.erase s.1) (X' ++ [a] ++ W ++ b :: Y') := by
          refine hst'.perm ?_
          simp only [List.append_assoc, List.singleton_append]
          exact List.perm_middle.append_left X'
        have h2 := ih hind' hc hst'' hsub hW
        simpa [List.append_assoc] using h1.trans (by simpa [List.append_assoc] using h2)
      · rw [if_neg hq] at hst ⊢
        set X' := replaceEnd (G.pair (Sum.inl s)) l X
        set Y' := replaceEnd (G.pair (Sum.inl s)) l Y
        set W' := replaceEnd (G.pair (Sum.inl s)) l W with hW'
        have hst' : G.IsState (R.erase s.1) (X' ++ W' ++ q :: Y') := by simpa using hst
        by_cases hqW : G.pair (Sum.inl s) ∈ W
        · -- the site lies in the block
          have hU : s.1 ∈ U := by
            rcases hW _ (Or.inl hqW) with e | ⟨t, ht, e⟩
            · rw [G.pair_pair] at e
              exact absurd e hsW
            · rw [G.pair_pair] at e
              exact (congrArg Prod.fst (Sum.inl_injective e)) ▸ ht
          have hW'' : G.IsLiveClosed (U.erase s.1) W' :=
            (hW.resolve hU hqW hnW).of_mem_iff fun _ =>
              (replaceEnd_perm_of_perm _ hl.symm _).mem_iff
          exact ih hind' hc hst' (Finset.erase_subset_erase _ hUR) hW''
        · have hsub : U ⊆ R.erase s.1 := fun x hx =>
            Finset.mem_erase.mpr ⟨fun e => hqW (hUW (e ▸ hx)), hUR hx⟩
          have e : W' = W := replaceEnd_of_notMem l hqW
          exact ih hind' hc hst' hsub (e.symm ▸ hW)
    rw [step _ (List.Perm.refl _) (hS.resolve hs),
      step _ (List.reverse_perm _) (hS.resolve_reverse hs)]

end Diagram

end Jacobi
