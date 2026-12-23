/-
Labelled grid diagrams with labelled Markov equivalent braids are joined by labelled grid moves.
-/
import Canon.Lemmas.Grid.EventMarkov
import Canon.Lemmas.Grid.HeightColour

/-!
# Labelled grid diagrams with labelled Markov equivalent braids

A labelling of the columns of a planar grid diagram that is constant on its components labels
the strands of the braid of the diagram (`Grid.Diagram.strandLabel`).  If the labelled braids of
two labelled grid diagrams are labelled Markov equivalent, then the diagrams are joined by a
finite sequence of labelled grid moves (`Grid.Diagram.lMoveEquiv_of_lMarkovEquiv`).  This is the
statement of `Grid.Events.moveEquiv_of_lMarkovEquiv` for the lists of the columns of the two
diagrams, the rows being put at heights whose colours, for a colouring of the real line in which
every colour occurs between any two heights, are the labels of the rows.  With one label for all
the columns: two grid diagrams whose braids are Markov equivalent are joined by grid moves
(`Grid.Diagram.moveEquiv_of_markovEquiv`).
-/

namespace Grid

namespace Events

/-- The element of a finite set of heights that has `i` elements of the set below it is the
element number `i` of the set in increasing order. -/
theorem orderEmbOfFin_eq_of_card_filter_lt {H : Type*} [LinearOrder H] (A : Finset H) {k : ℕ}
    (h : A.card = k) {x : H} (hx : x ∈ A) (i : Fin k) (hi : (A.filter (· < x)).card = i) :
    A.orderEmbOfFin h i = x := by
  have hx' : x ∈ Set.range (A.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨j, rfl⟩ := hx'
  have hset : A.filter (· < A.orderEmbOfFin h j) =
      (Finset.Iio j).map (A.orderEmbOfFin h).toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hy, hlt⟩
      have hy' : y ∈ Set.range (A.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hy
      obtain ⟨j', rfl⟩ := hy'
      exact ⟨j', (A.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j', hj', rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem A h j', (A.orderEmbOfFin h).lt_iff_lt.2 hj'⟩
  rw [hset, Finset.card_map, Fin.card_Iio] at hi
  rw [Fin.ext hi]

end Events

namespace Diagram

open Events

/-- The labelled braid of a labelled grid diagram is the coloured braid of the list of its
columns, when the rows lie at increasing heights whose colours are the labels of the columns of
their `O`s. -/
theorem sigma_labelledBraid_eq {κ : Type*} {n : ℕ} (G : Diagram n) {χ : ℝ → κ}
    {lab : Fin n → κ} {β : Fin n → ℝ} (hβ : StrictMono β)
    (hc : ∀ r, χ (β r) = lab (G.O.symm r)) :
    (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord), G.strandLabel lab⟩ :
        (k : ℕ) × Braid.BraidGroup k × (Fin k → κ)) =
      ⟨strands (G.eventsAt β),
        Braid.BraidGroup.mk _
          (FreeGroup.mk (finWord (strands (G.eventsAt β)) (word (G.eventsAt β)))),
        fun a => χ ((init (G.eventsAt β)).orderEmbOfFin rfl a)⟩ := by
  have hD : G.IsDiagOf (G.eventsAt β) := ⟨β, hβ, rfl⟩
  have aux : ∀ (s s' : ℕ) (w w' : List (ℕ × Bool)) (f : Fin s → κ) (f' : Fin s' → κ)
      (hs : s = s'), w = w' → (∀ a : Fin s, f a = f' (Fin.cast hs a)) →
      (⟨s, Braid.BraidGroup.mk s (FreeGroup.mk (finWord s w)), f⟩ :
          (k : ℕ) × Braid.BraidGroup k × (Fin k → κ)) =
        ⟨s', Braid.BraidGroup.mk s' (FreeGroup.mk (finWord s' w')), f'⟩ := by
    rintro s _ w _ f f' rfl rfl hf
    have hff' : f = f' := funext hf
    rw [hff']
  refine aux _ _ _ _ _ _ hD.braidStrands_eq hD.braidLetters_eq fun a => ?_
  obtain ⟨x, hx, hrank, hcx⟩ := G.exists_mem_init_eventsAt_colour hβ hc a
  rw [← hcx]
  exact congrArg χ (orderEmbOfFin_eq_of_card_filter_lt _ rfl hx _ hrank).symm

/-- **Labelled grid diagrams with labelled Markov equivalent braids are joined by labelled grid
moves.**  The columns of the two diagrams are labelled, constantly on the components, and the
strands of their braids carry the labels of their rows. -/
theorem lMoveEquiv_of_lMarkovEquiv {n n' l : ℕ} (G : Diagram n) (G' : Diagram n')
    (lab : Fin n → Fin l) (lab' : Fin n' → Fin l)
    (hlab : ∀ c, lab (G.next c) = lab c) (hlab' : ∀ c, lab' (G'.next c) = lab' c)
    (h : Braid.LMarkovEquiv
      (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord), G.strandLabel lab⟩ :
        (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l))
      ⟨G'.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord),
        G'.strandLabel lab'⟩) :
    G.LMoveEquiv lab G' lab' := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · -- without labels both diagrams are empty
    have hn : n = 0 := by
      by_contra hn
      exact (lab ⟨0, Nat.pos_of_ne_zero hn⟩).elim0
    have hn' : n' = 0 := by
      by_contra hn'
      exact (lab' ⟨0, Nat.pos_of_ne_zero hn'⟩).elim0
    subst hn hn'
    have hG : G = G' := Diagram.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have hll : lab = lab' := funext fun j => j.elim0
    rw [hG, hll]
    exact LMoveEquiv.refl _ _
  -- coloured heights for the rows of the two diagrams
  obtain ⟨χ, hχ⟩ := exists_denseColours hl
  obtain ⟨β, hβ, hcβ⟩ := exists_strictMono_colour hχ fun r => lab (G.O.symm r)
  obtain ⟨β', hβ', hcβ'⟩ := exists_strictMono_colour hχ fun r => lab' (G'.O.symm r)
  have hD : G.IsDiagOf (G.eventsAt β) := ⟨β, hβ, rfl⟩
  have hD' : G'.IsDiagOf (G'.eventsAt β') := ⟨β', hβ', rfl⟩
  rw [G.sigma_labelledBraid_eq hβ hcβ, G'.sigma_labelledBraid_eq hβ' hcβ'] at h
  have hcE : Coloured χ (G.eventsAt β) := by
    intro e he
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 he
    exact (G.colour_eventsAt hlab hcβ j).1.trans (G.colour_eventsAt hlab hcβ j).2.symm
  have hcE' : Coloured χ (G'.eventsAt β') := by
    intro e he
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 he
    exact (G'.colour_eventsAt hlab' hcβ' j).1.trans (G'.colour_eventsAt hlab' hcβ' j).2.symm
  have key := moveEquiv_of_lMarkovEquiv hχ hD.valid hD'.valid hcE hcE' h n n' G G' hD hD'
  have e₁ : (fun j : Fin n => χ ((G.eventsAt β).getD j 0).1) = lab := funext fun j => by
    rw [G.getD_eventsAt_fst, (G.colour_eventsAt hlab hcβ j).1]
  have e₂ : (fun j : Fin n' => χ ((G'.eventsAt β').getD j 0).1) = lab' := funext fun j => by
    rw [G'.getD_eventsAt_fst, (G'.colour_eventsAt hlab' hcβ' j).1]
  rwa [e₁, e₂] at key

/-- Two grid diagrams whose braids are Markov equivalent are joined by grid moves: the case of
a single label. -/
theorem moveEquiv_of_markovEquiv {n n' : ℕ} (G : Diagram n) (G' : Diagram n')
    (h : Braid.MarkovEquiv
      ⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord)⟩
      ⟨G'.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord)⟩) :
    Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2) ⟨n, G⟩ ⟨n', G'⟩ :=
  (G.lMoveEquiv_of_lMarkovEquiv G' (fun _ => (0 : Fin 1)) (fun _ => 0) (fun _ => rfl)
    (fun _ => rfl) (Braid.LMarkovEquiv.of_markovEquiv h)).reflTransGen_move

end Diagram

end Grid
