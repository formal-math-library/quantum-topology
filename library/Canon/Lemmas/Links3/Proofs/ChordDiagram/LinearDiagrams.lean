import Canon.Lemmas.Links3.Proofs.ChordDiagram.CircularDiagrams
import Canon.Other.Proofs.FiniteType.ChordProduct
import Canon.Topology.Knot.FiniteType.Vassiliev

/-!
# Chord words on an interval and linear chord diagrams

The chord diagrams of the proofs on one interval are the official linear chord diagrams: a word is
sent to the diagram whose chords join the places of equal letters. Stacking is concatenation, the
diagram that is put below coming first, and the diagram without chords is the unit on both sides.

## Main definitions

* `Published3.Links.LineWords.DrawsLinear`: a word draws a linear chord diagram.
* `Published3.Links.LineWords.toLinear`: the linear chord diagram of a diagram on an interval.
* `Published3.Links.LineWords.linearEquiv`: the diagrams with `n` chords correspond.

## Main results

* `Published3.Links.LineWords.toLinear_mk`: a chord word is sent to the diagram that it draws.
* `Published3.Links.LineWords.toLinear_stack`: stacking is concatenation.
* `Published3.Links.LineWords.toLinear_empty`: the diagrams without chords agree.
-/

namespace Published3.Links.LineWords

open Canon.FiniteType CircularChordDiagram CircleChords

variable {α β : Type*} {n : ℕ}

/-- The word `l` draws the linear chord diagram `D`: it has a letter for each endpoint, and two
letters are equal exactly at the two ends of a chord. -/
def DrawsLinear (l : List α) (D : LinearChordDiagram) : Prop :=
  l.length = 2 * D.degree ∧ ∀ i < 2 * D.degree, ∀ j < 2 * D.degree,
    (l[i]? = l[j]? ↔ j = i ∨ j = D.pair i)

/-- The partner of an endpoint is an endpoint. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have := (D.pair_eq_self (D.pair i)).2 (not_lt.1 h)
  rw [D.pair_pair] at this
  exact absurd ((D.pair_eq_self i).1 this.symm) (not_le.2 hi)

namespace DrawsLinear

variable {l m : List α} {D E : LinearChordDiagram}

/-- A word draws one linear chord diagram at most. -/
theorem eq (h : DrawsLinear l D) (h' : DrawsLinear l E) : D = E := by
  have hd : D.degree = E.degree := by
    have := h.1.symm.trans h'.1
    omega
  refine LinearChordDiagram.ext hd (funext fun i => ?_)
  by_cases hi : i < 2 * D.degree
  · have hj := pair_lt D hi
    exact ((h'.2 i (hd ▸ hi) _ (hd ▸ hj)).1 ((h.2 i hi _ hj).2 (.inr rfl))).resolve_left fun e =>
      absurd ((D.pair_eq_self i).1 e) (not_le.2 hi)
  · rw [(D.pair_eq_self i).2 (not_lt.1 hi), (E.pair_eq_self i).2 (hd ▸ not_lt.1 hi)]

/-- Renaming the chords injectively does not change the diagram. -/
theorem map (h : DrawsLinear l D) {g : α → β} (hg : Function.Injective g) :
    DrawsLinear (l.map g) D := by
  refine ⟨by rw [List.length_map, h.1], fun i hi j hj => ?_⟩
  rw [List.getElem?_map, List.getElem?_map, (Option.map_injective hg).eq_iff, h.2 i hi j hj]

/-- If two words draw diagrams and have no letter in common, then together they draw the
concatenation. -/
theorem append (h : DrawsLinear l D) (h' : DrawsLinear m E) (hd : l.Disjoint m) :
    DrawsLinear (l ++ m) (D.concat E) := by
  have hdeg : 2 * (D.concat E).degree = 2 * D.degree + 2 * E.degree := Nat.mul_add ..
  refine ⟨by rw [List.length_append, h.1, h'.1, hdeg], fun i hi j hj => ?_⟩
  have hp : (D.concat E).pair i =
      if i < 2 * D.degree then D.pair i else E.pair (i - 2 * D.degree) + 2 * D.degree := rfl
  have hne : ∀ a < 2 * D.degree, ∀ b < 2 * E.degree, l[a]? ≠ m[b]? := fun a ha b hb e => by
    rw [List.getElem?_eq_getElem (h.1 ▸ ha), List.getElem?_eq_getElem (h'.1 ▸ hb),
      Option.some.injEq] at e
    exact hd (e ▸ List.getElem_mem _ : m[b]'(h'.1 ▸ hb) ∈ l) (List.getElem_mem _)
  rw [hp]
  rcases lt_or_ge i (2 * D.degree) with hi' | hi' <;>
    rcases lt_or_ge j (2 * D.degree) with hj' | hj'
  · rw [List.getElem?_append_left (h.1 ▸ hi'), List.getElem?_append_left (h.1 ▸ hj'), if_pos hi',
      h.2 i hi' j hj']
  · rw [List.getElem?_append_left (h.1 ▸ hi'), List.getElem?_append_right (h.1 ▸ hj'), if_pos hi',
      h.1]
    have := pair_lt D hi'
    exact iff_of_false (hne i hi' _ (by omega)) (by omega)
  · rw [List.getElem?_append_right (h.1 ▸ hi'), List.getElem?_append_left (h.1 ▸ hj'),
      if_neg (not_lt.2 hi'), h.1]
    exact iff_of_false (hne j hj' _ (by omega)).symm (by omega)
  · rw [List.getElem?_append_right (h.1 ▸ hi'), List.getElem?_append_right (h.1 ▸ hj'),
      if_neg (not_lt.2 hi'), h.1, h'.2 _ (by omega) _ (by omega)]
    omega

end DrawsLinear

/-- Cutting the circle at the base point turns the pairings of `2 n` endpoints into the linear chord
diagrams with `n` chords. -/
def pairingEquiv (n : ℕ) : Pairing n ≃ {D : LinearChordDiagram // D.degree = n} where
  toFun σ := ⟨{
    degree := n
    pair i := if h : i < 2 * n then (σ.toPerm ⟨i, h⟩ : ℕ) else i
    pair_pair i := by
      by_cases h : i < 2 * n
      · simp [h, Pairing.toPerm_toPerm]
      · simp [h]
    pair_eq_self i := by
      by_cases h : i < 2 * n
      · simp only [h, dif_pos]
        exact iff_of_false (fun e => σ.2.2 ⟨i, h⟩ (Fin.ext e)) (not_le.2 h)
      · simp [h, not_lt.1 h] }, rfl⟩
  invFun D := by
    obtain ⟨D, rfl⟩ := D
    let q : Fin (2 * D.degree) → Fin (2 * D.degree) := fun i => ⟨D.pair i, pair_lt D i.2⟩
    have hq : ∀ i, q (q i) = i := fun i => Fin.ext (D.pair_pair i)
    exact ⟨⟨q, q, hq, hq⟩, Equiv.ext hq, fun i e =>
      absurd ((D.pair_eq_self i).1 (congrArg Fin.val e)) (not_le.2 i.2)⟩
  left_inv σ := Subtype.ext (Equiv.ext fun i => Fin.ext (dif_pos i.2))
  right_inv := by
    rintro ⟨D, rfl⟩
    refine Subtype.ext (LinearChordDiagram.ext rfl (funext fun i => ?_))
    by_cases h : i < 2 * D.degree
    · exact dif_pos h
    · exact (dif_neg h).trans ((D.pair_eq_self i).2 (not_lt.1 h)).symm

/-- The names of the chords of a pairing draw its linear chord diagram. -/
theorem drawsLinear_ofFn_iff {f : Fin (2 * n) → α} {σ : Pairing n} :
    DrawsLinear (List.ofFn f) (pairingEquiv n σ) ↔ NamesChords f σ := by
  have hp : ∀ (i : ℕ) (hi : i < 2 * n), (pairingEquiv n σ).1.pair i = σ.toPerm ⟨i, hi⟩ :=
    fun i hi => dif_pos hi
  constructor
  · intro h i j
    have := h.2 i i.2 j j.2
    rw [hp i i.2] at this
    simpa [Fin.ext_iff] using this
  · intro h
    refine ⟨List.length_ofFn .., fun i hi j hj => ?_⟩
    rw [hp i hi]
    simpa [Fin.ext_iff, show i < 2 * n from hi, show j < 2 * n from hj] using h ⟨i, hi⟩ ⟨j, hj⟩

section Words

variable [DecidableEq α] [DecidableEq β]

/-- On an interval every letter of a chord word occurs twice. -/
theorem count_interval (w : ChordWord Skeleton.interval α) (a : α) :
    (w.word (.inr 0)).count a = 2 := by
  simpa [Fintype.sum_sum_type] using w.count_eq_two a

/-- Every chord word on an interval draws a linear chord diagram. -/
theorem exists_drawsLinear [Fintype α] (w : ChordWord Skeleton.interval α)
    (h : Fintype.card α = n) : ∃ D, DrawsLinear (w.word (.inr 0)) D ∧ D.degree = n := by
  obtain ⟨f, hf⟩ := exists_ofFn_eq
    ((length_eq_of_count_eq (count_interval w)).trans (by rw [h] : _ = 2 * n))
  obtain ⟨σ, hσ⟩ := exists_namesChords (f := f) fun a => hf ▸ count_interval w a
  exact ⟨_, hf ▸ drawsLinear_ofFn_iff.2 hσ, (pairingEquiv n σ).2⟩

/-- Chord words on an interval that draw the same linear chord diagram draw the same diagram. -/
theorem DrawsLinear.equivalent {w : ChordWord Skeleton.interval α}
    {w' : ChordWord Skeleton.interval β} {D : LinearChordDiagram}
    (h : DrawsLinear (w.word (.inr 0)) D) (h' : DrawsLinear (w'.word (.inr 0)) D) :
    w.Equivalent w' := by
  obtain ⟨f, hf⟩ := exists_ofFn_eq h.1
  obtain ⟨g, hg⟩ := exists_ofFn_eq h'.1
  obtain ⟨σ, hσ⟩ := (pairingEquiv D.degree).surjective ⟨D, rfl⟩
  have hD : (pairingEquiv D.degree σ : LinearChordDiagram) = D := congrArg Subtype.val hσ
  have hfs : NamesChords f σ := drawsLinear_ofFn_iff.1 (by rwa [hD, ← hf])
  have hgs : NamesChords g σ := drawsLinear_ofFn_iff.1 (by rwa [hD, ← hg])
  obtain ⟨e, rfl⟩ := hfs.exists_equiv hgs (surjective_of_count fun a => hf ▸ count_interval w a)
    (surjective_of_count fun a => hg ▸ count_interval w' a)
  refine ⟨e, fun c => ?_⟩
  rcases c with c | c
  · exact c.elim0
  · obtain rfl : c = 0 := Subsingleton.elim c 0
    exact .of_eq (by rw [hf, hg, List.map_ofFn])

/-- Equivalent chord words on an interval draw the same linear chord diagram. -/
theorem DrawsLinear.eq_of_equivalent {w : ChordWord Skeleton.interval α}
    {w' : ChordWord Skeleton.interval β} {D E : LinearChordDiagram}
    (h : DrawsLinear (w.word (.inr 0)) D) (h' : DrawsLinear (w'.word (.inr 0)) E)
    (hw : w.Equivalent w') : D = E := by
  obtain ⟨e, he⟩ := hw
  exact (h.map e.injective).eq ((he (.inr 0) : _ = w'.word (.inr 0)) ▸ h')

end Words

/-- The linear chord diagram that a chord word on an interval draws. -/
noncomputable def linearOf (w : ChordWord Skeleton.interval (Fin n)) : LinearChordDiagram :=
  (exists_drawsLinear w (Fintype.card_fin n)).choose

/-- The word draws its linear chord diagram. -/
theorem drawsLinear_linearOf (w : ChordWord Skeleton.interval (Fin n)) :
    DrawsLinear (w.word (.inr 0)) (linearOf w) :=
  (exists_drawsLinear w (Fintype.card_fin n)).choose_spec.1

/-- The linear chord diagram of a chord diagram on an interval: the one that its words draw. -/
noncomputable def toLinear : ChordDiagram Skeleton.interval n → LinearChordDiagram :=
  Quotient.lift linearOf fun w w' h =>
    (drawsLinear_linearOf w).eq_of_equivalent (drawsLinear_linearOf w') h

/-- A chord word is sent to the linear chord diagram that it draws. -/
theorem toLinear_mk {w : ChordWord Skeleton.interval (Fin n)} {D : LinearChordDiagram}
    (h : DrawsLinear (w.word (.inr 0)) D) : toLinear (.mk w) = D :=
  (drawsLinear_linearOf w).eq h

/-- A chord word with any names is sent to the linear chord diagram that it draws. -/
theorem toLinear_diagram [DecidableEq α] [Fintype α] {w : ChordWord Skeleton.interval α}
    {D : LinearChordDiagram} (h : DrawsLinear (w.word (.inr 0)) D) (hn : Fintype.card α = n) :
    toLinear (w.diagram hn) = D :=
  toLinear_mk (h.map (Fintype.equivFinOfCardEq hn).injective)

/-- The number of chords is the degree. -/
theorem degree_toLinear (D : ChordDiagram Skeleton.interval n) : (toLinear D).degree = n := by
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨D, h, hD⟩ := exists_drawsLinear w (Fintype.card_fin n)
  rw [toLinear_mk h, hD]

/-- **Chord diagrams on an interval** are the linear chord diagrams. -/
noncomputable def linearEquiv (n : ℕ) :
    ChordDiagram Skeleton.interval n ≃ {D : LinearChordDiagram // D.degree = n} :=
  Equiv.ofBijective (fun D => ⟨toLinear D, degree_toLinear D⟩) ⟨fun D E h => by
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    obtain ⟨w', rfl⟩ := ChordDiagram.mk_surjective E
    obtain ⟨D, hD, -⟩ := exists_drawsLinear w (Fintype.card_fin n)
    obtain ⟨E, hE, -⟩ := exists_drawsLinear w' (Fintype.card_fin n)
    have h' := congrArg Subtype.val h
    simp only [toLinear_mk hD, toLinear_mk hE] at h'
    exact ChordDiagram.mk_eq_mk.2 (hD.equivalent (h' ▸ hE)), fun D => by
    obtain ⟨σ, rfl⟩ := (pairingEquiv n).surjective D
    obtain ⟨f, hf, h⟩ := exists_namesChords_fin σ
    exact ⟨.mk ⟨fun _ => List.ofFn f, fun a => by simpa [Fintype.sum_sum_type] using h a⟩,
      Subtype.ext (toLinear_mk (drawsLinear_ofFn_iff.2 hf))⟩⟩

/-- Stacking diagrams on an interval is concatenation: the diagram below comes first. -/
theorem toLinear_stack {i j : ℕ} (D : ChordDiagram Skeleton.interval i)
    (D' : ChordDiagram Skeleton.interval j) :
    toLinear (D.stack D') = toLinear D' * toLinear D := by
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨w', rfl⟩ := ChordDiagram.mk_surjective D'
  obtain ⟨D, hD, -⟩ := exists_drawsLinear w (Fintype.card_fin i)
  obtain ⟨D', hD', -⟩ := exists_drawsLinear w' (Fintype.card_fin j)
  rw [toLinear_mk hD, toLinear_mk hD', ChordDiagram.stack_mk]
  refine toLinear_diagram ((hD'.map Sum.inr_injective).append (hD.map Sum.inl_injective) ?_) _
  simp [List.disjoint_left]

/-- **The diagram without chords** on an interval is the empty linear chord diagram. -/
theorem toLinear_empty : toLinear (ChordDiagram.empty Skeleton.interval) = .empty :=
  toLinear_mk ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

end Published3.Links.LineWords
