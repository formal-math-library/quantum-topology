/-
The circle maps along the edges of the cube of a planar code and Khovanov's edge matrix in
their terms.
-/
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# Even edge maps through maps of circles

Along an edge of the cube of a planar code the circles of one end map onto those of the other
with one pair identified: forwards for a merge, backwards for a split.  In terms of this map the
matrix `KhovanovB.edgeIncidence` keeps the labels of the circles outside the pair and applies the
structure constants to the pair.  These are the forms in which the even edge maps are compared
with the odd ones.
-/

namespace KhovanovOdd

open Diagram KhovanovB Function

variable {D : PD}

/-- Two states in which exactly the circles through `P` and `Q` of the first are joined give a
map of circles identifying exactly this pair. -/
theorem exists_circleMap (s t : D.State) (P Q : D.Edge)
    (h : ∀ u v : D.Edge, D.circleOf t u = D.circleOf t v ↔ D.circleOf s u = D.circleOf s v ∨
      ((D.circleOf s u = D.circleOf s P ∨ D.circleOf s u = D.circleOf s Q) ∧
        (D.circleOf s v = D.circleOf s P ∨ D.circleOf s v = D.circleOf s Q))) :
    ∃ f : D.Circle s → D.Circle t, (∀ e, f (D.circleOf s e) = D.circleOf t e) ∧ Surjective f ∧
      f (D.circleOf s P) = f (D.circleOf s Q) ∧
      ∀ z z', f z = f z' → z = z' ∨ (z = D.circleOf s P ∨ z = D.circleOf s Q) ∧
        (z' = D.circleOf s P ∨ z' = D.circleOf s Q) := by
  choose r hr using D.circleOf_surjective s
  have key : ∀ e, D.circleOf t (r (D.circleOf s e)) = D.circleOf t e := fun e =>
    (h _ _).2 (Or.inl (hr _))
  refine ⟨fun z => D.circleOf t (r z), key, fun z' => ?_, ?_, fun z z' e => ?_⟩
  · obtain ⟨u, rfl⟩ := D.circleOf_surjective t z'
    exact ⟨D.circleOf s u, key u⟩
  · show D.circleOf t (r _) = D.circleOf t (r _)
    rw [key, key]
    exact (h P Q).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  · simpa only [hr] using (h _ _).1 e

/-- Along an edge that merges, the circles of the first state map onto those of the second,
identifying the two circles through the crossing. -/
theorem exists_circleMap_merge (hD : D.IsPlanar) {s : D.State} {c : D.Crossing}
    (hs : s c = false) (hne : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) :
    D.dartCircle (update s c true) (c, 0) = D.dartCircle (update s c true) (c, 2) ∧
    ∃ f : D.Circle s → D.Circle (update s c true),
      (∀ e, f (D.circleOf s e) = D.circleOf (update s c true) e) ∧ Surjective f ∧
      f (D.dartCircle s (c, 0)) = f (D.dartCircle s (c, 2)) ∧
      ∀ z z', f z = f z' → z = z' ∨
        (z = D.dartCircle s (c, 0) ∨ z = D.dartCircle s (c, 2)) ∧
        (z' = D.dartCircle s (c, 0) ∨ z' = D.dartCircle s (c, 2)) := by
  rcases hD.circleOf_merge_or_split s c hs with ⟨-, h2, h3⟩ | ⟨h1, -, -⟩
  · exact ⟨h2, exists_circleMap s _ _ _ h3⟩
  · exact absurd h1 hne

/-- Along an edge that splits, the circles of the second state map onto those of the first,
identifying the two circles through the crossing. -/
theorem exists_circleMap_split (hD : D.IsPlanar) {s : D.State} {c : D.Crossing}
    (hs : s c = false) (heq : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) :
    D.dartCircle (update s c true) (c, 0) ≠ D.dartCircle (update s c true) (c, 2) ∧
    ∃ g : D.Circle (update s c true) → D.Circle s,
      (∀ e, g (D.circleOf (update s c true) e) = D.circleOf s e) ∧ Surjective g ∧
      g (D.dartCircle (update s c true) (c, 0)) = g (D.dartCircle (update s c true) (c, 2)) ∧
      ∀ z z', g z = g z' → z = z' ∨
        (z = D.dartCircle (update s c true) (c, 0) ∨
          z = D.dartCircle (update s c true) (c, 2)) ∧
        (z' = D.dartCircle (update s c true) (c, 0) ∨
          z' = D.dartCircle (update s c true) (c, 2)) := by
  rcases hD.circleOf_merge_or_split s c hs with ⟨h1, -, -⟩ | ⟨-, h2, h3⟩
  · exact absurd heq h1
  · exact ⟨h2, exists_circleMap _ s _ _ h3⟩

/-- Khovanov's edge matrix along a merge, in terms of the map of circles. -/
theorem edgeIncidence_of_merge (m Δ : Bool → Bool → Bool → ℤ) {s : D.State} {c : D.Crossing}
    (hs : s c = false) (hne : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2))
    (heq : D.dartCircle (update s c true) (c, 0) = D.dartCircle (update s c true) (c, 2))
    {f : D.Circle s → D.Circle (update s c true)}
    (hf : ∀ e, f (D.circleOf s e) = D.circleOf (update s c true) e)
    (l : D.Circle s → Bool) (l' : D.Circle (update s c true) → Bool)
    [Decidable (∀ z, z ≠ D.dartCircle s (c, 0) → z ≠ D.dartCircle s (c, 2) → l' (f z) = l z)] :
    edgeIncidence m Δ D c ⟨s, l⟩ ⟨update s c true, l'⟩ =
      if ∀ z, z ≠ D.dartCircle s (c, 0) → z ≠ D.dartCircle s (c, 2) → l' (f z) = l z then
        m (l (D.dartCircle s (c, 0))) (l (D.dartCircle s (c, 2)))
          (l' (f (D.dartCircle s (c, 0))))
      else 0 := by
  have hd : ∀ d, f (D.dartCircle s d) = D.dartCircle (update s c true) d := fun d =>
    hf (D.edgeOf d)
  have hl : ∀ k, f (D.loopCircle s k) = D.loopCircle (update s c true) k := fun k =>
    hf (Sum.inr k)
  unfold edgeIncidence
  simp only
  by_cases hc : ∀ z, z ≠ D.dartCircle s (c, 0) → z ≠ D.dartCircle s (c, 2) → l' (f z) = l z
  · rw [if_pos hc, if_pos, if_pos ⟨hne, heq⟩, hd]
    exact ⟨hs, trivial, fun d h1 h2 => by rw [← hd]; exact hc _ h1 h2,
      fun k => by
        rw [← hl]
        exact hc _ (D.dartCircle_ne_loopCircle s _ k).symm (D.dartCircle_ne_loopCircle s _ k).symm⟩
  · rw [if_neg hc, if_neg]
    rintro ⟨-, -, h1, h2⟩
    refine hc fun z e1 e2 => ?_
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s z with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · rw [hd]; exact h1 d e1 e2
    · rw [hl]; exact h2 k

/-- Khovanov's edge matrix along a split, in terms of the map of circles. -/
theorem edgeIncidence_of_split (m Δ : Bool → Bool → Bool → ℤ) {s : D.State} {c : D.Crossing}
    (hs : s c = false) (heq : D.dartCircle s (c, 0) = D.dartCircle s (c, 2))
    (hne : D.dartCircle (update s c true) (c, 0) ≠ D.dartCircle (update s c true) (c, 2))
    {g : D.Circle (update s c true) → D.Circle s}
    (hg : ∀ e, g (D.circleOf (update s c true) e) = D.circleOf s e)
    (hgp : ∀ z z', g z = g z' → z = z' ∨
      (z = D.dartCircle (update s c true) (c, 0) ∨ z = D.dartCircle (update s c true) (c, 2)) ∧
      (z' = D.dartCircle (update s c true) (c, 0) ∨ z' = D.dartCircle (update s c true) (c, 2)))
    (l : D.Circle s → Bool) (l' : D.Circle (update s c true) → Bool)
    [Decidable (∀ z, z ≠ D.dartCircle (update s c true) (c, 0) →
      z ≠ D.dartCircle (update s c true) (c, 2) → l' z = l (g z))] :
    edgeIncidence m Δ D c ⟨s, l⟩ ⟨update s c true, l'⟩ =
      if ∀ z, z ≠ D.dartCircle (update s c true) (c, 0) →
          z ≠ D.dartCircle (update s c true) (c, 2) → l' z = l (g z) then
        Δ (l (g (D.dartCircle (update s c true) (c, 0))))
          (l' (D.dartCircle (update s c true) (c, 0))) (l' (D.dartCircle (update s c true) (c, 2)))
      else 0 := by
  have hd : ∀ d, g (D.dartCircle (update s c true) d) = D.dartCircle s d := fun d =>
    hg (D.edgeOf d)
  have hl : ∀ k, g (D.loopCircle (update s c true) k) = D.loopCircle s k := fun k =>
    hg (Sum.inr k)
  have hiff : ∀ d, (D.dartCircle s d ≠ D.dartCircle s (c, 0)) ↔
      D.dartCircle (update s c true) d ≠ D.dartCircle (update s c true) (c, 0) ∧
      D.dartCircle (update s c true) d ≠ D.dartCircle (update s c true) (c, 2) := by
    intro d
    constructor
    · intro h
      refine ⟨fun e => h ?_, fun e => h ?_⟩
      · rw [← hd d, e, hd]
      · rw [← hd d, e, hd, ← heq]
    · rintro ⟨h1, h2⟩ e
      rw [← hd d, ← hd (c, 0)] at e
      rcases hgp _ _ e with e' | ⟨e' | e', -⟩
      · exact h1 e'
      · exact h1 e'
      · exact h2 e'
  unfold edgeIncidence
  simp only
  by_cases hc : ∀ z, z ≠ D.dartCircle (update s c true) (c, 0) →
      z ≠ D.dartCircle (update s c true) (c, 2) → l' z = l (g z)
  · rw [if_pos hc, if_pos, if_neg (fun h => h.1 heq), if_pos ⟨heq, hne⟩, hd]
    exact ⟨hs, trivial, fun d h1 _ => by
        rw [← hd]; exact hc _ ((hiff d).1 h1).1 ((hiff d).1 h1).2,
      fun k => by
        rw [← hl]
        exact hc _ (D.dartCircle_ne_loopCircle _ _ k).symm (D.dartCircle_ne_loopCircle _ _ k).symm⟩
  · rw [if_neg hc, if_neg]
    rintro ⟨-, -, h1, h2⟩
    refine hc fun z e1 e2 => ?_
    rcases D.exists_eq_dartCircle_or_eq_loopCircle _ z with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · rw [hd]
      exact h1 d ((hiff d).2 ⟨e1, e2⟩) (heq ▸ (hiff d).2 ⟨e1, e2⟩)
    · rw [hl]; exact h2 k

end KhovanovOdd
