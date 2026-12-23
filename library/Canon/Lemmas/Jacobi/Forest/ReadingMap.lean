import Canon.Lemmas.Jacobi.Forest.Reading
import Canon.Lemmas.Jacobi.Unfuse

/-!
# Readings of a graph along a map of half-edges

The Lie word seen through a half-edge of a uni-trivalent graph is read by walking away from the
half-edge. This file compares the readings of two graphs related by a map of half-edges that
commutes with the pairings.

* `Jacobi.Diagram.Sees`: a leg is met by the reading through a half-edge.
* `Jacobi.Diagram.IsReadingMap`: a map of half-edges that commutes with the pairings, sends the
  three half-edges of a trivalent vertex to those of a trivalent vertex, keeping their cyclic
  order, and sends legs to legs. Such a map carries readings to readings: the words, the legs
  met and the absence of cycles correspond. Turning the half-edges at the vertices and
  restricting a graph to a union of components are instances.
* The graph `G.unfuse hpv`, in which the trivalent vertex `v` at the end of the edge of a leg `p`
  has been removed, is read like `G` through every half-edge from which `p` is not met
  (`Jacobi.Diagram.word_unfuse`).
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L V' L' : Type*}

/-! ### The legs met by a reading -/

/-- The leg `l` is met by the reading through the half-edge `x`: a walk that starts with `x`
and never turns back ends with the edge of `l`. -/
def Sees (D : Diagram V L) (x : HalfEdge V L) (l : L) : Prop :=
  ∃ z, Relation.ReflTransGen D.Step x z ∧ D.pair z = Sum.inr l

/-- A leg is met by the reading through a half-edge whose edge ends at this leg. -/
theorem sees_of_pair_eq_inr {D : Diagram V L} {x : HalfEdge V L} {l : L}
    (h : D.pair x = Sum.inr l) : D.Sees x l :=
  ⟨x, Relation.ReflTransGen.refl, h⟩

/-- A leg met by the reading through a half-edge `y` is met through every half-edge from which a
step leads to `y`. -/
theorem Sees.of_step {D : Diagram V L} {x y : HalfEdge V L} {l : L} (h : D.Step x y)
    (hy : D.Sees y l) : D.Sees x l := by
  obtain ⟨z, hz, hz'⟩ := hy
  exact ⟨z, Relation.ReflTransGen.head h hz, hz'⟩

/-- The steps that leave a half-edge whose edge ends in slot `i` of a trivalent vertex lead to
the two other slots of the vertex. -/
theorem step_iff_of_pair_eq_inl {D : Diagram V L} {x y : HalfEdge V L} {v : V} {i : Fin 3}
    (h : D.pair x = Sum.inl (v, i)) :
    D.Step x y ↔ y = Sum.inl (v, i + 1) ∨ y = Sum.inl (v, i + 2) := by
  constructor
  · exact fun hs => hs.eq_or_eq h
  · rintro (rfl | rfl)
    · exact step_add_one h
    · exact step_add_two h

/-- Through a half-edge whose edge ends at a leg, only this leg is met. -/
theorem sees_iff_of_pair_eq_inr {D : Diagram V L} {x : HalfEdge V L} {l l' : L}
    (h : D.pair x = Sum.inr l') : D.Sees x l ↔ l = l' := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    rcases Relation.ReflTransGen.cases_head hz with rfl | ⟨y, hxy, -⟩
    · exact (Sum.inr_injective (hz'.symm.trans h))
    · exact absurd hxy (not_step_of_pair_eq_inr h)
  · rintro rfl
    exact sees_of_pair_eq_inr h

/-- Through a half-edge whose edge ends in slot `i` of a trivalent vertex, the legs met are
those met through the two other slots of the vertex. -/
theorem sees_iff_of_pair_eq_inl {D : Diagram V L} {x : HalfEdge V L} {v : V} {i : Fin 3} {l : L}
    (h : D.pair x = Sum.inl (v, i)) :
    D.Sees x l ↔ D.Sees (Sum.inl (v, i + 1)) l ∨ D.Sees (Sum.inl (v, i + 2)) l := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    rcases Relation.ReflTransGen.cases_head hz with rfl | ⟨y, hxy, hyz⟩
    · rw [h] at hz'
      exact absurd hz' Sum.inl_ne_inr
    · rcases (step_iff_of_pair_eq_inl h).mp hxy with rfl | rfl
      · exact Or.inl ⟨z, hyz, hz'⟩
      · exact Or.inr ⟨z, hyz, hz'⟩
  · rintro (h' | h')
    · exact h'.of_step (step_add_one h)
    · exact h'.of_step (step_add_two h)

/-- In a graph without cycles, a leg is not met by the reading through a half-edge that stands
at the far end of its edge beside the half-edge of that edge. -/
theorem not_sees_of_pair_eq {D : Diagram V L} (hD : ¬ D.HasCycle) {x : HalfEdge V L} {l : L}
    (h : D.pair (Sum.inr l) = x) {y : HalfEdge V L} (hy : vertexOf y = vertexOf x)
    (hne : y ≠ x) : ¬ D.Sees y l := by
  rintro ⟨z, hz, hz'⟩
  have hzx : z = x := by rw [← h, ← hz', D.pair_pair]
  subst hzx
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hz with e | ht
  · exact hne e.symm
  · exact vertexOf_ne_of_transGen_step hD ht hy.symm

/-! ### Maps of half-edges that carry readings to readings -/

/-- A map `e` of the half-edges of a graph `G'` to those of a graph `G` along which the readings
of `G'` are readings of `G`: it commutes with the pairings, it sends the three half-edges of
each trivalent vertex to those of a trivalent vertex, keeping their cyclic order, and it sends
the half-edge of a leg `l` to that of the leg `g l`. -/
structure IsReadingMap (G' : Diagram V' L') (G : Diagram V L)
    (e : HalfEdge V' L' → HalfEdge V L) (g : L' → L) : Prop where
  pair : ∀ y, e (G'.pair y) = G.pair (e y)
  inl : ∀ u : V', ∃ (w : V) (r : Fin 3), ∀ i, e (Sum.inl (u, i)) = Sum.inl (w, i + r)
  inr : ∀ l, e (Sum.inr l) = Sum.inr (g l)

namespace IsReadingMap

variable {G' : Diagram V' L'} {G : Diagram V L} {e : HalfEdge V' L' → HalfEdge V L} {g : L' → L}

/-- A reading map sends a half-edge whose edge ends at a leg `l` to a half-edge whose edge ends at
the leg `g l`. -/
theorem pair_of_inr (h : IsReadingMap G' G e g) {y : HalfEdge V' L'} {l : L'}
    (hy : G'.pair y = Sum.inr l) : G.pair (e y) = Sum.inr (g l) := by
  rw [← h.pair, hy, h.inr]

/-- A reading map carries steps to steps. -/
theorem step (h : IsReadingMap G' G e g) {x y : HalfEdge V' L'} (hxy : G'.Step x y) :
    G.Step (e x) (e y) := by
  rcases hp : G'.pair x with ⟨u, i⟩ | l
  · obtain ⟨w, r, hw⟩ := h.inl u
    have hp' : G.pair (e x) = Sum.inl (w, i + r) := by rw [← h.pair, hp, hw]
    rcases (step_iff_of_pair_eq_inl hp).mp hxy with rfl | rfl
    · rw [hw, add_right_comm]
      exact step_add_one hp'
    · rw [hw, add_right_comm]
      exact step_add_two hp'
  · exact absurd hxy (not_step_of_pair_eq_inr hp)

/-- A reading map carries cycles to cycles. -/
theorem hasCycle (h : IsReadingMap G' G e g) (hG' : G'.HasCycle) : G.HasCycle := by
  obtain ⟨x, hx⟩ := hG'
  exact ⟨e x, Relation.TransGen.lift e (fun _ _ hab => h.step hab) _ _ hx⟩

/-- A reading map carries the word read to any depth to the word read to the same depth. -/
theorem lieWord (h : IsReadingMap G' G e g) (R : Type*) [CommRing R] {X : Type*} (c : L → X)
    (n : ℕ) (y : HalfEdge V' L') :
    G.lieWord R c n (e y) = G'.lieWord R (c ∘ g) n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rcases hp : G'.pair y with ⟨u, i⟩ | l
    · obtain ⟨w, r, hw⟩ := h.inl u
      have hp' : G.pair (e y) = Sum.inl (w, i + r) := by rw [← h.pair, hp, hw]
      rw [lieWord_succ_of_inl G c n hp', lieWord_succ_of_inl G' _ n hp, ← ih, ← ih, hw, hw,
        add_right_comm i 2 r, add_right_comm i 1 r]
    · rw [lieWord_succ_of_inr G c n (h.pair_of_inr hp), lieWord_succ_of_inr G' _ n hp]
      rfl

/-- A reading is complete to a given depth exactly when its image is. -/
theorem reads (h : IsReadingMap G' G e g) (n : ℕ) (y : HalfEdge V' L') :
    G.Reads n (e y) ↔ G'.Reads n y := by
  induction n generalizing y with
  | zero => exact Iff.rfl
  | succ n ih =>
    rcases hp : G'.pair y with ⟨u, i⟩ | l
    · obtain ⟨w, r, hw⟩ := h.inl u
      have hp' : G.pair (e y) = Sum.inl (w, i + r) := by rw [← h.pair, hp, hw]
      rw [reads_succ_iff_of_inl n hp', reads_succ_iff_of_inl n hp, ← ih, ← ih, hw, hw,
        add_right_comm i 2 r, add_right_comm i 1 r]
    · exact ⟨fun _ => reads_succ_of_inr n hp, fun _ => reads_succ_of_inr n (h.pair_of_inr hp)⟩

/-- The legs met through the image of a half-edge are the images of the legs met through the
half-edge. -/
theorem sees_iff (h : IsReadingMap G' G e g) (y : HalfEdge V' L') (l : L) :
    G.Sees (e y) l ↔ ∃ l', g l' = l ∧ G'.Sees y l' := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    have key : ∀ a, Relation.ReflTransGen G.Step a z →
        ∀ y, a = e y → ∃ l', g l' = l ∧ G'.Sees y l' := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro y hy
        rcases hp : G'.pair y with ⟨u, i⟩ | l'
        · obtain ⟨w, r, hw⟩ := h.inl u
          rw [hy, ← h.pair, hp, hw] at hz'
          exact absurd hz' Sum.inl_ne_inr
        · rw [hy, h.pair_of_inr hp] at hz'
          exact ⟨l', Sum.inr_injective hz', sees_of_pair_eq_inr hp⟩
      | head hab _ ih =>
        intro y hy
        subst hy
        rcases hp : G'.pair y with ⟨u, i⟩ | l'
        · obtain ⟨w, r, hw⟩ := h.inl u
          have hp' : G.pair (e y) = Sum.inl (w, i + r) := by rw [← h.pair, hp, hw]
          rcases (step_iff_of_pair_eq_inl hp').mp hab with rfl | rfl
          · obtain ⟨l', hl', hs⟩ := ih (Sum.inl (u, i + 1)) (by rw [hw, add_right_comm])
            exact ⟨l', hl', hs.of_step (step_add_one hp)⟩
          · obtain ⟨l', hl', hs⟩ := ih (Sum.inl (u, i + 2)) (by rw [hw, add_right_comm])
            exact ⟨l', hl', hs.of_step (step_add_two hp)⟩
        · exact absurd hab (not_step_of_pair_eq_inr (h.pair_of_inr hp))
    exact key _ hz y rfl
  · rintro ⟨l', rfl, z, hz, hz'⟩
    exact ⟨e z, Relation.ReflTransGen.lift e (fun _ _ hab => h.step hab) _ _ hz,
      h.pair_of_inr hz'⟩

section Finite

variable [Fintype V] [Fintype L] [Fintype V'] [Fintype L']

/-- A reading map between graphs without cycles carries the word seen through a half-edge to
the word seen through its image. -/
theorem word (h : IsReadingMap G' G e g) (hG : ¬ G.HasCycle) (R : Type*) [CommRing R]
    {X : Type*} (c : L → X) (y : HalfEdge V' L') :
    G.word R c (e y) = G'.word R (c ∘ g) y := by
  have hG' : ¬ G'.HasCycle := fun hc => hG (h.hasCycle hc)
  have h1 : G'.Reads (Fintype.card (HalfEdge V L)) y := (h.reads _ y).mp (reads_card hG (e y))
  rw [Diagram.word, h.lieWord R c _ y]
  exact lieWord_eq_word hG' _ h1

end Finite

end IsReadingMap

/-! ### Removing the trivalent vertex at the end of the edge of a leg -/

section Unfuse

variable [DecidableEq V] [DecidableEq L] {G : Diagram V L} {p : L} {v : V}
  (hpv : G.pair (Sum.inr p) = Sum.inl (v, 0))

include hpv

/-- The inclusion of the half-edges of the graph without the vertex `v` into those of the graph
commutes with the pairings. -/
theorem pair_unfuseEmb (y : HalfEdge {u : V // u ≠ v} (Option L)) :
    G.pair (unfuseEmb v p y) = unfuseEmb v p ((G.unfuse hpv).pair y) :=
  (G.unfuseEmb_unfuse_pair hpv y).symm

omit [DecidableEq V] [DecidableEq L] in
/-- The leg `p` is met through every half-edge whose edge ends in slot `1` or `2` of the vertex
at the end of the edge of `p`. -/
theorem sees_of_pair_eq_slot {x : HalfEdge V L} {i : Fin 3} (hi : i ≠ 0)
    (hx : G.pair x = Sum.inl (v, i)) : G.Sees x p := by
  have h0 : G.pair (Sum.inl (v, 0)) = Sum.inr p := (G.pair_eq_iff.mp hpv).symm
  rcases slot_eq_add_one_or_add_two (Ne.symm hi) with e | e
  · exact (sees_of_pair_eq_inr (e ▸ h0)).of_step (step_add_one hx)
  · exact (sees_of_pair_eq_inr (e ▸ h0)).of_step (step_add_two hx)

/-- The steps of the graph without the vertex `v` are steps of the graph. -/
theorem step_unfuseEmb {x y : HalfEdge {u : V // u ≠ v} (Option L)}
    (hxy : (G.unfuse hpv).Step x y) : G.Step (unfuseEmb v p x) (unfuseEmb v p y) := by
  rcases hp : (G.unfuse hpv).pair x with ⟨u, i⟩ | l
  · have hp' : G.pair (unfuseEmb v p x) = Sum.inl (u.1, i) := by
      rw [pair_unfuseEmb hpv, hp]
      rfl
    rcases (step_iff_of_pair_eq_inl hp).mp hxy with rfl | rfl
    · exact step_add_one hp'
    · exact step_add_two hp'
  · exact absurd hxy (not_step_of_pair_eq_inr hp)

/-- Removing a trivalent vertex creates no cycle. -/
theorem hasCycle_of_unfuse (h : (G.unfuse hpv).HasCycle) : G.HasCycle := by
  obtain ⟨x, hx⟩ := h
  exact ⟨unfuseEmb v p x,
    Relation.TransGen.lift (unfuseEmb v p) (fun _ _ hab => step_unfuseEmb hpv hab) _ _ hx⟩

/-- The graph without the vertex `v` is read like the graph through every half-edge from which
the leg `p` is not met: the words read to any depth agree, and the readings are complete
together. -/
theorem lieWord_unfuse (R : Type*) [CommRing R] {X : Type*} (c : L → X) (c' : Option L → X)
    (hc : ∀ l, c' (some l) = c l) (n : ℕ) (y : HalfEdge {u : V // u ≠ v} (Option L))
    (hy : ¬ G.Sees (unfuseEmb v p y) p) :
    (G.unfuse hpv).lieWord R c' n y = G.lieWord R c n (unfuseEmb v p y) ∧
      ((G.unfuse hpv).Reads n y ↔ G.Reads n (unfuseEmb v p y)) := by
  induction n generalizing y with
  | zero => exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    have hpair := pair_unfuseEmb hpv y
    rcases hp : (G.unfuse hpv).pair y with ⟨u, i⟩ | _ | l
    · rw [hp] at hpair
      have hp' : G.pair (unfuseEmb v p y) = Sum.inl (u.1, i) := hpair
      have h1 : ¬ G.Sees (unfuseEmb v p (Sum.inl (u, i + 1))) p := fun hs =>
        hy ((sees_iff_of_pair_eq_inl hp').mpr (Or.inl hs))
      have h2 : ¬ G.Sees (unfuseEmb v p (Sum.inl (u, i + 2))) p := fun hs =>
        hy ((sees_iff_of_pair_eq_inl hp').mpr (Or.inr hs))
      refine ⟨?_, ?_⟩
      · rw [lieWord_succ_of_inl _ c' n hp, lieWord_succ_of_inl G c n hp', (ih _ h1).1,
          (ih _ h2).1]
        rfl
      · rw [reads_succ_iff_of_inl n hp, reads_succ_iff_of_inl n hp', (ih _ h1).2, (ih _ h2).2]
        rfl
    · rw [hp] at hpair
      exact absurd (sees_of_pair_eq_slot hpv (i := 1) (by decide) hpair) hy
    · rw [hp] at hpair
      by_cases hl : l = p
      · subst hl
        have hpair' : G.pair (unfuseEmb v l y) = Sum.inl (v, 2) := by
          rw [hpair]
          simp [unfuseEmb]
        exact absurd (sees_of_pair_eq_slot hpv (i := 2) (by decide) hpair') hy
      · have hp' : G.pair (unfuseEmb v p y) = Sum.inr l := by
          rw [hpair]
          simp [unfuseEmb, hl]
        refine ⟨?_, ?_⟩
        · rw [lieWord_succ_of_inr _ c' n hp, lieWord_succ_of_inr G c n hp', hc]
        · exact ⟨fun _ => reads_succ_of_inr n hp', fun _ => reads_succ_of_inr n hp⟩

/-- The legs met in the graph without the vertex `v`, through a half-edge from which the leg
`p` is not met in the graph, are the legs met in the graph. -/
theorem sees_unfuse_iff (y : HalfEdge {u : V // u ≠ v} (Option L))
    (hy : ¬ G.Sees (unfuseEmb v p y) p) (l' : Option L) :
    (G.unfuse hpv).Sees y l' ↔ ∃ l, l' = some l ∧ G.Sees (unfuseEmb v p y) l := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    have key : ∀ a, Relation.ReflTransGen (G.unfuse hpv).Step a z →
        ¬ G.Sees (unfuseEmb v p a) p → ∃ l, l' = some l ∧ G.Sees (unfuseEmb v p a) l := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hz0
        have hpair := pair_unfuseEmb hpv z
        rw [hz'] at hpair
        rcases l' with _ | l
        · exact absurd (sees_of_pair_eq_slot hpv (i := 1) (by decide) hpair) hz0
        · by_cases hl : l = p
          · subst hl
            have hpair' : G.pair (unfuseEmb v l z) = Sum.inl (v, 2) := by
              rw [hpair]
              simp [unfuseEmb]
            exact absurd (sees_of_pair_eq_slot hpv (i := 2) (by decide) hpair') hz0
          · have hp' : G.pair (unfuseEmb v p z) = Sum.inr l := by
              rw [hpair]
              simp [unfuseEmb, hl]
            exact ⟨l, rfl, sees_of_pair_eq_inr hp'⟩
      | head hab _ ih =>
        intro ha0
        have hstep := step_unfuseEmb hpv hab
        obtain ⟨l, hl, hs⟩ := ih fun hs => ha0 (hs.of_step hstep)
        exact ⟨l, hl, hs.of_step hstep⟩
    exact key y hz hy
  · rintro ⟨l, rfl, z, hz, hz'⟩
    have key : ∀ a, Relation.ReflTransGen G.Step a z →
        ∀ b, a = unfuseEmb v p b → ¬ G.Sees a p → (G.unfuse hpv).Sees b (some l) := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro b hb hb0
        subst hb
        have hpair := pair_unfuseEmb hpv b
        rw [hz'] at hpair
        rcases hp : (G.unfuse hpv).pair b with ⟨u, i⟩ | _ | m
        · rw [hp] at hpair
          exact absurd hpair Sum.inr_ne_inl
        · rw [hp] at hpair
          exact absurd hpair Sum.inr_ne_inl
        · rw [hp] at hpair
          by_cases hm : m = p
          · subst hm
            simp [unfuseEmb] at hpair
          · have hml : m = l := by
              simp only [unfuseEmb, hm, if_false] at hpair
              exact (Sum.inr_injective hpair).symm
            subst hml
            exact sees_of_pair_eq_inr hp
      | head hab _ ih =>
        intro b hb hb0
        subst hb
        have hpair := pair_unfuseEmb hpv b
        rcases hp : (G.unfuse hpv).pair b with ⟨u, i⟩ | _ | m
        · rw [hp] at hpair
          have hp' : G.pair (unfuseEmb v p b) = Sum.inl (u.1, i) := hpair
          rcases (step_iff_of_pair_eq_inl hp').mp hab with rfl | rfl
          · exact (ih (Sum.inl (u, i + 1)) rfl fun hs =>
              hb0 ((sees_iff_of_pair_eq_inl hp').mpr (Or.inl hs))).of_step (step_add_one hp)
          · exact (ih (Sum.inl (u, i + 2)) rfl fun hs =>
              hb0 ((sees_iff_of_pair_eq_inl hp').mpr (Or.inr hs))).of_step (step_add_two hp)
        · rw [hp] at hpair
          exact absurd (sees_of_pair_eq_slot hpv (i := 1) (by decide) hpair) hb0
        · rw [hp] at hpair
          by_cases hm : m = p
          · subst hm
            have hpair' : G.pair (unfuseEmb v m b) = Sum.inl (v, 2) := by
              rw [hpair]
              simp [unfuseEmb]
            exact absurd (sees_of_pair_eq_slot hpv (i := 2) (by decide) hpair') hb0
          · have hp' : G.pair (unfuseEmb v p b) = Sum.inr m := by
              rw [hpair]
              simp [unfuseEmb, hm]
            exact absurd hab (not_step_of_pair_eq_inr hp')
    exact key _ hz y rfl hy

section Finite

variable [Fintype V] [Fintype L]

/-- In a graph without cycles, the word seen in the graph without the vertex `v` through a
half-edge from which the leg `p` is not met is the word seen in the graph. -/
theorem word_unfuse (hG : ¬ G.HasCycle) (R : Type*) [CommRing R] {X : Type*} (c : L → X)
    (c' : Option L → X) (hc : ∀ l, c' (some l) = c l)
    (y : HalfEdge {u : V // u ≠ v} (Option L)) (hy : ¬ G.Sees (unfuseEmb v p y) p) :
    (G.unfuse hpv).word R c' y = G.word R c (unfuseEmb v p y) := by
  have hG' : ¬ (G.unfuse hpv).HasCycle := fun h => hG (hasCycle_of_unfuse hpv h)
  have h := lieWord_unfuse hpv R c c' hc (Fintype.card (HalfEdge {u : V // u ≠ v} (Option L)))
    y hy
  rw [Diagram.word, h.1]
  exact lieWord_eq_word hG c (h.2.mp (reads_card hG' y))

end Finite

end Unfuse

end Diagram

end Jacobi

end
