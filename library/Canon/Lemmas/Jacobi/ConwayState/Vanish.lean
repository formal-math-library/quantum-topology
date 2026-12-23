import Canon.Lemmas.Jacobi.ConwayState.Check

/-!
# The state sum vanishes at a vertex away from the Wilson loop

If a closed diagram has a trivalent vertex none of whose three edges ends in a leg, its state sum
`Jacobi.TangleDiagram.conwayState` is zero. There are three cases: the vertex carries a loop; two
of its edges end at one vertex; its three edges end at three different vertices. In each of them
the states are grouped by their values away from the vertices in question, and in every group
the signs of the states with one boundary circle cancel, by the finite checks of
`Canon.Lemmas.Jacobi.ConwayState.Check`.
-/

namespace Jacobi

namespace TangleDiagram

open Equiv ConwayCheck

variable (D : TangleDiagram Unit) {m : ℕ}

/-- The state sum vanishes if, for the slots of `m ≥ 1` chosen vertices, the signs of the states
`t` with `flipRot t * R` one cycle cancel for every permutation `R` of these slots that has the
values of the boundary walks in the states that are `true` at the chosen vertices. -/
theorem conwayState_eq_zero_of_local [NeZero m] (vert : Fin m ↪ D.V) (off : Fin m → Fin 3)
    (pins : List ((Fin m × Fin 3) × (Fin m × Fin 3)))
    (hfin : ∀ R : Perm (Fin m × Fin 3), (∀ p ∈ pins, R p.1 = p.2) →
      ∑ t : Fin m → Bool, (if ∀ x y, (flipRot t * R).SameCycle x y then flipSign t else 0) = 0)
    (hpins : ∀ s : D.V → Bool, (∀ u, s (vert u) = true) → ∀ p ∈ pins,
      D.ribbonFace s (D.slotEmb vert off p.1) = D.slotEmb vert off p.2) :
    D.conwayState = 0 := by
  have h := D.sum_stateSumOf_eq_zero_of_local (J := Unit) vert off pins (fun _ => 1)
    (fun _ t => flipRot t) (fun _ => D.graph.pair) D.graph.pair
    (fun _ s t => by rw [D.ribbonRot_extend vert off s t, mul_assoc])
    (fun R hR => by simpa using hfin R hR) hpins
  simpa [conwayState_eq_stateSumOf] using h

/-- A computation with positions at a trivalent vertex: `i + (j - i + 1) = j + 1`. -/
private theorem add_add_sub_cancel_one (i j : Fin 3) : i + (j - i + 1) = j + 1 := by
  revert i j
  decide

/-- Three steps around a trivalent vertex lead back: `i + 2 + 1 = i`. -/
private theorem add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by
  revert i
  decide

/-- The state sum of a closed diagram with a loop at a trivalent vertex is zero. -/
theorem conwayState_eq_zero_of_loop (v : D.V) (i j : Fin 3)
    (h : D.graph.pair (Sum.inl (v, i)) = Sum.inl (v, j)) : D.conwayState = 0 := by
  have hij : j ≠ i := fun hji => D.graph.pair_ne _ (by rw [h, hji])
  have ha : j - i ≠ 0 := sub_ne_zero.mpr hij
  refine D.conwayState_eq_zero_of_local ⟨fun _ : Fin 1 => v, fun a b _ => Subsingleton.elim a b⟩
    (fun _ => i) [((0, 0), (0, j - i + 1)), ((0, j - i), (0, 1))] ?_ ?_
  · intro R hR
    exact sum_flip_loop (j - i) ha R (hR ((0, 0), (0, j - i + 1)) (by simp))
      (hR ((0, j - i), (0, 1)) (by simp))
  · intro s hs p hp
    have hsv : s v = true := hs 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change D.ribbonFace s (Sum.inl (v, i + 0)) = Sum.inl (v, i + (j - i + 1))
      rw [add_zero, D.ribbonFace_apply_of_pair s h hsv, add_add_sub_cancel_one]
    · change D.ribbonFace s (Sum.inl (v, i + (j - i))) = Sum.inl (v, i + 1)
      have h' : D.graph.pair (Sum.inl (v, i + (j - i))) = Sum.inl (v, i) := by
        rw [add_sub_cancel, ← h, D.graph.pair_pair]
      rw [D.ribbonFace_apply_of_pair s h' hsv]

/-- Two trivalent vertices all of whose edges join the one to the other would form a component
without legs. -/
theorem false_of_forall_pair (v w : D.V)
    (hvw : ∀ i, ∃ j, D.graph.pair (Sum.inl (v, i)) = Sum.inl (w, j))
    (hwv : ∀ j, ∃ i, D.graph.pair (Sum.inl (w, j)) = Sum.inl (v, i)) : False := by
  obtain ⟨l, hl⟩ := D.linked_leg v
  have key : ∀ b, D.graph.Linked (Sum.inl v) b → b = Sum.inl v ∨ b = Sum.inl w := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      obtain ⟨x, hx, hx'⟩ := hbc
      rcases ih with rfl | rfl
      · rcases x with ⟨v', i⟩ | l'
        · simp only [Diagram.vertexOf, Sum.inl.injEq] at hx
          subst hx
          obtain ⟨j, hj⟩ := hvw i
          rw [hj] at hx'
          exact Or.inr hx'.symm
        · simp [Diagram.vertexOf] at hx
      · rcases x with ⟨v', i⟩ | l'
        · simp only [Diagram.vertexOf, Sum.inl.injEq] at hx
          subst hx
          obtain ⟨j, hj⟩ := hwv i
          rw [hj] at hx'
          exact Or.inl hx'.symm
        · simp [Diagram.vertexOf] at hx
  rcases key _ hl with h | h <;> simp at h

/-- The state sum of a closed diagram with a trivalent vertex whose three edges end at three
further trivalent vertices is zero. -/
theorem conwayState_eq_zero_of_tripod (v : D.V) (n : Fin 3 → D.V × Fin 3)
    (hn : ∀ i, D.graph.pair (Sum.inl (v, i)) = Sum.inl (n i)) (hv : ∀ i, (n i).1 ≠ v)
    (hinj : Function.Injective fun i => (n i).1) : D.conwayState = 0 := by
  have hn' : ∀ i, D.graph.pair (Sum.inl (n i)) = Sum.inl (v, i) := fun i => by
    rw [← hn i, D.graph.pair_pair]
  refine D.conwayState_eq_zero_of_local
    ⟨Fin.cons v fun i => (n i).1, Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => hv i hi, hinj⟩⟩
    (Fin.cons 0 fun i => (n i).2)
    [((0, 0), (1, 1)), ((0, 1), (2, 1)), ((0, 2), (3, 1)), ((1, 0), (0, 1)), ((2, 0), (0, 2)),
      ((3, 0), (0, 0))] ?_ ?_
  · intro R hR
    exact sum_flip_tripod R (hR ((0, 0), (1, 1)) (by simp)) (hR ((0, 1), (2, 1)) (by simp))
      (hR ((0, 2), (3, 1)) (by simp)) (hR ((1, 0), (0, 1)) (by simp))
      (hR ((2, 0), (0, 2)) (by simp)) (hR ((3, 0), (0, 0)) (by simp))
  · intro s hs p hp
    have hsv : s v = true := hs 0
    have hs0 : s (n 0).1 = true := hs 1
    have hs1 : s (n 1).1 = true := hs 2
    have hs2 : s (n 2).1 = true := hs 3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · change D.ribbonFace s (Sum.inl (v, 0 + 0)) = Sum.inl ((n 0).1, (n 0).2 + 1)
      exact D.ribbonFace_apply_of_pair s (hn 0) hs0
    · change D.ribbonFace s (Sum.inl (v, 0 + 1)) = Sum.inl ((n 1).1, (n 1).2 + 1)
      exact D.ribbonFace_apply_of_pair s (hn 1) hs1
    · change D.ribbonFace s (Sum.inl (v, 0 + 2)) = Sum.inl ((n 2).1, (n 2).2 + 1)
      exact D.ribbonFace_apply_of_pair s (hn 2) hs2
    · change D.ribbonFace s (Sum.inl ((n 0).1, (n 0).2 + 0)) = Sum.inl (v, 0 + 1)
      rw [add_zero]
      exact D.ribbonFace_apply_of_pair s (hn' 0) hsv
    · change D.ribbonFace s (Sum.inl ((n 1).1, (n 1).2 + 0)) = Sum.inl (v, 1 + 1)
      rw [add_zero]
      exact D.ribbonFace_apply_of_pair s (hn' 1) hsv
    · change D.ribbonFace s (Sum.inl ((n 2).1, (n 2).2 + 0)) = Sum.inl (v, 2 + 1)
      rw [add_zero]
      exact D.ribbonFace_apply_of_pair s (hn' 2) hsv

/-- The state sum of a closed diagram with a trivalent vertex two of whose edges end at one
trivalent vertex, and the third at a trivalent vertex, is zero. -/
theorem conwayState_eq_zero_of_bubble (v : D.V) (n : Fin 3 → D.V × Fin 3)
    (hn : ∀ i, D.graph.pair (Sum.inl (v, i)) = Sum.inl (n i)) (hv : ∀ i, (n i).1 ≠ v)
    (i₀ : Fin 3) (h : (n (i₀ + 1)).1 = (n (i₀ + 2)).1) : D.conwayState = 0 := by
  have hn' : ∀ i, D.graph.pair (Sum.inl (n i)) = Sum.inl (v, i) := fun i => by
    rw [← hn i, D.graph.pair_pair]
  have hninj : Function.Injective n := fun i i' hii => by
    have h1 : (Sum.inl (v, i) : HalfEdge D.V D.L) = Sum.inl (v, i') :=
      D.graph.pair.injective (by rw [hn, hn, hii])
    simpa using h1
  have hk : (n (i₀ + 1)).2 ≠ (n (i₀ + 2)).2 := fun hk => by
    have key : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
    exact key i₀ (hninj (Prod.ext h hk))
  have hb : (n (i₀ + 2)).2 - (n (i₀ + 1)).2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have hcases : ∀ i₀ i : Fin 3, i = i₀ ∨ i = i₀ + 1 ∨ i = i₀ + 2 := by decide
  have huw : (n i₀).1 ≠ (n (i₀ + 1)).1 := by
    intro huw
    have hall : ∀ i, (n i).1 = (n (i₀ + 1)).1 := fun i => by
      rcases hcases i₀ i with rfl | rfl | rfl
      · exact huw
      · rfl
      · exact h.symm
    refine D.false_of_forall_pair v (n (i₀ + 1)).1 (fun i => ⟨(n i).2, ?_⟩) fun j => ?_
    · rw [hn i, ← hall i]
    · have hkinj : Function.Injective fun i => (n i).2 := fun i i' hii =>
        hninj (Prod.ext ((hall i).trans (hall i').symm) hii)
      obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hkinj) j
      refine ⟨i, ?_⟩
      rw [← hn' i, ← hall i]
      exact congrArg _ (congrArg _ (Prod.ext rfl hi.symm))
  refine D.conwayState_eq_zero_of_local
    ⟨![v, (n (i₀ + 1)).1, (n i₀).1], ?_⟩ ![i₀, (n (i₀ + 1)).2, (n i₀).2]
    [((0, 0), (2, 1)), ((2, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 0), (0, 2)),
      ((0, 2), (1, (n (i₀ + 2)).2 - (n (i₀ + 1)).2 + 1)),
      ((1, (n (i₀ + 2)).2 - (n (i₀ + 1)).2), (0, 0))] ?_ ?_
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab.symm (hv (i₀ + 1))
    · exact absurd hab.symm (hv i₀)
    · exact absurd hab (hv (i₀ + 1))
    · rfl
    · exact absurd hab.symm huw
    · exact absurd hab (hv i₀)
    · exact absurd hab huw
    · rfl
  · intro R hR
    exact sum_flip_bubble _ hb R (hR ((0, 0), (2, 1)) (by simp)) (hR ((2, 0), (0, 1)) (by simp))
      (hR ((0, 1), (1, 1)) (by simp)) (hR ((1, 0), (0, 2)) (by simp))
      (hR ((0, 2), (1, (n (i₀ + 2)).2 - (n (i₀ + 1)).2 + 1)) (by simp))
      (hR ((1, (n (i₀ + 2)).2 - (n (i₀ + 1)).2), (0, 0)) (by simp))
  · intro s hs p hp
    have hsv : s v = true := hs 0
    have hsw : s (n (i₀ + 1)).1 = true := hs 1
    have hsu : s (n i₀).1 = true := hs 2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · change D.ribbonFace s (Sum.inl (v, i₀ + 0)) = Sum.inl ((n i₀).1, (n i₀).2 + 1)
      rw [add_zero]
      exact D.ribbonFace_apply_of_pair s (hn i₀) hsu
    · change D.ribbonFace s (Sum.inl ((n i₀).1, (n i₀).2 + 0)) = Sum.inl (v, i₀ + 1)
      rw [add_zero]
      exact D.ribbonFace_apply_of_pair s (hn' i₀) hsv
    · change D.ribbonFace s (Sum.inl (v, i₀ + 1)) =
        Sum.inl ((n (i₀ + 1)).1, (n (i₀ + 1)).2 + 1)
      exact D.ribbonFace_apply_of_pair s (hn (i₀ + 1)) hsw
    · change D.ribbonFace s (Sum.inl ((n (i₀ + 1)).1, (n (i₀ + 1)).2 + 0)) =
        Sum.inl (v, i₀ + 2)
      rw [add_zero, D.ribbonFace_apply_of_pair s (hn' (i₀ + 1)) hsv, add_assoc]
      rfl
    · change D.ribbonFace s (Sum.inl (v, i₀ + 2)) = Sum.inl ((n (i₀ + 1)).1,
        (n (i₀ + 1)).2 + ((n (i₀ + 2)).2 - (n (i₀ + 1)).2 + 1))
      rw [add_add_sub_cancel_one, h]
      exact D.ribbonFace_apply_of_pair s (hn (i₀ + 2)) (h ▸ hsw)
    · change D.ribbonFace s (Sum.inl ((n (i₀ + 1)).1,
        (n (i₀ + 1)).2 + ((n (i₀ + 2)).2 - (n (i₀ + 1)).2))) = Sum.inl (v, i₀ + 0)
      rw [add_sub_cancel, h, add_zero, D.ribbonFace_apply_of_pair s (hn' (i₀ + 2)) hsv,
        add_two_add_one]

/-- **A vertex away from the Wilson loop.** The state sum vanishes on a closed diagram with a
trivalent vertex none of whose three edges ends in a leg. -/
theorem conwayState_eq_zero_of_forall_pair_inl (v : D.V)
    (hv : ∀ i : Fin 3, ∃ x : D.V × Fin 3, D.graph.pair (Sum.inl (v, i)) = Sum.inl x) :
    D.conwayState = 0 := by
  choose n hn using hv
  by_cases hloop : ∃ i, (n i).1 = v
  · obtain ⟨i, hi⟩ := hloop
    refine D.conwayState_eq_zero_of_loop v i (n i).2 ?_
    rw [hn i, ← hi]
  · have hloop : ∀ i, (n i).1 ≠ v := fun i hi => hloop ⟨i, hi⟩
    by_cases hinj : Function.Injective fun i => (n i).1
    · exact D.conwayState_eq_zero_of_tripod v n hn hloop hinj
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hinj
      have hcases : ∀ a b : Fin 3, a ≠ b →
          ∃ i₀ : Fin 3, (a = i₀ + 1 ∧ b = i₀ + 2) ∨ (a = i₀ + 2 ∧ b = i₀ + 1) := by
        decide
      obtain ⟨i₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcases a b hne
      · exact D.conwayState_eq_zero_of_bubble v n hn hloop i₀ hab
      · exact D.conwayState_eq_zero_of_bubble v n hn hloop i₀ hab.symm

end TangleDiagram

end Jacobi
