import Canon.Lemmas.Links3.PolyhedralGluing.Passes

/-!
# Going once around a face

* `Published3.PolyhedralGluing.exists_iterate_nextPlace`: on the way along the boundary of a face
  one comes to all of its places.
* `Published3.PolyhedralGluing.passes_arc_of_pair`: a single arc of a face has no other arc to
  cross. -/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D) {count : D → ℕ}

/-- Going on along a side. -/
theorem exists_iterate_nextPlace_self (d : D) {i j : ℕ} (hij : i ≤ j) (hj : j < count d + 1) :
    ∃ k, (G.nextPlace count)^[k] ⟨d, ⟨i, hij.trans_lt hj⟩⟩ = ⟨d, ⟨j, hj⟩⟩ := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0, rfl⟩
  | succ j hij ih =>
    obtain ⟨k, hk⟩ := ih ((Nat.lt_succ_self j).trans hj)
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', hk]
    exact G.nextPlace_of_lt (Nat.succ_lt_succ_iff.1 hj)

/-- Going on to the start of the next side. -/
theorem exists_iterate_nextPlace_next (x : Place count) :
    ∃ k, (G.nextPlace count)^[k] x = ⟨G.next x.1, 0⟩ := by
  obtain ⟨k, hk⟩ := G.exists_iterate_nextPlace_self x.1 (Nat.lt_succ_iff.1 x.2.2)
    (Nat.lt_succ_self _)
  refine ⟨k + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (congrArg _ hk).trans (G.nextPlace_of_eq rfl)

/-- On the way along the boundary of a face one comes to all of its places. -/
theorem exists_iterate_nextPlace {x y : Place count} (h : G.next.SameCycle x.1 y.1) :
    ∃ k, (G.nextPlace count)^[k] x = y := by
  have hn (n : ℕ) : ∃ k, (G.nextPlace count)^[k] x = ⟨(G.next ^ n) (G.next x.1), 0⟩ := by
    induction n with
    | zero => exact G.exists_iterate_nextPlace_next x
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hl⟩ := G.exists_iterate_nextPlace_next
        (⟨(G.next ^ n) (G.next x.1), 0⟩ : Place count)
      refine ⟨l + k, ?_⟩
      rw [Function.iterate_add_apply, hk, hl, pow_succ', Equiv.Perm.mul_apply]
  obtain ⟨n, hn'⟩ := (Equiv.Perm.sameCycle_apply_left.2 h).exists_nat_pow_eq
  obtain ⟨k, hk⟩ := hn n
  obtain ⟨l, hl⟩ := G.exists_iterate_nextPlace_self y.1 (Nat.zero_le _) y.2.2
  refine ⟨l + k, ?_⟩
  rw [Function.iterate_add_apply, hk, hn']
  exact hl

/-- Going on one stays on the boundary of the face. -/
theorem sameCycle_iterate_nextPlace (x : Place count) (k : ℕ) :
    G.next.SameCycle x.1 ((G.nextPlace count)^[k] x).1 := by
  induction k with
  | zero => exact .refl _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    generalize (G.nextPlace count)^[k] x = y
    obtain h | h := (Nat.lt_succ_iff.1 y.2.2).lt_or_eq
    · rw [G.nextPlace_of_lt h]
    · rw [G.nextPlace_of_eq h]
      exact ⟨1, rfl⟩

/-- A single arc of a face has no other arc to cross. -/
theorem passes_arc_of_pair {arc : Crossing count → Crossing count}
    (hs : ∀ p, G.next.SameCycle p.1 (arc p).1)
    (h : ∀ p q : Crossing count, G.next.SameCycle p.1 q.1 → q = p ∨ q = arc p)
    (p q : Crossing count) (hq : G.Passes count p.place (arc p).place q.place) :
    G.Passes count p.place (arc p).place (arc q).place := by
  obtain ⟨k, hk, h1, h2⟩ := hq
  obtain rfl | rfl := h p q (h1 ▸ G.sameCycle_iterate_nextPlace p.place k :)
  · obtain ⟨m, hm⟩ := G.exists_iterate_nextPlace (x := q.place) (y := (arc q).place) (hs q)
    refine absurd hm ?_
    rw [← Function.IsPeriodicPt.iterate_mod_apply h1 m]
    exact h2 _ (Nat.mod_lt m hk).le
  · exact absurd h1 (h2 k le_rfl)

end Published3.PolyhedralGluing
