import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

/-!
# The three diagrams of an IHX triple are distinct

In an IHX triple the half-edges in the slots `1, 2` of a vertex `u` and in the slot `1` of an
adjacent vertex `w` are moved cyclically. A diagram in which `u` and `w` are joined through
their slots `0` is never fixed by this move, nor by its square, so the three diagrams of the
triple are pairwise different.
-/

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The pairing of a diagram is injective. -/
theorem pair_injective (D : JacobiDiagram X Y) : Function.Injective D.pair :=
  fun a b h => by rw [← D.pair_pair a, h, D.pair_pair]

section

open Classical

/-- The cyclic move of an IHX triple at the vertices `u ≠ w`: the values of the permutation. -/
theorem ihxMove_apply {u w : ℕ} (huw : u ≠ w) (e : HalfEdge X Y) :
    (Equiv.swap (HalfEdge.inner u 1) (HalfEdge.inner u 2) *
      Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1) : Equiv.Perm (HalfEdge X Y)) e =
      if e = .inner u 1 then .inner u 2 else if e = .inner u 2 then .inner w 1 else
        if e = .inner w 1 then .inner u 1 else e := by
  have h12 : (HalfEdge.inner u 1 : HalfEdge X Y) ≠ .inner u 2 := by simp
  have h1w : (HalfEdge.inner u 1 : HalfEdge X Y) ≠ .inner w 1 := by simp [huw]
  have h2w : (HalfEdge.inner u 2 : HalfEdge X Y) ≠ .inner w 1 := by simp [huw]
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- A diagram in which the vertices `u ≠ w` are joined through their slots `0` is not fixed by
the cyclic move of the IHX relation at `u` and `w`. -/
theorem IsRelabel.ne_of_ihxMove {u w : ℕ} (huw : u ≠ w) {D D' : JacobiDiagram X Y}
    (hp : D.pair (.inner u 0) = .inner w 0)
    (h : IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1))
      D D') : D ≠ D' := by
  rintro rfl
  have h12 : (HalfEdge.inner u 1 : HalfEdge X Y) ≠ .inner u 2 := by simp
  have h1w : (HalfEdge.inner u 1 : HalfEdge X Y) ≠ .inner w 1 := by simp [huw]
  have h2w : (HalfEdge.inner u 2 : HalfEdge X Y) ≠ .inner w 1 := by simp [huw]
  have hu0 : HalfEdge.inner u 0 ∈ D.ends := by
    by_contra hn
    rw [(D.pair_eq_self _).2 hn] at hp
    exact huw (HalfEdge.inner.inj hp).1
  have hu1 : D.pair (.inner u 1) ≠ .inner u 1 := fun e =>
    (D.pair_eq_self _).1 e (D.inner_mem u 0 1 hu0)
  have key := h (.inner u 1)
  rw [ihxMove_apply huw, ihxMove_apply huw, if_pos rfl] at key
  by_cases c1 : D.pair (.inner u 1) = .inner u 1
  · exact hu1 c1
  rw [if_neg c1] at key
  by_cases c2 : D.pair (.inner u 1) = .inner u 2
  · rw [if_pos c2] at key
    have := congrArg D.pair c2
    rw [D.pair_pair, key] at this
    exact h1w this
  rw [if_neg c2] at key
  by_cases c3 : D.pair (.inner u 1) = .inner w 1
  · rw [if_pos c3] at key
    have := congrArg D.pair key
    rw [D.pair_pair] at this
    exact c2 this.symm
  rw [if_neg c3] at key
  exact h12 (D.pair_injective key).symm

/-- A diagram in which the vertices `u ≠ w` are joined through their slots `0` is not fixed by
the square of the cyclic move of the IHX relation at `u` and `w`. -/
theorem IsRelabel.ne_of_ihxMove_sq {u w : ℕ} (huw : u ≠ w) {D D' D'' : JacobiDiagram X Y}
    (hp : D.pair (.inner u 0) = .inner w 0)
    (h : IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1))
      D D')
    (h' : IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1))
      D' D'') : D ≠ D'' := by
  rintro rfl
  have h12 : (HalfEdge.inner u 1 : HalfEdge X Y) ≠ .inner u 2 := by simp
  have h1w : (HalfEdge.inner u 1 : HalfEdge X Y) ≠ .inner w 1 := by simp [huw]
  have h2w : (HalfEdge.inner u 2 : HalfEdge X Y) ≠ .inner w 1 := by simp [huw]
  have hu0 : HalfEdge.inner u 0 ∈ D.ends := by
    by_contra hn
    rw [(D.pair_eq_self _).2 hn] at hp
    exact huw (HalfEdge.inner.inj hp).1
  have hu1 : D.pair (.inner u 1) ≠ .inner u 1 := fun e =>
    (D.pair_eq_self _).1 e (D.inner_mem u 0 1 hu0)
  -- the square of the move sends `u1 ↦ w1 ↦ u2 ↦ u1`
  have key := h' ((Equiv.swap (.inner u 1) (.inner u 2) *
    Equiv.swap (.inner u 2) (.inner w 1) : Equiv.Perm (HalfEdge X Y)) (.inner u 1))
  rw [h (.inner u 1)] at key
  rw [ihxMove_apply huw (.inner u 1), if_pos rfl, ihxMove_apply huw (.inner u 2), if_neg h12.symm,
    if_pos rfl] at key
  -- `key : D.pair w1 = move (move (D.pair u1))`
  by_cases c1 : D.pair (.inner u 1) = .inner u 1
  · exact hu1 c1
  by_cases c2 : D.pair (.inner u 1) = .inner u 2
  · rw [c2, ihxMove_apply huw (.inner u 2), if_neg h12.symm, if_pos rfl,
      ihxMove_apply huw (.inner w 1), if_neg h1w.symm, if_neg h2w.symm, if_pos rfl] at key
    have := congrArg D.pair key
    rw [D.pair_pair, c2] at this
    exact h2w this.symm
  by_cases c3 : D.pair (.inner u 1) = .inner w 1
  · rw [c3, ihxMove_apply huw (.inner w 1), if_neg h1w.symm, if_neg h2w.symm, if_pos rfl,
      ihxMove_apply huw (.inner u 1), if_pos rfl] at key
    have := congrArg D.pair c3
    rw [D.pair_pair, key] at this
    exact h12 this
  · rw [ihxMove_apply huw (D.pair (.inner u 1)), if_neg c1, if_neg c2, if_neg c3,
      ihxMove_apply huw (D.pair (.inner u 1)), if_neg c1, if_neg c2, if_neg c3] at key
    exact h1w (D.pair_injective key).symm

/-- The three diagrams of an IHX triple are pairwise different. -/
theorem IsIHX.ne {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) :
    D₁ ≠ D₂ ∧ D₂ ≠ D₃ ∧ D₁ ≠ D₃ := by
  obtain ⟨u, w, huw, hp, h12, h23⟩ := h
  have hp2 : D₂.pair (.inner u 0) = .inner w 0 := by
    have e := h12 (.inner u 0)
    rw [ihxMove_apply huw, hp, ihxMove_apply huw] at e
    simpa using e
  exact ⟨h12.ne_of_ihxMove huw hp, h23.ne_of_ihxMove huw hp2, h12.ne_of_ihxMove_sq huw hp h23⟩

end

end JacobiDiagram
