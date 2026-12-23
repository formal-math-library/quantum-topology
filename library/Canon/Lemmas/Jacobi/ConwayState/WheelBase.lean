/-
The boundary walk of a wheel in three families of states.
-/
import Canon.Lemmas.Jacobi.ConwayState
import Canon.Jacobi.WheelDiagram

/-!
# The boundary walk of a wheel in three families of states

In a state of the wheel with `n` spokes the boundary walk of the ribbon graph
(`Jacobi.TangleDiagram.ribbonFace`) is explicit: it enters at a spoke, runs along the rim, forward
after a vertex in the state `true` and backward after a vertex in the state `false`, passes the
vertices that do not turn it, and leaves through the spoke of the first vertex that does; from
there it goes to the spoke before. This file follows the walk in three families of states.

## Main results

* `Jacobi.wheelDiagram_ribbonFace_inr`, `Jacobi.wheelDiagram_ribbonFace_zero`,
  `Jacobi.wheelDiagram_ribbonFace_one`, `Jacobi.wheelDiagram_ribbonFace_two`: the four rules of
  the walk.
* `Jacobi.wheelDiagram_not_forall_sameCycle_of_true_true`: two adjacent vertices in the state
  `true` cut off a boundary circle of three half-edges.
* `Jacobi.wheelDiagram_not_forall_sameCycle_false`: in the state `false` everywhere the rim is a
  boundary circle.
* `Jacobi.wheelDiagram_forall_sameCycle_of_alternating`: an alternating state has one boundary
  circle.
-/

namespace Jacobi

/-! ### Rotations and cycles -/

/-- The cyclic permutation of the list `0, …, n - 1` is the rotation of `Fin n`. -/
theorem formPerm_finRange (n : ℕ) : (List.finRange n).formPerm = finRotate n := by
  ext i
  rcases n with _ | k
  · exact i.elim0
  · have h := List.formPerm_apply_getElem (List.finRange (k + 1)) (List.nodup_finRange _) i.val
      (by rw [List.length_finRange]; exact i.isLt)
    simp only [List.getElem_finRange, List.length_finRange] at h
    have hc : ∀ (p : (List.finRange (k + 1)).length = k + 1) q, Fin.cast p ⟨i.val, q⟩ = i :=
      fun _ _ => Fin.ext rfl
    rw [hc] at h
    rw [h, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rfl

/-- The rotation of `Fin n` has no fixed point when `n` is at least `2`. -/
private theorem finRotate_apply_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  intro h
  have h' := congrArg Fin.val h
  rw [coe_finRotate] at h'
  split_ifs at h' with hl
  · rw [hl, Fin.val_last] at h'
    omega
  · omega

/-- A property of the elements of `Fin n` that holds at `0` and is kept by the rotation holds
everywhere. -/
private theorem forall_fin_of_finRotate {n : ℕ} {P : Fin n → Prop} (hn : 0 < n) (h0 : P ⟨0, hn⟩)
    (hstep : ∀ i, P i → P (finRotate n i)) (j : Fin n) : P j := by
  obtain ⟨k, hk⟩ := j
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hk' : k < n := by omega
    have h := hstep ⟨k, hk'⟩ (ih hk')
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rwa [finRotate_of_lt (by omega)] at h

/-- A property of the points of a finite type that is kept by a permutation holds on the whole
cycle of a point at which it holds. -/
private theorem of_sameCycle_of_forall_apply {α : Type*} [Finite α] {g : Equiv.Perm α} {P : α → Prop}
    (hP : ∀ x, P x → P (g x)) {x y : α} (hx : P x) (h : g.SameCycle x y) : P y := by
  have hk : ∀ k : ℕ, P ((g ^ k) x) := fun k => by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hP _ ih
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact hk k

/-- A point and its image under a permutation lie on one cycle. -/
private theorem sameCycle_of_apply_eq {α : Type*} {g : Equiv.Perm α} {x y : α} (h : g x = y) :
    g.SameCycle x y :=
  h ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl g x)

/-! ### The four rules of the walk -/

section Rules

variable (n : ℕ) (s : Fin n → Bool) (i : Fin n)

/-- The boundary walk of a wheel enters at a spoke and turns into the rim: forward in the state
`true`, backward in the state `false`. -/
theorem wheelDiagram_ribbonFace_inr :
    (wheelDiagram n).ribbonFace s (Sum.inr i) = Sum.inl (i, if s i then 1 else 2) := by
  change Sum.inl (i, (if s i then finRotate 3 else (finRotate 3).symm) 0) = _
  cases s i <;> rfl

/-- The boundary walk of a wheel leaves through a spoke and comes back at the spoke before. -/
theorem wheelDiagram_ribbonFace_zero :
    (wheelDiagram n).ribbonFace s (Sum.inl (i, 0)) = Sum.inr ((finRotate n).symm i) := by
  change Sum.inr (((List.finRange n).formPerm)⁻¹ i) = _
  rw [formPerm_finRange]
  rfl

/-- The boundary walk of a wheel, running forward along the rim, leaves through the spoke of the
next vertex if that is in the state `true`, and passes it otherwise. -/
theorem wheelDiagram_ribbonFace_one :
    (wheelDiagram n).ribbonFace s (Sum.inl (i, 1)) =
      Sum.inl (finRotate n i, if s (finRotate n i) then 0 else 1) := by
  change Sum.inl (finRotate n i,
    (if s (finRotate n i) then finRotate 3 else (finRotate 3).symm) 2) = _
  cases s (finRotate n i) <;> rfl

/-- The boundary walk of a wheel, running backward along the rim, passes the vertex before if
that is in the state `true`, and leaves through its spoke otherwise. -/
theorem wheelDiagram_ribbonFace_two :
    (wheelDiagram n).ribbonFace s (Sum.inl (i, 2)) =
      Sum.inl ((finRotate n).symm i, if s ((finRotate n).symm i) then 2 else 0) := by
  change Sum.inl ((finRotate n).symm i,
    (if s ((finRotate n).symm i) then finRotate 3 else (finRotate 3).symm) 1) = _
  cases s ((finRotate n).symm i) <;> rfl

end Rules

/-! ### Three families of states -/

/-- Two adjacent vertices of a wheel in the state `true` cut off a boundary circle of three
half-edges: the boundary walk does not run through all half-edges in one cycle. -/
theorem wheelDiagram_not_forall_sameCycle_of_true_true (n : ℕ) (hn : 2 ≤ n) (s : Fin n → Bool)
    (i : Fin n) (hi : s i = true) (hi' : s (finRotate n i) = true) :
    ¬ ∀ x y, ((wheelDiagram n).ribbonFace s).SameCycle x y := by
  intro hall
  have h := of_sameCycle_of_forall_apply
    (P := fun x : HalfEdge (wheelDiagram n).V (wheelDiagram n).L =>
      x = Sum.inr i ∨ x = Sum.inl (i, 1) ∨ x = Sum.inl (finRotate n i, 0))
    (fun x hx => ?_) (Or.inl rfl) (hall (Sum.inr i) (Sum.inr (finRotate n i)))
  · rcases h with h | h | h
    · exact finRotate_apply_ne hn i (Sum.inr.inj h)
    · exact nomatch h
    · exact nomatch h
  · rcases hx with hx | hx | hx
    · have e := wheelDiagram_ribbonFace_inr n s i
      rw [hi, if_pos rfl] at e
      exact Or.inr (Or.inl (hx ▸ e))
    · have e := wheelDiagram_ribbonFace_one n s i
      rw [hi', if_pos rfl] at e
      exact Or.inr (Or.inr (hx ▸ e))
    · have e := wheelDiagram_ribbonFace_zero n s (finRotate n i)
      rw [Equiv.symm_apply_apply] at e
      exact Or.inl (hx ▸ e)

/-- In the state `false` everywhere the rim of a wheel is a boundary circle: the boundary walk
does not run through all half-edges in one cycle. -/
theorem wheelDiagram_not_forall_sameCycle_false (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∀ x y, ((wheelDiagram n).ribbonFace fun _ => false).SameCycle x y := by
  intro hall
  obtain ⟨j, hj⟩ := of_sameCycle_of_forall_apply
    (P := fun x : HalfEdge (wheelDiagram n).V (wheelDiagram n).L =>
      ∃ j : Fin n, x = Sum.inl (j, 1))
    (fun x ⟨j, hj⟩ => ⟨finRotate n j, hj ▸ wheelDiagram_ribbonFace_one n (fun _ => false) j⟩)
    ⟨⟨0, hn⟩, rfl⟩ (hall (Sum.inl (⟨0, hn⟩, 1)) (Sum.inr ⟨0, hn⟩))
  exact nomatch hj

/-- An alternating state on a wheel with an even number of spokes has one boundary circle: the
boundary walk runs through all half-edges in one cycle. -/
theorem wheelDiagram_forall_sameCycle_of_alternating (m : ℕ) (hm : 1 ≤ m)
    (s : Fin (2 * m) → Bool) (hs : ∀ i, s (finRotate (2 * m) i) = !s i) :
    ∀ x y, ((wheelDiagram (2 * m)).ribbonFace s).SameCycle x y := by
  have hs' : ∀ i, s ((finRotate (2 * m)).symm i) = !s i := fun i => by
    have h := hs ((finRotate (2 * m)).symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [h, Bool.not_not]
  -- from the spoke of a vertex in the state `true` the walk comes to the next spoke
  have hA : ∀ t, s t = true → ((wheelDiagram (2 * m)).ribbonFace s).SameCycle
      (Sum.inr t) (Sum.inr (finRotate (2 * m) t)) := by
    intro t ht
    have h1 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inr t) = Sum.inl (t, 1) := by
      rw [wheelDiagram_ribbonFace_inr, ht, if_pos rfl]
    have h2 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inl (t, 1)) =
        Sum.inl (finRotate (2 * m) t, 1) := by
      rw [wheelDiagram_ribbonFace_one, hs, ht]
      rfl
    have h3 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inl (finRotate (2 * m) t, 1)) =
        Sum.inl (finRotate (2 * m) (finRotate (2 * m) t), 0) := by
      rw [wheelDiagram_ribbonFace_one, hs, hs, ht]
      rfl
    have h4 : (wheelDiagram (2 * m)).ribbonFace s
        (Sum.inl (finRotate (2 * m) (finRotate (2 * m) t), 0)) =
        Sum.inr (finRotate (2 * m) t) := by
      rw [wheelDiagram_ribbonFace_zero, Equiv.symm_apply_apply]
    exact (sameCycle_of_apply_eq h1).trans ((sameCycle_of_apply_eq h2).trans
      ((sameCycle_of_apply_eq h3).trans (sameCycle_of_apply_eq h4)))
  -- from the spoke of a vertex in the state `false` the walk comes to the third spoke before
  have hB : ∀ u, s u = false → ((wheelDiagram (2 * m)).ribbonFace s).SameCycle (Sum.inr u)
      (Sum.inr ((finRotate (2 * m)).symm ((finRotate (2 * m)).symm
        ((finRotate (2 * m)).symm u)))) := by
    intro u hu
    have h1 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inr u) = Sum.inl (u, 2) := by
      rw [wheelDiagram_ribbonFace_inr, hu]
      rfl
    have h2 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inl (u, 2)) =
        Sum.inl ((finRotate (2 * m)).symm u, 2) := by
      rw [wheelDiagram_ribbonFace_two, hs', hu]
      rfl
    have h3 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inl ((finRotate (2 * m)).symm u, 2)) =
        Sum.inl ((finRotate (2 * m)).symm ((finRotate (2 * m)).symm u), 0) := by
      rw [wheelDiagram_ribbonFace_two, hs', hs', hu]
      rfl
    have h4 : (wheelDiagram (2 * m)).ribbonFace s
        (Sum.inl ((finRotate (2 * m)).symm ((finRotate (2 * m)).symm u), 0)) =
        Sum.inr ((finRotate (2 * m)).symm ((finRotate (2 * m)).symm
          ((finRotate (2 * m)).symm u))) :=
      wheelDiagram_ribbonFace_zero _ _ _
    exact (sameCycle_of_apply_eq h1).trans ((sameCycle_of_apply_eq h2).trans
      ((sameCycle_of_apply_eq h3).trans (sameCycle_of_apply_eq h4)))
  -- hence neighbouring spokes lie on one cycle
  have hC : ∀ i : Fin (2 * m), ((wheelDiagram (2 * m)).ribbonFace s).SameCycle
      (Sum.inr i) (Sum.inr (finRotate (2 * m) i)) := by
    intro i
    cases hi : s i with
    | true => exact hA i hi
    | false =>
      have e1 := hA ((finRotate (2 * m)).symm i) (by rw [hs', hi]; rfl)
      rw [Equiv.apply_symm_apply] at e1
      have e2 := hB (finRotate (2 * m) (finRotate (2 * m) i)) (by rw [hs, hs, hi]; rfl)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e2
      have e3 := hA (finRotate (2 * m) i) (by rw [hs, hi]; rfl)
      exact e1.symm.trans (e2.symm.trans e3.symm)
  -- so all spokes lie on the cycle of the first one
  have hD : ∀ j : Fin (2 * m), ((wheelDiagram (2 * m)).ribbonFace s).SameCycle
      (Sum.inr (⟨0, by omega⟩ : Fin (2 * m))) (Sum.inr j) :=
    forall_fin_of_finRotate (P := fun j : Fin (2 * m) =>
      ((wheelDiagram (2 * m)).ribbonFace s).SameCycle
        (Sum.inr (⟨0, by omega⟩ : Fin (2 * m))) (Sum.inr j)) (by omega)
      (Equiv.Perm.SameCycle.refl _ _) fun i h => h.trans (hC i)
  -- and every half-edge lies on the cycle of a spoke
  have hE : ∀ (j : Fin (2 * m)) (k : Fin 3), ((wheelDiagram (2 * m)).ribbonFace s).SameCycle
      (Sum.inr (⟨0, by omega⟩ : Fin (2 * m))) (Sum.inl (j, k)) := by
    intro j k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
    rcases hk with rfl | rfl | rfl
    · exact (hD _).trans (sameCycle_of_apply_eq (wheelDiagram_ribbonFace_zero _ s j)).symm
    · cases hj : s j with
      | true =>
        refine (hD j).trans (sameCycle_of_apply_eq ?_)
        rw [wheelDiagram_ribbonFace_inr, hj]
        rfl
      | false =>
        have h1 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inr ((finRotate (2 * m)).symm j)) =
            Sum.inl ((finRotate (2 * m)).symm j, 1) := by
          rw [wheelDiagram_ribbonFace_inr, hs', hj]
          rfl
        have h2 : (wheelDiagram (2 * m)).ribbonFace s
            (Sum.inl ((finRotate (2 * m)).symm j, 1)) = Sum.inl (j, 1) := by
          rw [wheelDiagram_ribbonFace_one, Equiv.apply_symm_apply, hj]
          rfl
        exact (hD _).trans ((sameCycle_of_apply_eq h1).trans (sameCycle_of_apply_eq h2))
    · cases hj : s j with
      | false =>
        refine (hD j).trans (sameCycle_of_apply_eq ?_)
        rw [wheelDiagram_ribbonFace_inr, hj]
        rfl
      | true =>
        have h1 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inr (finRotate (2 * m) j)) =
            Sum.inl (finRotate (2 * m) j, 2) := by
          rw [wheelDiagram_ribbonFace_inr, hs, hj]
          rfl
        have h2 : (wheelDiagram (2 * m)).ribbonFace s (Sum.inl (finRotate (2 * m) j, 2)) =
            Sum.inl (j, 2) := by
          rw [wheelDiagram_ribbonFace_two, Equiv.symm_apply_apply, hj]
          rfl
        exact (hD _).trans ((sameCycle_of_apply_eq h1).trans (sameCycle_of_apply_eq h2))
  have hF : ∀ x, ((wheelDiagram (2 * m)).ribbonFace s).SameCycle
      (Sum.inr (⟨0, by omega⟩ : Fin (2 * m))) x := by
    rintro (⟨j, k⟩ | j)
    · exact hE j k
    · exact hD j
  exact fun x y => (hF x).symm.trans (hF y)

end Jacobi
