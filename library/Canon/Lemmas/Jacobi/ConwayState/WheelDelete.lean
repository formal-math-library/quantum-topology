import Canon.Lemmas.Jacobi.ConwayState
import Canon.Lemmas.Perm.SingleCycle
import Canon.Jacobi.WheelDiagram

/-!
# The boundary walk of a wheel: rotating the state and deleting two vertices

The boundary walk of the ribbon graph of a wheel in a state is written out: a walker enters at
a spoke, goes forwards along the rim if the vertex is in the state `true` and backwards
otherwise; walking forwards it passes the vertices in the state `false` and leaves through the
spoke of the first vertex in the state `true`, walking backwards it passes the vertices in the
state `true` and leaves at the first vertex in the state `false`; after leaving through a spoke
it enters at the spoke before it.

## Main results

* `Jacobi.wheelDiagram_forall_sameCycle_comp_finRotate`: rotating the state of a wheel does not
  change whether the boundary walk has one cycle.
* `Jacobi.wheelDiagram_forall_sameCycle_snoc_snoc`: two adjacent vertices in the state `false`
  can be deleted from a wheel without changing whether the boundary walk has one cycle.
-/

namespace Jacobi

/-- The list `0, …, n - 1`, read as a cyclic permutation, sends each index to the next one. -/
private theorem formPerm_finRange (n : ℕ) : (List.finRange n).formPerm = finRotate n := by
  ext i
  have h1 := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange n) i (by simp)
  have h2 : (List.finRange n)[(i : ℕ)]'(by simp) = i := by simp
  rw [h2] at h1
  rw [h1, List.getElem_finRange, Fin.val_cast]
  show ((i : ℕ) + 1) % (List.finRange n).length = _
  rw [List.length_finRange]
  rcases n with _ | m
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · rw [h, Fin.val_last, Nat.mod_self]
    · have h3 : (i : ℕ) ≠ m := fun h' => h (Fin.ext h')
      exact Nat.mod_eq_of_lt (by omega)

/-- The boundary walk of a wheel in the state `s`, written out.  From a leg the walker goes into
the spoke and on to the rim, forwards (slot `1`) in the state `true` and backwards (slot `2`) in
the state `false`; from the spoke slot of a vertex it goes out to the leg and on to the leg
before it; walking forwards it leaves the next vertex through its spoke in the state `true` and
goes on forwards in the state `false`; walking backwards it goes on backwards past the previous
vertex in the state `true` and leaves through its spoke in the state `false`. -/
private def wheelWalk (n : ℕ) (s : Fin n → Bool) :
    HalfEdge (Fin n) (Fin n) → HalfEdge (Fin n) (Fin n)
  | Sum.inr i => if s i then Sum.inl (i, 1) else Sum.inl (i, 2)
  | Sum.inl (i, j) =>
    if j = 0 then Sum.inr ((finRotate n).symm i)
    else if j = 1 then
      if s (finRotate n i) then Sum.inl (finRotate n i, 0) else Sum.inl (finRotate n i, 1)
    else
      if s ((finRotate n).symm i) then Sum.inl ((finRotate n).symm i, 2)
      else Sum.inl ((finRotate n).symm i, 0)

section Walk

variable (n : ℕ) (s : Fin n → Bool)

/-- The walk from a leg. -/
private theorem wheelWalk_inr (i : Fin n) :
    wheelWalk n s (Sum.inr i) = if s i then Sum.inl (i, 1) else Sum.inl (i, 2) := rfl

/-- The walk from the spoke slot of a vertex. -/
private theorem wheelWalk_zero (i : Fin n) :
    wheelWalk n s (Sum.inl (i, 0)) = Sum.inr ((finRotate n).symm i) := rfl

/-- The walk forwards along the rim. -/
private theorem wheelWalk_one (i : Fin n) :
    wheelWalk n s (Sum.inl (i, 1)) =
      if s (finRotate n i) then Sum.inl (finRotate n i, 0) else Sum.inl (finRotate n i, 1) :=
  rfl

/-- The walk backwards along the rim. -/
private theorem wheelWalk_two (i : Fin n) :
    wheelWalk n s (Sum.inl (i, 2)) =
      if s ((finRotate n).symm i) then Sum.inl ((finRotate n).symm i, 2)
      else Sum.inl ((finRotate n).symm i, 0) := rfl

/-- The boundary walk of the ribbon graph of a wheel is the walk written out. -/
private theorem wheel_ribbonFace_apply (x : HalfEdge (Fin n) (Fin n)) :
    (wheelDiagram n).ribbonFace s x = wheelWalk n s x := by
  rcases x with ⟨i, j⟩ | i
  · fin_cases j
    · show (wheelDiagram n).ribbonRot s (Sum.inr i) = Sum.inr ((finRotate n).symm i)
      show Sum.inr (((List.finRange n).formPerm)⁻¹ i) = Sum.inr ((finRotate n).symm i)
      rw [formPerm_finRange]
      rfl
    · show (wheelDiagram n).ribbonRot s (Sum.inl (finRotate n i, 2)) =
        if s (finRotate n i) then Sum.inl (finRotate n i, 0) else Sum.inl (finRotate n i, 1)
      show Sum.inl (finRotate n i,
        (if s (finRotate n i) then finRotate 3 else (finRotate 3).symm) 2) = _
      cases s (finRotate n i) <;> rfl
    · show (wheelDiagram n).ribbonRot s (Sum.inl ((finRotate n).symm i, 1)) =
        if s ((finRotate n).symm i) then Sum.inl ((finRotate n).symm i, 2)
        else Sum.inl ((finRotate n).symm i, 0)
      show Sum.inl ((finRotate n).symm i,
        (if s ((finRotate n).symm i) then finRotate 3 else (finRotate 3).symm) 1) = _
      cases s ((finRotate n).symm i) <;> rfl
  · show (wheelDiagram n).ribbonRot s (Sum.inl (i, 0)) =
      if s i then Sum.inl (i, 1) else Sum.inl (i, 2)
    show Sum.inl (i, (if s i then finRotate 3 else (finRotate 3).symm) 0) = _
    cases s i <;> rfl

/-- The rotation of a wheel by one vertex carries the walk of the rotated state to the walk of
the state. -/
private theorem wheelWalk_rotate (x : HalfEdge (Fin n) (Fin n)) :
    wheelWalk n s (Sum.map (Prod.map (finRotate n) id) (finRotate n) x) =
      Sum.map (Prod.map (finRotate n) id) (finRotate n) (wheelWalk n (s ∘ finRotate n) x) := by
  rcases x with ⟨i, j⟩ | i
  · fin_cases j
    · show wheelWalk n s (Sum.inl (finRotate n i, 0)) =
        Sum.map (Prod.map (finRotate n) id) (finRotate n)
          (wheelWalk n (s ∘ finRotate n) (Sum.inl (i, 0)))
      rw [wheelWalk_zero, wheelWalk_zero, Sum.map_inr, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    · show wheelWalk n s (Sum.inl (finRotate n i, 1)) =
        Sum.map (Prod.map (finRotate n) id) (finRotate n)
          (wheelWalk n (s ∘ finRotate n) (Sum.inl (i, 1)))
      rw [wheelWalk_one, wheelWalk_one, Function.comp_apply]
      cases s (finRotate n (finRotate n i)) <;> rfl
    · show wheelWalk n s (Sum.inl (finRotate n i, 2)) =
        Sum.map (Prod.map (finRotate n) id) (finRotate n)
          (wheelWalk n (s ∘ finRotate n) (Sum.inl (i, 2)))
      rw [wheelWalk_two, wheelWalk_two, Function.comp_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
      cases s i
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Sum.map_inl, Prod.map_apply,
          Equiv.apply_symm_apply, id]
      · rw [if_pos rfl, if_pos rfl, Sum.map_inl, Prod.map_apply, Equiv.apply_symm_apply, id]
  · show wheelWalk n s (Sum.inr (finRotate n i)) =
      Sum.map (Prod.map (finRotate n) id) (finRotate n)
        (wheelWalk n (s ∘ finRotate n) (Sum.inr i))
    rw [wheelWalk_inr, wheelWalk_inr, Function.comp_apply]
    cases s (finRotate n i) <;> rfl

end Walk

/-- Rotating the state of a wheel does not change whether the boundary walk of its ribbon graph
has one cycle: the rotation of the wheel by one vertex carries the walk of the rotated state to
the walk of the state. -/
theorem wheelDiagram_forall_sameCycle_comp_finRotate (n : ℕ) (s : Fin n → Bool) :
    (∀ x y, ((wheelDiagram n).ribbonFace (s ∘ finRotate n)).SameCycle x y) ↔
      ∀ x y, ((wheelDiagram n).ribbonFace s).SameCycle x y := by
  let e : Equiv.Perm (HalfEdge (wheelDiagram n).V (wheelDiagram n).L) :=
    Equiv.sumCongr (Equiv.prodCongr (finRotate n) (Equiv.refl (Fin 3))) (finRotate n)
  have hconj : (wheelDiagram n).ribbonFace s =
      e * (wheelDiagram n).ribbonFace (s ∘ finRotate n) * e⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext x
    exact ((wheel_ribbonFace_apply n s _).trans (wheelWalk_rotate n s x)).trans
      (congrArg _ (wheel_ribbonFace_apply n (s ∘ finRotate n) x).symm)
  rw [hconj]
  constructor
  · intro h x y
    rw [Equiv.Perm.sameCycle_conj]
    exact h _ _
  · intro h x y
    have h1 := h (e x) (e y)
    rw [Equiv.Perm.sameCycle_conj] at h1
    simpa using h1

section FirstReturn

variable {G X : Type*}

/-- A first return after one step. -/
private theorem first_return_one (g : Equiv.Perm X) (Ψ : G → X) {p r : X} (h : g p = r) :
    ∃ N : ℕ, 0 < N ∧ (g ^ N) p = r ∧ ∀ i : ℕ, 0 < i → i < N → (g ^ i) p ∉ Set.range Ψ :=
  ⟨1, one_pos, by rw [pow_one, h], fun i h1 h2 => absurd h2 (by omega)⟩

/-- A first return through a point outside the range: one step more. -/
private theorem first_return_step (g : Equiv.Perm X) (Ψ : G → X) {p y r : X} (h : g p = y)
    (hy : y ∉ Set.range Ψ)
    (H : ∃ N : ℕ, 0 < N ∧ (g ^ N) y = r ∧ ∀ i : ℕ, 0 < i → i < N → (g ^ i) y ∉ Set.range Ψ) :
    ∃ N : ℕ, 0 < N ∧ (g ^ N) p = r ∧ ∀ i : ℕ, 0 < i → i < N → (g ^ i) p ∉ Set.range Ψ := by
  obtain ⟨N, hN, h1, h2⟩ := H
  refine ⟨N + 1, Nat.succ_pos N, ?_, fun i hi hi' => ?_⟩
  · rw [pow_succ, Equiv.Perm.mul_apply, h, h1]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ, Equiv.Perm.mul_apply, h]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [pow_zero]
      exact hy
    · exact h2 j hj (by omega)

/-- A point reached in one step from a point of a cycle lies on the cycle. -/
private theorem sameCycle_of_apply_eq {g : Equiv.Perm X} {a b c : X} (h : g.SameCycle a b)
    (hb : g b = c) : g.SameCycle a c :=
  hb ▸ Equiv.Perm.sameCycle_apply_right.2 h

end FirstReturn

section Values

/-- The value of the rotation of `Fin N`. -/
private theorem val_finRotate {N : ℕ} (v : Fin N) :
    (finRotate N v : ℕ) = if (v : ℕ) + 1 = N then 0 else (v : ℕ) + 1 := by
  rcases N with _ | M
  · exact v.elim0
  · rw [coe_finRotate]
    by_cases h : v = Fin.last M
    · rw [if_pos h, if_pos (by rw [h, Fin.val_last])]
    · rw [if_neg h, if_neg fun h' => h (Fin.ext (by rw [Fin.val_last]; omega))]

/-- The value of the inverse rotation of `Fin N`. -/
private theorem val_finRotate_symm {N : ℕ} (v : Fin N) :
    ((finRotate N).symm v : ℕ) = if (v : ℕ) = 0 then N - 1 else (v : ℕ) - 1 := by
  have hv := v.isLt
  have key : (finRotate N).symm v =
      ⟨if (v : ℕ) = 0 then N - 1 else (v : ℕ) - 1, by split_ifs <;> omega⟩ := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [val_finRotate]
    simp only
    split_ifs <;> omega
  rw [key]

/-- The state of a wheel with two more vertices in the state `false`, in terms of the
values of the indices. -/
private theorem snoc_snoc_apply {n : ℕ} (s : Fin n → Bool) (v : Fin (n + 2)) :
    (Fin.snoc (Fin.snoc s false : Fin (n + 1) → Bool) false : Fin (n + 2) → Bool) v =
      if h : (v : ℕ) < n then s ⟨v, h⟩ else false := by
  induction v using Fin.lastCases with
  | last => rw [Fin.snoc_last, dif_neg (by simp)]
  | cast v =>
    rw [Fin.snoc_castSucc]
    induction v using Fin.lastCases with
    | last => rw [Fin.snoc_last, dif_neg (by simp)]
    | cast v =>
      rw [Fin.snoc_castSucc, dif_pos (by simp)]
      rfl

end Values

/-- The state of a wheel with two more vertices, both in the state `false`. -/
private abbrev snocTwo {n : ℕ} (s : Fin n → Bool) : Fin (n + 2) → Bool :=
  Fin.snoc (Fin.snoc s false : Fin (n + 1) → Bool) false

/-- The half-edges of the wheel with `m + 1` vertices among those of the wheel with two more
vertices: the vertices and the legs keep their numbers. -/
private def wheelEmbed (m : ℕ) :
    HalfEdge (Fin (m + 1)) (Fin (m + 1)) → HalfEdge (Fin (m + 1 + 2)) (Fin (m + 1 + 2)) :=
  Sum.map (Prod.map (Fin.castAdd 2) id) (Fin.castAdd 2)

section Delete

variable (m : ℕ) (s : Fin (m + 1) → Bool)

/-- Different half-edges of the small wheel are different half-edges of the large one. -/
private theorem wheelEmbed_injective : Function.Injective (wheelEmbed m) :=
  Function.Injective.sumMap
    (Function.Injective.prodMap (Fin.castAdd_injective _ _) Function.injective_id)
    (Fin.castAdd_injective _ _)

/-- The half-edges at the two new vertices are not half-edges of the small wheel. -/
private theorem inl_notMem_range_wheelEmbed (v : Fin (m + 1 + 2)) (j : Fin 3)
    (hv : m + 1 ≤ (v : ℕ)) : Sum.inl (v, j) ∉ Set.range (wheelEmbed m) := by
  rintro ⟨⟨i, j'⟩ | i, hx⟩
  · have h1 : Fin.castAdd 2 i = v := congrArg Prod.fst (Sum.inl.inj hx)
    have h2 := congrArg Fin.val h1
    rw [Fin.val_castAdd] at h2
    have h3 := i.isLt
    omega
  · exact Sum.inr_ne_inl hx

/-- The two new legs are not half-edges of the small wheel. -/
private theorem inr_notMem_range_wheelEmbed (v : Fin (m + 1 + 2)) (hv : m + 1 ≤ (v : ℕ)) :
    Sum.inr v ∉ Set.range (wheelEmbed m) := by
  rintro ⟨⟨i, j'⟩ | i, hx⟩
  · exact Sum.inl_ne_inr hx
  · have h1 : Fin.castAdd 2 i = v := Sum.inr.inj hx
    have h2 := congrArg Fin.val h1
    rw [Fin.val_castAdd] at h2
    have h3 := i.isLt
    omega

/-- The next vertex of a vertex of the small wheel other than the last one is its next vertex
in the large wheel. -/
private theorem finRotate_castAdd_two (i : Fin (m + 1)) (hi : (i : ℕ) ≠ m) :
    finRotate (m + 1 + 2) (Fin.castAdd 2 i) = Fin.castAdd 2 (finRotate (m + 1) i) := by
  apply Fin.ext
  rw [val_finRotate, Fin.val_castAdd, Fin.val_castAdd, val_finRotate]
  have h1 := i.isLt
  split_ifs <;> omega

/-- The previous vertex of a vertex of the small wheel other than the first one is its previous
vertex in the large wheel. -/
private theorem finRotate_symm_castAdd_two (i : Fin (m + 1)) (hi : (i : ℕ) ≠ 0) :
    (finRotate (m + 1 + 2)).symm (Fin.castAdd 2 i) =
      Fin.castAdd 2 ((finRotate (m + 1)).symm i) := by
  apply Fin.ext
  rw [val_finRotate_symm, Fin.val_castAdd, Fin.val_castAdd, val_finRotate_symm]
  split_ifs <;> omega

/-- The vertices of the small wheel keep their states. -/
private theorem snocTwo_castAdd (i : Fin (m + 1)) : snocTwo s (Fin.castAdd 2 i) = s i := by
  rw [snocTwo, snoc_snoc_apply, dif_pos (by rw [Fin.val_castAdd]; exact i.isLt)]
  rfl

/-- The two new vertices are in the state `false`. -/
private theorem snocTwo_of_le (v : Fin (m + 1 + 2)) (hv : m + 1 ≤ (v : ℕ)) :
    snocTwo s v = false := by
  rw [snocTwo, snoc_snoc_apply, dif_neg (by omega)]

/-- Away from the new vertices the walk from a leg is the same in both wheels. -/
private theorem wheelWalk_embed_inr (i : Fin (m + 1)) :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inr (Fin.castAdd 2 i)) =
      wheelEmbed m (wheelWalk (m + 1) s (Sum.inr i)) := by
  rw [wheelWalk_inr, wheelWalk_inr, snocTwo_castAdd]
  cases s i <;> rfl

/-- Away from the new vertices the walk from a spoke slot is the same in both wheels. -/
private theorem wheelWalk_embed_zero (i : Fin (m + 1)) (hi : (i : ℕ) ≠ 0) :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (Fin.castAdd 2 i, 0)) =
      wheelEmbed m (wheelWalk (m + 1) s (Sum.inl (i, 0))) := by
  rw [wheelWalk_zero, wheelWalk_zero, finRotate_symm_castAdd_two m i hi]
  rfl

/-- Away from the new vertices the walk forwards is the same in both wheels. -/
private theorem wheelWalk_embed_one (i : Fin (m + 1)) (hi : (i : ℕ) ≠ m) :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (Fin.castAdd 2 i, 1)) =
      wheelEmbed m (wheelWalk (m + 1) s (Sum.inl (i, 1))) := by
  rw [wheelWalk_one, wheelWalk_one, finRotate_castAdd_two m i hi, snocTwo_castAdd]
  cases s (finRotate (m + 1) i) <;> rfl

/-- Away from the new vertices the walk backwards is the same in both wheels. -/
private theorem wheelWalk_embed_two (i : Fin (m + 1)) (hi : (i : ℕ) ≠ 0) :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (Fin.castAdd 2 i, 2)) =
      wheelEmbed m (wheelWalk (m + 1) s (Sum.inl (i, 2))) := by
  rw [wheelWalk_two, wheelWalk_two, finRotate_symm_castAdd_two m i hi, snocTwo_castAdd]
  cases s ((finRotate (m + 1)).symm i) <;> rfl

/-- From the spoke slot of the first vertex the walker goes to the second new leg. -/
private theorem wheelWalk_seam_zero₁ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (Fin.castAdd 2 0, 0)) =
      Sum.inr ⟨m + 2, by omega⟩ := by
  have e : (finRotate (m + 1 + 2)).symm (Fin.castAdd 2 (0 : Fin (m + 1))) =
      ⟨m + 2, by omega⟩ := Fin.ext (by rw [val_finRotate_symm]; simp)
  rw [wheelWalk_zero, e]

/-- From the second new leg the walker goes backwards from the second new vertex. -/
private theorem wheelWalk_seam_zero₂ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inr ⟨m + 2, by omega⟩) =
      Sum.inl (⟨m + 2, by omega⟩, 2) := by
  rw [wheelWalk_inr, snocTwo_of_le m s _ (by simp), if_neg Bool.false_ne_true]

/-- Walking backwards from the second new vertex the walker leaves at the first new vertex. -/
private theorem wheelWalk_seam_zero₃ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (⟨m + 2, by omega⟩, 2)) =
      Sum.inl (⟨m + 1, by omega⟩, 0) := by
  have e : (finRotate (m + 1 + 2)).symm ⟨m + 2, by omega⟩ = ⟨m + 1, by omega⟩ :=
    Fin.ext (by rw [val_finRotate_symm]; simp)
  rw [wheelWalk_two, e, snocTwo_of_le m s _ (by simp), if_neg Bool.false_ne_true]

/-- From the spoke slot of the first new vertex the walker goes to the leg to which it goes
from the spoke slot of the first vertex in the small wheel. -/
private theorem wheelWalk_seam_zero₄ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (⟨m + 1, by omega⟩, 0)) =
      wheelEmbed m (wheelWalk (m + 1) s (Sum.inl (0, 0))) := by
  have e : (finRotate (m + 1 + 2)).symm ⟨m + 1, by omega⟩ =
      Fin.castAdd 2 ((finRotate (m + 1)).symm 0) :=
    Fin.ext (by rw [val_finRotate_symm, Fin.val_castAdd, val_finRotate_symm]; simp)
  rw [wheelWalk_zero, wheelWalk_zero, e]
  rfl

/-- Walking forwards from the last vertex the walker passes the first new vertex. -/
private theorem wheelWalk_seam_one₁ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (Fin.castAdd 2 (Fin.last m), 1)) =
      Sum.inl (⟨m + 1, by omega⟩, 1) := by
  have e : finRotate (m + 1 + 2) (Fin.castAdd 2 (Fin.last m)) = ⟨m + 1, by omega⟩ :=
    Fin.ext (by rw [val_finRotate]; simp)
  rw [wheelWalk_one, e, snocTwo_of_le m s _ (by simp), if_neg Bool.false_ne_true]

/-- Walking forwards from the first new vertex the walker passes the second new vertex. -/
private theorem wheelWalk_seam_one₂ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (⟨m + 1, by omega⟩, 1)) =
      Sum.inl (⟨m + 2, by omega⟩, 1) := by
  have e : finRotate (m + 1 + 2) ⟨m + 1, by omega⟩ = ⟨m + 2, by omega⟩ :=
    Fin.ext (by rw [val_finRotate]; simp)
  rw [wheelWalk_one, e, snocTwo_of_le m s _ (by simp), if_neg Bool.false_ne_true]

/-- Walking forwards from the second new vertex the walker does what it does from the last
vertex in the small wheel. -/
private theorem wheelWalk_seam_one₃ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (⟨m + 2, by omega⟩, 1)) =
      wheelEmbed m (wheelWalk (m + 1) s (Sum.inl (Fin.last m, 1))) := by
  have e : finRotate (m + 1 + 2) ⟨m + 2, by omega⟩ =
      Fin.castAdd 2 (finRotate (m + 1) (Fin.last m)) :=
    Fin.ext (by rw [val_finRotate, Fin.val_castAdd, val_finRotate]; simp)
  rw [wheelWalk_one, wheelWalk_one, e, snocTwo_castAdd]
  cases s (finRotate (m + 1) (Fin.last m)) <;> rfl

/-- Walking backwards from the first vertex the walker leaves at the second new vertex. -/
private theorem wheelWalk_seam_two₁ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (Fin.castAdd 2 0, 2)) =
      Sum.inl (⟨m + 2, by omega⟩, 0) := by
  have e : (finRotate (m + 1 + 2)).symm (Fin.castAdd 2 (0 : Fin (m + 1))) =
      ⟨m + 2, by omega⟩ := Fin.ext (by rw [val_finRotate_symm]; simp)
  rw [wheelWalk_two, e, snocTwo_of_le m s _ (by simp), if_neg Bool.false_ne_true]

/-- From the spoke slot of the second new vertex the walker goes to the first new leg. -/
private theorem wheelWalk_seam_two₂ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (⟨m + 2, by omega⟩, 0)) =
      Sum.inr ⟨m + 1, by omega⟩ := by
  have e : (finRotate (m + 1 + 2)).symm ⟨m + 2, by omega⟩ = ⟨m + 1, by omega⟩ :=
    Fin.ext (by rw [val_finRotate_symm]; simp)
  rw [wheelWalk_zero, e]

/-- From the first new leg the walker goes backwards from the first new vertex. -/
private theorem wheelWalk_seam_two₃ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inr ⟨m + 1, by omega⟩) =
      Sum.inl (⟨m + 1, by omega⟩, 2) := by
  rw [wheelWalk_inr, snocTwo_of_le m s _ (by simp), if_neg Bool.false_ne_true]

/-- Walking backwards from the first new vertex the walker does what it does from the first
vertex in the small wheel. -/
private theorem wheelWalk_seam_two₄ :
    wheelWalk (m + 1 + 2) (snocTwo s) (Sum.inl (⟨m + 1, by omega⟩, 2)) =
      wheelEmbed m (wheelWalk (m + 1) s (Sum.inl (0, 2))) := by
  have e : (finRotate (m + 1 + 2)).symm ⟨m + 1, by omega⟩ =
      Fin.castAdd 2 ((finRotate (m + 1)).symm 0) :=
    Fin.ext (by rw [val_finRotate_symm, Fin.val_castAdd, val_finRotate_symm]; simp)
  rw [wheelWalk_two, wheelWalk_two, e, snocTwo_castAdd]
  cases s ((finRotate (m + 1)).symm 0) <;> rfl

end Delete

/-- Two adjacent vertices in the state `false` can be deleted from a wheel without changing
whether the boundary walk of its ribbon graph has one cycle: the walk of the small wheel is the
first-return map of the walk of the large wheel, which passes the two new vertices at three
places. -/
theorem wheelDiagram_forall_sameCycle_snoc_snoc (n : ℕ) (hn : 1 ≤ n) (s : Fin n → Bool) :
    (∀ x y, ((wheelDiagram (n + 2)).ribbonFace
        (Fin.snoc (Fin.snoc s false : Fin (n + 1) → Bool) false)).SameCycle x y) ↔
      ∀ x y, ((wheelDiagram n).ribbonFace s).SameCycle x y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hg : ∀ y : HalfEdge (Fin (m + 1 + 2)) (Fin (m + 1 + 2)),
      (wheelDiagram (m + 1 + 2)).ribbonFace (snocTwo s) y =
        wheelWalk (m + 1 + 2) (snocTwo s) y := wheel_ribbonFace_apply _ _
  have hf := wheel_ribbonFace_apply (m + 1) s
  -- the walker passes the two new vertices from the spoke slot of the first vertex,
  have hz₁ := (hg _).trans (wheelWalk_seam_zero₁ m s)
  have hz₂ := (hg _).trans (wheelWalk_seam_zero₂ m s)
  have hz₃ := (hg _).trans (wheelWalk_seam_zero₃ m s)
  have hz₄ := (hg _).trans (wheelWalk_seam_zero₄ m s)
  -- forwards from the last vertex,
  have ho₁ := (hg _).trans (wheelWalk_seam_one₁ m s)
  have ho₂ := (hg _).trans (wheelWalk_seam_one₂ m s)
  have ho₃ := (hg _).trans (wheelWalk_seam_one₃ m s)
  -- and backwards from the first vertex
  have ht₁ := (hg _).trans (wheelWalk_seam_two₁ m s)
  have ht₂ := (hg _).trans (wheelWalk_seam_two₂ m s)
  have ht₃ := (hg _).trans (wheelWalk_seam_two₃ m s)
  have ht₄ := (hg _).trans (wheelWalk_seam_two₄ m s)
  refine Equiv.Perm.forall_sameCycle_iff_of_first_return ((wheelDiagram (m + 1)).ribbonFace s)
    ((wheelDiagram (m + 1 + 2)).ribbonFace (snocTwo s)) (wheelEmbed m) (wheelEmbed_injective m)
    ?_ ?_
  · have key : ∀ x : HalfEdge (Fin (m + 1)) (Fin (m + 1)), ∃ N : ℕ, 0 < N ∧
        ((wheelDiagram (m + 1 + 2)).ribbonFace (snocTwo s) ^ N) (wheelEmbed m x) =
          wheelEmbed m (wheelWalk (m + 1) s x) ∧
        ∀ i : ℕ, 0 < i → i < N →
          ((wheelDiagram (m + 1 + 2)).ribbonFace (snocTwo s) ^ i) (wheelEmbed m x) ∉
            Set.range (wheelEmbed m) := by
      rintro (⟨i, j⟩ | i)
      · fin_cases j
        · by_cases hi : (i : ℕ) = 0
          · obtain rfl : i = 0 := Fin.ext hi
            exact first_return_step _ _ hz₁ (inr_notMem_range_wheelEmbed m _ (by simp))
              (first_return_step _ _ hz₂ (inl_notMem_range_wheelEmbed m _ _ (by simp))
                (first_return_step _ _ hz₃ (inl_notMem_range_wheelEmbed m _ _ (by simp))
                  (first_return_one _ _ hz₄)))
          · exact first_return_one _ _ ((hg _).trans (wheelWalk_embed_zero m s i hi))
        · by_cases hi : (i : ℕ) = m
          · obtain rfl : i = Fin.last m := Fin.ext hi
            exact first_return_step _ _ ho₁ (inl_notMem_range_wheelEmbed m _ _ (by simp))
              (first_return_step _ _ ho₂ (inl_notMem_range_wheelEmbed m _ _ (by simp))
                (first_return_one _ _ ho₃))
          · exact first_return_one _ _ ((hg _).trans (wheelWalk_embed_one m s i hi))
        · by_cases hi : (i : ℕ) = 0
          · obtain rfl : i = 0 := Fin.ext hi
            exact first_return_step _ _ ht₁ (inl_notMem_range_wheelEmbed m _ _ (by simp))
              (first_return_step _ _ ht₂ (inr_notMem_range_wheelEmbed m _ (by simp))
                (first_return_step _ _ ht₃ (inl_notMem_range_wheelEmbed m _ _ (by simp))
                  (first_return_one _ _ ht₄)))
          · exact first_return_one _ _ ((hg _).trans (wheelWalk_embed_two m s i hi))
      · exact first_return_one _ _ ((hg _).trans (wheelWalk_embed_inr m s i))
    intro x
    obtain ⟨N, h1, h2, h3⟩ := key x
    exact ⟨N, h1, h2.trans (congrArg (wheelEmbed m) (hf x).symm), h3⟩
  · -- every half-edge at a new vertex lies on one of the three passages
    have sz₁ := sameCycle_of_apply_eq (Equiv.Perm.SameCycle.refl _ _) hz₁
    have sz₂ := sameCycle_of_apply_eq sz₁ hz₂
    have sz₃ := sameCycle_of_apply_eq sz₂ hz₃
    have so₁ := sameCycle_of_apply_eq (Equiv.Perm.SameCycle.refl _ _) ho₁
    have so₂ := sameCycle_of_apply_eq so₁ ho₂
    have st₁ := sameCycle_of_apply_eq (Equiv.Perm.SameCycle.refl _ _) ht₁
    have st₂ := sameCycle_of_apply_eq st₁ ht₂
    have st₃ := sameCycle_of_apply_eq st₂ ht₃
    have cov : ∀ y : HalfEdge (Fin (m + 1 + 2)) (Fin (m + 1 + 2)),
        ∃ x : HalfEdge (Fin (m + 1)) (Fin (m + 1)),
          ((wheelDiagram (m + 1 + 2)).ribbonFace (snocTwo s)).SameCycle (wheelEmbed m x) y := by
      rintro (⟨⟨v, hv'⟩, j⟩ | ⟨v, hv'⟩)
      · by_cases hv : v < m + 1
        · exact ⟨Sum.inl (⟨v, hv⟩, j), Equiv.Perm.SameCycle.refl _ _⟩
        · rcases (by omega : v = m + 1 ∨ v = m + 2) with rfl | rfl
          · fin_cases j
            · exact ⟨Sum.inl (0, 0), sz₃⟩
            · exact ⟨Sum.inl (Fin.last m, 1), so₁⟩
            · exact ⟨Sum.inl (0, 2), st₃⟩
          · fin_cases j
            · exact ⟨Sum.inl (0, 2), st₁⟩
            · exact ⟨Sum.inl (Fin.last m, 1), so₂⟩
            · exact ⟨Sum.inl (0, 0), sz₂⟩
      · by_cases hv : v < m + 1
        · exact ⟨Sum.inr ⟨v, hv⟩, Equiv.Perm.SameCycle.refl _ _⟩
        · rcases (by omega : v = m + 1 ∨ v = m + 2) with rfl | rfl
          · exact ⟨Sum.inl (0, 2), st₂⟩
          · exact ⟨Sum.inl (0, 0), sz₁⟩
    exact cov

end Jacobi
