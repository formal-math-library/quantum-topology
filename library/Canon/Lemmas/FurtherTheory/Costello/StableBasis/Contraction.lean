/-
Contracting an edge at a disc with at most two slots.
-/
import Canon.Lemmas.FurtherTheory.Costello.StableBasis.Plug

/-!
# Contraction of an edge at a small disc

`contract d a t y f` is the function on lists that takes out the disc with the slots `a` and `t` and
the edge between `a` and `y`, puts `t` in place of `y` and applies `f`; it is zero where a component
loses a dimension.  It has the signs of changes of representative if `f` has.

## Main definitions

* `FurtherTheory.Costello.contract`: the contraction of an edge at a disc with at most two slots.
-/

universe u

namespace FurtherTheory.Costello

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u} {α β : OpenClosedBoundary L} {Q : Type*} [AddCommGroup Q] {d : ℤ} {n : ℕ}
variable {y : ℕ} {t : List ℕ}

open Classical in
/-- The value after putting `t` in place of `y`, zero if a component loses a dimension. -/
noncomputable def plugged (d : ℤ) (y : ℕ) (t : List ℕ) (f : CellList α β → Q) (l : CellList α β) :
    Q :=
  if ∀ x ∈ l, (plug y t x).degree d = x.degree d then f (l.map (plug y t)) else 0

/-- Putting a slot in place of another, or forgetting it, keeps the signs. -/
theorem IsKoszul.plugged (ht : t.length ≤ 1) {f : CellList α β → Q} (hf : IsKoszul d n f) :
    IsKoszul d n (plugged d y t f) where
  exchange pre post x z h := by
    have e : (∀ u ∈ pre ++ x :: z :: post, (plug y t u).degree d = u.degree d) ↔
        ∀ u ∈ pre ++ z :: x :: post, (plug y t u).degree d = u.degree d := by
      simp only [mem_append, mem_cons]
      exact forall_congr' fun u => by tauto
    unfold Costello.plugged
    by_cases hc : ∀ u ∈ pre ++ x :: z :: post, (plug y t u).degree d = u.degree d
    · rw [if_pos hc, if_pos (e.1 hc), map_append, map_cons, map_cons,
        hf.exchange _ _ _ _ (by simpa using h), hc x (by simp), hc z (by simp)]
      simp
    · rw [if_neg hc, if_neg (mt e.2 hc), smul_zero]
  rotate pre post q v h := by
    have e₀ : (plug y t (disc (q :: v) : Item α β)).degree d =
          (disc (q :: v) : Item α β).degree d ↔
        (plug y t (disc (v ++ [q]) : Item α β)).degree d =
          (disc (v ++ [q]) : Item α β).degree d := by
      rcases eq_or_ne v [] with rfl | hv
      · rfl
      · have := length_pos_iff.2 hv
        rw [plug_disc (by simpa using hv), plug_disc (by simpa using hv), substWord_cons,
          substWord_append, substWord_cons]
        simp [degree, cellDim, detCount, substWord, add_comm]
    have e : (∀ u ∈ pre ++ disc (q :: v) :: post, (plug y t u).degree d = u.degree d) ↔
        ∀ u ∈ pre ++ disc (v ++ [q]) :: post, (plug y t u).degree d = u.degree d := by
      simp only [mem_append, mem_cons, or_imp, forall_and, forall_eq, e₀]
    unfold Costello.plugged
    by_cases hc : ∀ u ∈ pre ++ disc (q :: v) :: post, (plug y t u).degree d = u.degree d
    · rw [if_pos hc, if_pos (e.1 hc), map_append, map_cons, map_append, map_cons]
      have hd := hc (disc (q :: v)) (by simp)
      rcases eq_or_ne v [] with rfl | hv
      · simp
      · have := length_pos_iff.2 hv
        have hl := length_substWord_le (y := y) ht v
        have hs : substWord y t [q] = [] ∨ ∃ r, substWord y t [q] = [r] := by
          have := length_substWord_le (y := y) ht [q]
          rw [← length_eq_zero_iff, ← length_eq_one_iff]
          simp at this
          omega
        have hc' : substWord y t (q :: v) = substWord y t [q] ++ substWord y t v :=
          substWord_append [q] v
        rw [plug_disc (by simpa using hv), hc'] at hd ⊢
        rw [plug_disc (by simpa using hv), substWord_append]
        rcases hs with hs | ⟨r, hs⟩ <;>
          simp only [hs, degree, cellDim, detCount, nil_append, append_nil, singleton_append,
            length_cons] at hd ⊢
        · rw [show v.length + 1 - 3 = 0 by omega]
          simp
        · rw [hf.rotate _ _ _ _ (by simpa using h),
            show ((substWord y t v).length + 1 - 3) = v.length + 1 - 3 by omega]
    · rw [if_neg hc, if_neg (mt e.2 hc), smul_zero]
  reverse pre post a b h := by
    have e : (∀ u ∈ pre ++ edge a b :: post, (plug y t u).degree d = u.degree d) ↔
        ∀ u ∈ pre ++ edge b a :: post, (plug y t u).degree d = u.degree d := by
      simp only [mem_append, mem_cons, or_imp, forall_and, forall_eq]
      rfl
    unfold Costello.plugged
    by_cases hc : ∀ u ∈ pre ++ edge a b :: post, (plug y t u).degree d = u.degree d
    · rw [if_pos hc, if_pos (e.1 hc), map_append, map_cons, map_append, map_cons]
      exact hf.reverse _ _ _ _ (by simpa using h)
    · rw [if_neg hc, if_neg (mt e.2 hc), smul_zero]

/-- No component loses a dimension if one slot takes the place of another. -/
theorem plugged_single (b : ℕ) (f : CellList α β → Q) (R : CellList α β) :
    plugged d y [b] f R = f (R.map (plug y [b])) :=
  if_pos fun x _ => degree_plug_single b x

open Classical in
/-- One on the disc with the slots `a` and `t`, in any order. -/
noncomputable def atDisc (a : ℕ) (t : List ℕ) : Item α β → ℤ
  | disc w => if (w.map Prod.fst).Perm (a :: t) then 1 else 0
  | _ => 0

/-- One on the edge from `y` to `a`, the sign of the reversal on the edge from `a` to `y`. -/
def atEdge (d : ℤ) (y a : ℕ) : Item α β → ℤ
  | edge u v => if u = y ∧ v = a then 1 else if u = a ∧ v = y then (d.negOnePow : ℤ) else 0
  | _ => 0

/-- Contract the edge between `y` and the slot `a` of the disc with the slots `a` and `t`. -/
noncomputable def contract (d : ℤ) (a : ℕ) (t : List ℕ) (y : ℕ) (f : CellList α β → Q) :
    CellList α β → Q :=
  takeOut d (atDisc a t) (takeOut d (atEdge d y a) (plugged d y t f))

/-- Contractions keep the signs. -/
theorem IsKoszul.contract {a : ℕ} (ht : t.length ≤ 1) (hy : y ≠ a) {f : CellList α β → Q}
    (hf : IsKoszul d n f) : IsKoszul d (n + 2) (contract d a t y f) := by
  refine IsKoszul.takeOut ?_ ?_ ?_ (IsKoszul.takeOut ?_ ?_ ?_ (hf.plugged ht))
  · intro x hx
    cases x with
    | disc w =>
      have : (w.map Prod.fst).Perm (a :: t) := by
        by_contra h
        exact hx (by simp [atDisc, h])
      have := this.length_eq
      simp at this
      simp [degree, cellDim, detCount, show w.length - 3 = 0 by omega]
    | _ => exact absurd rfl hx
  · intro q v
    by_cases h : ((q :: v).map Prod.fst).Perm (a :: t)
    · have h' : ((v ++ [q]).map Prod.fst).Perm (a :: t) :=
        ((perm_append_singleton q v).map _).trans h
      have := h.length_eq
      simp at this
      simp only [atDisc, if_pos h, if_pos h', show v.length + 1 - 3 = 0 by omega]
      simp
    · have h' : ¬ ((v ++ [q]).map Prod.fst).Perm (a :: t) := fun h' =>
        h (((perm_append_singleton q v).map _).symm.trans h')
      simp only [atDisc, if_neg h, if_neg h', mul_zero]
  · intro u v
    simp [atDisc]
  · intro x hx
    cases x with
    | edge u v => exact ⟨-d, by simp [degree, cellDim, detCount]; ring⟩
    | _ => exact absurd rfl hx
  · intro q v
    simp [atEdge]
  · intro u v
    have h1 : (d.negOnePow : ℤ) * d.negOnePow = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    by_cases h : u = y ∧ v = a
    · obtain ⟨rfl, rfl⟩ := h
      simp [atEdge, hy, hy.symm, h1]
    · by_cases h' : u = a ∧ v = y
      · obtain ⟨rfl, rfl⟩ := h'
        simp [atEdge, hy, hy.symm]
      · simp only [atEdge, if_neg h, if_neg h', if_neg fun e => h (And.symm e),
          if_neg fun e => h' (And.symm e), mul_zero]

/-- The contraction of an edge in front. -/
theorem contract_eq {a : ℕ} {w : List (ℕ × Option L)} {R : CellList α β}
    (hw : (w.map Prod.fst).Perm (a :: t)) (hs : a ∉ CellList.slots R)
    (he : a ∉ R.flatMap ends) (f : CellList α β → Q) :
    contract d a t y f (disc w :: edge y a :: R) = plugged d y t f R := by
  have h₁ : ∀ x ∈ R, atDisc (α := α) (β := β) a t x = 0 := fun x hx => by
    cases x with
    | disc v =>
      exact if_neg fun h => hs (mem_slots hx (h.mem_iff.2 mem_cons_self))
    | _ => rfl
  have h₂ : ∀ x ∈ R, atEdge (α := α) (β := β) d y a x = 0 := fun x hx => by
    cases x with
    | edge u v =>
      rw [atEdge, if_neg, if_neg] <;> rintro ⟨rfl, rfl⟩ <;>
        exact he (mem_flatMap.2 ⟨_, hx, by simp [ends]⟩)
    | _ => rfl
  have h₃ : ∀ x ∈ edge y a :: R, atDisc (α := α) (β := β) a t x = 0 := by
    simpa only [mem_cons, forall_eq_or_imp] using ⟨rfl, h₁⟩
  rw [contract, takeOut, takeOut_eq_zero (φ := atDisc a t) h₃, takeOut, takeOut_eq_zero h₂]
  simp [atDisc, atEdge, hw]

end FurtherTheory.Costello
