/-
The link picture with a small zigzag inserted in an edge.
-/
import Canon.Lemmas.Kontsevich.Link.Order
import Canon.Lemmas.Kontsevich.Invariance.ZigzagRegroup

/-!
# The link picture with a zigzag

At the birth of two critical points a short piece of an edge `e₀` of a link picture is replaced
by a zigzag.  The underlying picture is the picture with a zigzag of the knot case
(`Kontsevich.Invariance.Picture.zigzag`): it has two more edges, the edges `e₀`, `e₀ + 1`,
`e₀ + 2` being the three branches of the zigzag.  The new edges lie on the component of `e₀`,
and in the cyclic order of that component the three edges of the zigzag take the place of `e₀`.

## Main definitions

* `Kontsevich.LinkInvariance.zigOrder`: the edges of the picture with a zigzag over an edge of
  the picture.
* `LinkPicture.zigComp`, `LinkPicture.zigList`, `LinkPicture.zigRank`, `LinkPicture.zigSucc`:
  the components, the lists of the components, the places and the next edges of the link picture
  with a zigzag; they do not depend on the size and the place of the zigzag.
* `Kontsevich.LinkInvariance.LinkPicture.zigzag`: the link picture with a zigzag.

## Main results

* `LinkPicture.mem_zigList`, `LinkPicture.nodup_zigList`: the lists of the components of the
  link picture with a zigzag.
* `LinkPicture.zigSucc_zigEdge_zero`, `LinkPicture.zigSucc_zigEdge_one`,
  `LinkPicture.zigSucc_zigLift`: the next edge in the link picture with a zigzag.
* `LinkPicture.zigCollapse_zigSucc`, `LinkPicture.zigUp_zigSucc`,
  `LinkPicture.eq_zigSucc_of_zigCollapse_eq`: consecutive edges with and without the zigzag.
-/

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {c k : ℕ}

/-! ### Cyclic permutations of concatenated lists -/

section formPerm

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- In a list without repetition the cyclic permutation of the list sends an element to the one
that follows it. -/
theorem formPerm_apply_of_eq_append {L P S : List β} {x y : β} (hL : L.Nodup)
    (h : L = P ++ x :: y :: S) : L.formPerm x = y := by
  subst h
  have h1 := List.formPerm_apply_lt_getElem (P ++ x :: y :: S) hL P.length (by simp)
  have h2 : (P ++ x :: y :: S)[P.length]'(by simp) = x := by simp
  have h3 : (P ++ x :: y :: S)[P.length + 1]'(by simp) = y := by
    rw [List.getElem_append_right (by omega)]
    simp
  rw [h2, h3] at h1
  exact h1

/-- The cyclic permutation of a list sends its last element to its first element. -/
theorem formPerm_apply_of_eq_cons_of_eq_append {L F G : List β} {x y : β} (h : L = x :: G)
    (h' : L = F ++ [y]) : L.formPerm y = x := by
  subst h
  have h1 := List.formPerm_apply_getLast x G
  have h2 : (x :: G).getLast (List.cons_ne_nil x G) = y := by
    simp only [h']
    simp
  rw [h2] at h1
  exact h1

omit [DecidableEq α] in
/-- In a concatenation of blocks without repetition the cyclic permutation sends an element of
a block to the one that follows it in the block. -/
theorem formPerm_flatMap_of_eq_append (f : α → List β) {l : List α}
    (hL : (l.flatMap f).Nodup) {a : α} (ha : a ∈ l) {F G : List β} {y y' : β}
    (h : f a = F ++ y :: y' :: G) : (l.flatMap f).formPerm y = y' := by
  obtain ⟨P, S, rfl⟩ := List.append_of_mem ha
  refine formPerm_apply_of_eq_append (P := P.flatMap f ++ F) (S := G ++ S.flatMap f) hL ?_
  rw [List.flatMap_append, List.flatMap_cons, h]
  simp only [List.append_assoc, List.cons_append]

/-- In a concatenation of blocks without repetition the cyclic permutation sends the last
element of a block to the first element of the next block. -/
theorem formPerm_flatMap_getLast (f : α → List β) {l : List α} (hl : l.Nodup)
    (hL : (l.flatMap f).Nodup) {a : α} (ha : a ∈ l) {F G : List β} {y x : β}
    (hy : f a = F ++ [y]) (hx : f (l.formPerm a) = x :: G) :
    (l.flatMap f).formPerm y = x := by
  obtain ⟨P, S, rfl⟩ := List.append_of_mem ha
  cases S with
  | cons a' S' =>
    have h1 : (P ++ a :: a' :: S').formPerm a = a' := formPerm_apply_of_eq_append hl rfl
    rw [h1] at hx
    refine formPerm_apply_of_eq_append (P := P.flatMap f ++ F) (S := G ++ S'.flatMap f) hL ?_
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, hy, hx]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  | nil =>
    cases P with
    | cons a' P' =>
      have h1 : (a' :: P' ++ [a]).formPerm a = a' :=
        formPerm_apply_of_eq_cons_of_eq_append (G := P' ++ [a]) (F := a' :: P') rfl rfl
      rw [h1] at hx
      refine formPerm_apply_of_eq_cons_of_eq_append (G := G ++ P'.flatMap f ++ F ++ [y])
        (F := x :: G ++ P'.flatMap f ++ F) ?_ ?_
      · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, hx, hy]
        simp only [List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append]
      · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, hx, hy]
        simp only [List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append]
    | nil =>
      have h1 : ([] ++ [a] : List α).formPerm a = a := by simp
      rw [h1] at hx
      refine formPerm_apply_of_eq_cons_of_eq_append (G := G) (F := F) ?_ ?_
      · simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hx]
      · simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hy]

end formPerm

/-! ### The edges over an edge -/

/-- The edges of the curve with a zigzag on the edge `e₀` that lie over the edge `e` of the
curve, in the order in which the curve runs through them: the three edges of the zigzag over
`e₀`, and one edge over any other edge. -/
def zigOrder (e₀ e : Fin c) : List (Fin (c + 2)) :=
  if e = e₀ then [zigEdge e₀ 0, zigEdge e₀ 1, zigEdge e₀ 2] else [zigLift e₀ false e]

/-- An edge over an edge of the curve comes from that edge. -/
theorem zigCollapse_zigLift (e₀ : Fin c) (t : Bool) (e : Fin c) :
    zigCollapse e₀ (zigLift e₀ t e) = e := by
  have he := e.2
  have he₀ := e₀.2
  apply Fin.ext
  simp only [zigLift, val_zigCollapse]
  cases t <;> simp only [Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> omega

/-- The edges over `e₀` at the two ends of the zigzag. -/
theorem zigLift_self (e₀ : Fin c) (t : Bool) :
    zigLift e₀ t e₀ = if t then zigEdge e₀ 2 else zigEdge e₀ 0 := by
  apply Fin.ext
  cases t <;> simp [zigLift, zigEdge]

/-- Over an edge other than `e₀` there is one edge. -/
theorem zigLift_of_ne (e₀ : Fin c) (t : Bool) {e : Fin c} (he : e ≠ e₀) :
    zigLift e₀ t e = zigLift e₀ false e := by
  have he' : (e : ℕ) ≠ e₀ := fun h => he (Fin.ext h)
  apply Fin.ext
  simp only [zigLift]
  split_ifs <;> omega

/-- An edge of the curve with a zigzag that is not one of the three edges of the zigzag is the
edge over the edge from which it comes. -/
theorem zigLift_zigCollapse (e₀ : Fin c) (t : Bool) {x : Fin (c + 2)} (hx : ¬InZig e₀ x) :
    zigLift e₀ t (zigCollapse e₀ x) = x := by
  have hx2 := x.2
  have he₀ := e₀.2
  unfold InZig at hx
  apply Fin.ext
  simp only [zigLift, val_zigCollapse]
  split_ifs <;> omega

/-- The three edges of the zigzag come from the edge `e₀`. -/
theorem zigCollapse_zigEdge (e₀ : Fin c) (i : Fin 3) : zigCollapse e₀ (zigEdge e₀ i) = e₀ := by
  have hi := i.2
  exact (zigCollapse_eq_self_iff e₀ _).2 ⟨Nat.le_add_right _ _, by simp only [zigEdge]; omega⟩

/-- The first edge of the zigzag has the direction of the edge `e₀`. -/
theorem zigUp_zigEdge_zero (up : Fin c → Bool) (e₀ : Fin c) :
    zigUp up e₀ (zigEdge e₀ 0) = up e₀ := by
  rw [zigUp_of_ne up e₀ (by simp [zigEdge]), zigCollapse_zigEdge]

/-- The middle edge of the zigzag runs against the edge `e₀`. -/
theorem zigUp_zigEdge_one (up : Fin c → Bool) (e₀ : Fin c) :
    zigUp up e₀ (zigEdge e₀ 1) = !up e₀ := by
  unfold zigUp
  rw [if_pos (by simp [zigEdge])]

/-- The last edge of the zigzag has the direction of the edge `e₀`. -/
theorem zigUp_zigEdge_two (up : Fin c → Bool) (e₀ : Fin c) :
    zigUp up e₀ (zigEdge e₀ 2) = up e₀ := by
  rw [zigUp_of_ne up e₀ (by simp [zigEdge]), zigCollapse_zigEdge]

/-- The edges over an edge of the curve are the edges that come from it. -/
theorem mem_zigOrder {e₀ e : Fin c} {x : Fin (c + 2)} :
    x ∈ zigOrder e₀ e ↔ zigCollapse e₀ x = e := by
  unfold zigOrder
  by_cases he : e = e₀
  · rw [if_pos he, he, zigCollapse_eq_self_iff]
    unfold InZig
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, zigEdge, Fin.val_zero,
      Fin.val_one, Fin.val_two, add_zero]
    omega
  · rw [if_neg he, List.mem_singleton]
    constructor
    · rintro rfl
      exact zigCollapse_zigLift e₀ false e
    · rintro rfl
      have hx : ¬InZig e₀ x := fun h => he ((zigCollapse_eq_self_iff e₀ x).2 h)
      exact (zigLift_zigCollapse e₀ false hx).symm

/-- The list of the edges over an edge has no repetition. -/
theorem nodup_zigOrder (e₀ e : Fin c) : (zigOrder e₀ e).Nodup := by
  unfold zigOrder
  split_ifs
  · simp [Fin.ext_iff, zigEdge]
  · exact List.nodup_singleton _

/-- The list of the edges over an edge begins with the edge over its beginning. -/
theorem zigOrder_eq_cons (e₀ e : Fin c) :
    ∃ G, zigOrder e₀ e = zigLift e₀ false e :: G := by
  unfold zigOrder
  by_cases he : e = e₀
  · rw [if_pos he, he, zigLift_self]
    exact ⟨_, rfl⟩
  · rw [if_neg he]
    exact ⟨_, rfl⟩

/-- The list of the edges over an edge ends with the edge over its end. -/
theorem zigOrder_eq_append (e₀ e : Fin c) :
    ∃ F, zigOrder e₀ e = F ++ [zigLift e₀ true e] := by
  unfold zigOrder
  by_cases he : e = e₀
  · rw [if_pos he, he, zigLift_self]
    exact ⟨[zigEdge e₀ 0, zigEdge e₀ 1], rfl⟩
  · rw [if_neg he, zigLift_of_ne e₀ true he]
    exact ⟨[], rfl⟩

/-- The lists of the edges over the edges of a list without repetition, one after the other,
form a list without repetition. -/
theorem nodup_flatMap_zigOrder (e₀ : Fin c) {l : List (Fin c)} (hl : l.Nodup) :
    (l.flatMap (zigOrder e₀)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => nodup_zigOrder e₀ e, hl.imp ?_⟩
  intro e e' hne
  rw [Function.onFun, List.disjoint_left]
  intro x hx hx'
  exact hne ((mem_zigOrder.1 hx).symm.trans (mem_zigOrder.1 hx'))

/-- An edge lies over one of the edges of a list if and only if it comes from an edge of the
list. -/
theorem mem_flatMap_zigOrder {e₀ : Fin c} {l : List (Fin c)} {x : Fin (c + 2)} :
    x ∈ l.flatMap (zigOrder e₀) ↔ zigCollapse e₀ x ∈ l := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hx⟩
    rwa [mem_zigOrder.1 hx]
  · exact fun h => ⟨_, h, mem_zigOrder.2 rfl⟩

namespace LinkPicture

variable (M : LinkPicture k)

/-- The component of an edge of the link picture with a zigzag on the edge `e₀`: the component
of the edge from which it comes. -/
def zigComp (e₀ : Fin M.c) (x : Fin (M.c + 2)) : Fin k :=
  M.comp (zigCollapse e₀ x)

/-- The list of the edges of a component of the link picture with a zigzag on the edge `e₀`, in
the cyclic order of the component: the edges over the edges of the component, one after the
other. -/
def zigList (e₀ : Fin M.c) (i : Fin k) : List (Fin (M.c + 2)) :=
  (M.order i).flatMap (zigOrder e₀)

/-- The place of an edge of the link picture with a zigzag on the edge `e₀` in the list of its
component. -/
def zigRank (e₀ : Fin M.c) (x : Fin (M.c + 2)) : ℕ :=
  (M.zigList e₀ (M.zigComp e₀ x)).idxOf x

/-- The edge after an edge of the link picture with a zigzag on the edge `e₀`, in the cyclic
order of its component. -/
def zigSucc (e₀ : Fin M.c) (x : Fin (M.c + 2)) : Fin (M.c + 2) :=
  (M.zigList e₀ (M.zigComp e₀ x)).formPerm x

/-- The link picture with a zigzag of size `ε`: the edge `e₀` of the link picture `M`, which
near the height `h₁` is the straight line `t ↦ z₀ + w * (t - h₁)`, is replaced at the heights
within `ε` of `h₁` by a scaled copy of the zigzag of the profile `Z`.  The underlying picture
is the picture with a zigzag of the underlying picture of `M`; its edges `e₀`, `e₀ + 1`,
`e₀ + 2` are the three branches of the zigzag, they lie on the component of `e₀`, and in the
list of that component they take the place of `e₀`, in this order. -/
noncomputable def zigzag (Z : ZigzagProfile) (e₀ : Fin M.c) (h₁ : ℝ) (z₀ w : ℂ) (ε : ℝ) :
    LinkPicture k :=
  { M.toPicture.zigzag Z e₀ h₁ z₀ w ε with
    comp := M.zigComp e₀
    order := M.zigList e₀ }

variable (Z : ZigzagProfile) (e₀ : Fin M.c) (h₁ : ℝ) (z₀ w : ℂ) (ε : ℝ)

variable {M}

section order

variable (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
include hmem

/-- In the link picture with a zigzag the list of a component consists of the edges of the
component. -/
theorem mem_zigList (x : Fin (M.c + 2)) (i : Fin k) :
    x ∈ M.zigList e₀ i ↔ M.zigComp e₀ x = i := by
  unfold zigList zigComp
  rw [mem_flatMap_zigOrder]
  exact hmem _ _

variable (hnd : ∀ i, (M.order i).Nodup)
include hnd

omit hmem in
/-- In the link picture with a zigzag no list of edges repeats an edge. -/
theorem nodup_zigList (i : Fin k) : (M.zigList e₀ i).Nodup :=
  nodup_flatMap_zigOrder e₀ (hnd i)

/-- In the link picture with a zigzag the middle edge of the zigzag follows its first edge. -/
theorem zigSucc_zigEdge_zero : M.zigSucc e₀ (zigEdge e₀ 0) = zigEdge e₀ 1 := by
  unfold zigSucc zigComp
  rw [zigCollapse_zigEdge]
  refine formPerm_flatMap_of_eq_append (zigOrder e₀) (nodup_flatMap_zigOrder e₀ (hnd _))
    (mem_order_comp hmem e₀) (F := []) (G := [zigEdge e₀ 2]) ?_
  unfold zigOrder
  rw [if_pos rfl]
  rfl

/-- In the link picture with a zigzag the last edge of the zigzag follows its middle edge. -/
theorem zigSucc_zigEdge_one : M.zigSucc e₀ (zigEdge e₀ 1) = zigEdge e₀ 2 := by
  unfold zigSucc zigComp
  rw [zigCollapse_zigEdge]
  refine formPerm_flatMap_of_eq_append (zigOrder e₀) (nodup_flatMap_zigOrder e₀ (hnd _))
    (mem_order_comp hmem e₀) (F := [zigEdge e₀ 0]) (G := []) ?_
  unfold zigOrder
  rw [if_pos rfl]
  rfl

/-- In the link picture with a zigzag the edge after the edge over the end of an edge `e` is the
edge over the beginning of the edge after `e`. -/
theorem zigSucc_zigLift (e : Fin M.c) :
    M.zigSucc e₀ (zigLift e₀ true e) = zigLift e₀ false (M.succ e) := by
  unfold zigSucc zigComp
  rw [zigCollapse_zigLift]
  obtain ⟨F, hF⟩ := zigOrder_eq_append e₀ e
  obtain ⟨G, hG⟩ := zigOrder_eq_cons e₀ (M.succ e)
  exact formPerm_flatMap_getLast (zigOrder e₀) (hnd _) (nodup_flatMap_zigOrder e₀ (hnd _))
    (mem_order_comp hmem e) hF hG

/-- Away from the first two edges of the zigzag, the edge after an edge of the link picture with
a zigzag comes from the edge after the edge from which it comes. -/
theorem zigCollapse_zigSucc {x : Fin (M.c + 2)} (h0 : (x : ℕ) ≠ e₀) (h1 : (x : ℕ) ≠ e₀ + 1) :
    zigCollapse e₀ (M.zigSucc e₀ x) = M.succ (zigCollapse e₀ x) := by
  have hx : x = zigLift e₀ true (zigCollapse e₀ x) := by
    by_cases hz : InZig e₀ x
    · rw [(zigCollapse_eq_self_iff e₀ x).2 hz, zigLift_self, if_pos rfl]
      unfold InZig at hz
      exact Fin.ext (by simp only [zigEdge, Fin.val_two]; omega)
    · exact (zigLift_zigCollapse e₀ true hz).symm
  conv_lhs => rw [hx]
  rw [zigSucc_zigLift e₀ hmem hnd, zigCollapse_zigLift]

omit hnd in
/-- Passing to the next edge in the link picture with a zigzag is injective. -/
theorem zigSucc_injective : Function.Injective (M.zigSucc e₀) := by
  intro x y h
  have hx : M.zigSucc e₀ x ∈ M.zigList e₀ (M.zigComp e₀ x) :=
    List.formPerm_apply_mem_of_mem ((mem_zigList e₀ hmem x _).2 rfl)
  have hy : M.zigSucc e₀ y ∈ M.zigList e₀ (M.zigComp e₀ y) :=
    List.formPerm_apply_mem_of_mem ((mem_zigList e₀ hmem y _).2 rfl)
  rw [h] at hx
  have hc : M.zigComp e₀ x = M.zigComp e₀ y :=
    ((mem_zigList e₀ hmem _ _).1 hx).symm.trans ((mem_zigList e₀ hmem _ _).1 hy)
  unfold zigSucc at h
  rw [hc] at h
  exact (Equiv.injective _) h

/-- The directions of the edges of the link picture with a zigzag alternate along the components
if those of the link picture do. -/
theorem zigUp_zigSucc (hup : ∀ e, M.up (M.succ e) = !M.up e) (x : Fin (M.c + 2)) :
    zigUp M.up e₀ (M.zigSucc e₀ x) = !zigUp M.up e₀ x := by
  by_cases h0 : (x : ℕ) = e₀
  · have hx : x = zigEdge e₀ 0 := Fin.ext (by simp [zigEdge, h0])
    rw [hx, zigSucc_zigEdge_zero e₀ hmem hnd, zigUp_zigEdge_zero, zigUp_zigEdge_one]
  · by_cases h1 : (x : ℕ) = e₀ + 1
    · have hx : x = zigEdge e₀ 1 := Fin.ext (by simp [zigEdge, h1])
      rw [hx, zigSucc_zigEdge_one e₀ hmem hnd, zigUp_zigEdge_one, Bool.not_not,
        zigUp_zigEdge_two]
    · have h2 : ((M.zigSucc e₀ x : Fin (M.c + 2)) : ℕ) ≠ e₀ + 1 := by
        intro h
        have hs : M.zigSucc e₀ x = zigEdge e₀ 1 := Fin.ext (by simp [zigEdge, h])
        rw [← zigSucc_zigEdge_zero e₀ hmem hnd] at hs
        rw [zigSucc_injective e₀ hmem hs] at h0
        exact h0 (by simp [zigEdge])
      rw [zigUp_of_ne M.up e₀ h1, zigUp_of_ne M.up e₀ h2,
        zigCollapse_zigSucc e₀ hmem hnd h0 h1, hup]

/-- Two edges of the link picture with a zigzag that meet the zigzag at most in the end edge
number `κ` and come from two consecutive edges of the link picture are consecutive, unless the
critical point between the two edges of the link picture is the end of the edge `e₀` on the side
of the other end edge of the zigzag. -/
theorem eq_zigSucc_of_zigCollapse_eq {κ : ℕ} {a b : Fin (M.c + 2)}
    (ha : InZig e₀ a → (a : ℕ) = κ) (hb : InZig e₀ b → (b : ℕ) = κ)
    (hab : zigCollapse e₀ b = M.succ (zigCollapse e₀ a))
    (h1 : κ = e₀ + 2 → M.succ (zigCollapse e₀ a) ≠ e₀)
    (h2 : κ = e₀ → zigCollapse e₀ a ≠ e₀) (hκ : κ = e₀ ∨ κ = e₀ + 2) :
    b = M.zigSucc e₀ a := by
  -- the edge `a` lies over the end of the edge from which it comes
  have ha' : a = zigLift e₀ true (zigCollapse e₀ a) := by
    by_cases hz : InZig e₀ a
    · have hc := (zigCollapse_eq_self_iff e₀ a).2 hz
      have hκ2 : κ = e₀ + 2 := hκ.resolve_left fun h => h2 h hc
      rw [hc, zigLift_self, if_pos rfl]
      exact Fin.ext (by simp only [zigEdge, Fin.val_two]; rw [ha hz, hκ2])
    · exact (zigLift_zigCollapse e₀ true hz).symm
  -- the edge `b` lies over the beginning of the edge from which it comes
  have hb' : b = zigLift e₀ false (zigCollapse e₀ b) := by
    by_cases hz : InZig e₀ b
    · have hc := (zigCollapse_eq_self_iff e₀ b).2 hz
      have hκ0 : κ = e₀ := hκ.resolve_right fun h => h1 h (by rw [← hab, hc])
      rw [hc, zigLift_self, if_neg (by simp)]
      exact Fin.ext (by simp only [zigEdge, Fin.val_zero, add_zero]; rw [hb hz, hκ0])
    · exact (zigLift_zigCollapse e₀ false hz).symm
  rw [hb', hab]
  conv_rhs => rw [ha']
  rw [zigSucc_zigLift e₀ hmem hnd]

end order

end LinkPicture

end LinkInvariance

end Kontsevich
