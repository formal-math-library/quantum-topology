import Canon.Lemmas.Jacobi.SupportSpace

/-!
# Reversing a component of the support of a chord diagram

For a chord diagram `D` with support a 1-manifold and a component `c` of the support,
`D.reverseAt c` is the diagram in which the orientation of `c` is reversed: the univalent vertices
on `c` are met in the opposite order. The diagram `(-1) ^ m • D.reverseAt c`, where `m` is the
number of the univalent vertices on `c`, respects the identification of diagrams and the relations
AS, IHX and STU; these are the lemmas under the orientation-reversal map
`Jacobi.SupportSpace.reversal`.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X : Type}

/-- Two chord diagrams with the same vertices, the same dashed graph and the same lists of
univalent vertices are equal. -/
theorem mk_congr_legs (V L : Type) [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) {legs legs' : X → List L} (e : ∀ x, legs x = legs' x)
    (h₁ : ∀ x, (legs x).Nodup) (h₂ : ∀ x y, x ≠ y → (legs x).Disjoint (legs y))
    (h₃ : ∀ l, ∃ x, l ∈ legs x) (h₁' : ∀ x, (legs' x).Nodup)
    (h₂' : ∀ x y, x ≠ y → (legs' x).Disjoint (legs' y)) (h₃' : ∀ l, ∃ x, l ∈ legs' x) :
    (mk V L G legs h₁ h₂ h₃ : ListedDiagram X) = mk V L G legs' h₁' h₂' h₃' := by
  obtain rfl : legs = legs' := funext e
  rfl

/-- Identified chord diagrams have as many univalent vertices on each component. -/
theorem length_legs_eq_of_iso {closed : X → Bool} {D E : ListedDiagram X} (h : Iso closed D E)
    (x : X) : (E.legs x).length = (D.legs x).length := by
  obtain ⟨f, g, -, hl⟩ := h
  have hx := hl x
  split_ifs at hx with hc
  · rw [hx.perm.length_eq, List.length_map]
  · rw [hx, List.length_map]

/-- Merging two univalent vertices removes the second of them from the lists. -/
theorem length_legs_fuse_add_count (D : ListedDiagram X) {p q : D.L} (hpq : p ≠ q) (x : X) :
    ((D.fuse p q hpq).legs x).length + (D.legs x).count q = (D.legs x).length := by
  change ((D.legs x).filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q})
    else none).length + _ = _
  induction D.legs x with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = q
    · rw [List.filterMap_cons_none (dif_neg (not_not.mpr ha)), ha, List.count_cons_self,
        List.length_cons, ← add_assoc, ih]
    · rw [List.filterMap_cons_some (dif_pos ha), List.count_cons_of_ne ha, List.length_cons,
        List.length_cons, add_right_comm, ih]

/-- Merging two univalent vertices of a component leaves the other components as long. -/
theorem length_legs_fuse_of_ne (D : ListedDiagram X) {x y : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) (hxy : y ≠ x) :
    ((D.fuse p q hpq).legs y).length = (D.legs y).length := by
  have hq : q ∈ D.legs x := by rw [hl]; simp
  have h := D.length_legs_fuse_add_count hpq y
  rwa [List.count_eq_zero_of_not_mem fun hy => D.legs_disjoint y x hxy hy hq, add_zero] at h

/-- Merging two univalent vertices of a component makes its list one shorter. -/
theorem length_legs_fuse_self (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    ((D.fuse p q hpq).legs x).length + 1 = (D.legs x).length := by
  have hq : q ∈ D.legs x := by rw [hl]; simp
  have h := D.length_legs_fuse_add_count hpq x
  rwa [List.count_eq_one_of_mem (D.legs_nodup x) hq] at h

/-- When two univalent vertices `p`, `q` that follow each other on a component exchange their
places, the lists from which `q` is removed do not change. -/
theorem filterMap_map_swap (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) (y : X) :
    ((D.legs y).map (Equiv.swap p q)).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)
      = (D.legs y).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) := by
  have hfix : ∀ l : List D.L, p ∉ l → q ∉ l → l.map (Equiv.swap p q) = l := by
    intro l hp hq
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun a ha => ?_
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ ha)) (fun h => hq (h ▸ ha))
  have hp : p ∈ D.legs x := by rw [hl]; simp
  have hq : q ∈ D.legs x := by rw [hl]; simp
  by_cases hxy : y = x
  · subst hxy
    have hnd := D.legs_nodup y
    rw [hl] at hnd ⊢
    have h1 : p ∉ l₁ ∧ q ∉ l₁ := by
      have := List.disjoint_of_nodup_append hnd
      exact ⟨fun h => this h (by simp), fun h => this h (by simp)⟩
    have hnd' := (List.nodup_append.mp hnd).2.1
    have h2 : p ∉ l₂ ∧ q ∉ l₂ := by
      rw [List.nodup_cons, List.nodup_cons] at hnd'
      exact ⟨fun h => hnd'.1 (by simp [h]), fun h => hnd'.2.1 h⟩
    rw [List.map_append, List.map_cons, List.map_cons, hfix l₁ h1.1 h1.2, hfix l₂ h2.1 h2.2,
      Equiv.swap_apply_left, Equiv.swap_apply_right, List.filterMap_append,
      List.filterMap_append, List.filterMap_cons_none (dif_neg (not_not.mpr rfl)),
      List.filterMap_cons_some (dif_pos hpq), List.filterMap_cons_some (dif_pos hpq),
      List.filterMap_cons_none (dif_neg (not_not.mpr rfl))]
  · rw [hfix _ (fun h => D.legs_disjoint y x hxy h hp) (fun h => D.legs_disjoint y x hxy h hq)]

variable [DecidableEq X]

/-- The chord diagram in which the orientation of the component `c` of the support is reversed:
the univalent vertices on `c` are met in the opposite order; the dashed graph and the lists on
the other components are unchanged. -/
def reverseAt (D : ListedDiagram X) (c : X) : ListedDiagram X :=
  D.withLegs (fun x => if x = c then (D.legs x).reverse else D.legs x) fun x => by
    split_ifs
    · exact List.reverse_perm _
    · exact List.Perm.refl _

theorem legs_reverseAt (D : ListedDiagram X) (c x : X) :
    (D.reverseAt c).legs x = if x = c then (D.legs x).reverse else D.legs x :=
  rfl

theorem legs_reverseAt_self (D : ListedDiagram X) (c : X) :
    (D.reverseAt c).legs c = (D.legs c).reverse :=
  if_pos rfl

theorem legs_reverseAt_of_ne (D : ListedDiagram X) {c x : X} (h : x ≠ c) :
    (D.reverseAt c).legs x = D.legs x :=
  if_neg h

/-- Reversing a component keeps the number of the univalent vertices on each component. -/
theorem length_legs_reverseAt (D : ListedDiagram X) (c x : X) :
    ((D.reverseAt c).legs x).length = (D.legs x).length := by
  change (if x = c then (D.legs x).reverse else D.legs x).length = (D.legs x).length
  split_ifs
  · exact List.length_reverse
  · rfl

/-- Reversing a component on which the univalent vertices read the same in both directions, as
when there is at most one, gives the diagram back. -/
theorem reverseAt_eq_self (D : ListedDiagram X) {c : X} (h : (D.legs c).reverse = D.legs c) :
    D.reverseAt c = D :=
  mk_congr_legs D.V D.L D.graph (fun x => by
    split_ifs with hx
    · rw [hx, h]
    · rfl) _ _ _ D.legs_nodup D.legs_disjoint D.legs_cover

/-- Reversing a component twice gives the diagram back. -/
theorem reverseAt_reverseAt (D : ListedDiagram X) (c : X) : (D.reverseAt c).reverseAt c = D :=
  mk_congr_legs D.V D.L D.graph (fun x => by
    change (if x = c then (if x = c then (D.legs x).reverse else D.legs x).reverse
      else if x = c then (D.legs x).reverse else D.legs x) = D.legs x
    split_ifs
    · exact List.reverse_reverse _
    · rfl) _ _ _ D.legs_nodup D.legs_disjoint D.legs_cover

/-- Reversing two components in either order gives the same diagram. -/
theorem reverseAt_comm (D : ListedDiagram X) (c c' : X) :
    (D.reverseAt c).reverseAt c' = (D.reverseAt c').reverseAt c :=
  mk_congr_legs D.V D.L D.graph (fun x => by
    change (if x = c' then (if x = c then (D.legs x).reverse else D.legs x).reverse
        else if x = c then (D.legs x).reverse else D.legs x)
      = (if x = c then (if x = c' then (D.legs x).reverse else D.legs x).reverse
        else if x = c' then (D.legs x).reverse else D.legs x)
    split_ifs <;> rfl) _ _ _ _ _ _

/-- Reversing a component keeps the degree. -/
theorem degree_reverseAt (D : ListedDiagram X) (c : X) : (D.reverseAt c).degree = D.degree :=
  rfl

/-- Reversing a component respects the identification of diagrams. -/
theorem iso_reverseAt {closed : X → Bool} {D E : ListedDiagram X} (h : Iso closed D E) (c : X) :
    Iso closed (D.reverseAt c) (E.reverseAt c) := by
  obtain ⟨f, g, hG, hl⟩ := h
  refine ⟨f, g, hG, fun x => ?_⟩
  have hx := hl x
  change if closed x then
      (if x = c then (E.legs x).reverse else E.legs x).IsRotated
        ((if x = c then (D.legs x).reverse else D.legs x).map g)
    else (if x = c then (E.legs x).reverse else E.legs x)
      = (if x = c then (D.legs x).reverse else D.legs x).map g
  by_cases hxc : x = c
  · rw [if_pos hxc, if_pos hxc, List.map_reverse]
    split_ifs with hc
    · rw [if_pos hc] at hx
      exact hx.reverse
    · rw [if_neg hc] at hx
      rw [hx]
  · rw [if_neg hxc, if_neg hxc]
    exact hx

theorem reverseAt_swapSlots (D : ListedDiagram X) (c : X) (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).reverseAt c = (D.reverseAt c).swapSlots v i j :=
  rfl

theorem reverseAt_ihxH (D : ListedDiagram X) (c : X) (v w : D.V) :
    (D.ihxH v w).reverseAt c = (D.reverseAt c).ihxH v w :=
  rfl

theorem reverseAt_ihxX (D : ListedDiagram X) (c : X) (v w : D.V) :
    (D.ihxX v w).reverseAt c = (D.reverseAt c).ihxX v w :=
  rfl

/-- Reversing a component commutes with a renaming of the univalent vertices. -/
theorem reverseAt_permLegs (D : ListedDiagram X) (c : X) (σ : Equiv.Perm D.L) :
    (D.permLegs σ).reverseAt c = (D.reverseAt c).permLegs σ :=
  mk_congr_legs D.V D.L D.graph (fun x => by
    change (if x = c then ((D.legs x).map σ).reverse else (D.legs x).map σ)
      = (if x = c then (D.legs x).reverse else D.legs x).map σ
    split_ifs
    · rw [List.map_reverse]
    · rfl) _ _ _ _ _ _

/-- Reversing a component commutes with merging two univalent vertices of another one. -/
theorem reverseAt_fuse (D : ListedDiagram X) (c : X) {p q : D.L} (hpq : p ≠ q) :
    (D.fuse p q hpq).reverseAt c = (D.reverseAt c).fuse p q hpq :=
  mk_congr_legs (Option D.V) {l : D.L // l ≠ q} (D.fuse p q hpq).graph (fun x => by
    change (if x = c then ((D.fuse p q hpq).legs x).reverse else (D.fuse p q hpq).legs x)
      = (if x = c then (D.legs x).reverse else D.legs x).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)
    split_ifs
    · rw [List.filterMap_reverse]
      rfl
    · rfl) _ _ _ _ _ _

/-- For two univalent vertices `p`, `q` that follow each other on the reversed component, the
merged diagram, reversed, is the diagram in which `p` and `q` are exchanged, reversed, and then
merged. -/
theorem reverseAt_fuse_self (D : ListedDiagram X) {c : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs c = l₁ ++ p :: q :: l₂) :
    (D.fuse p q hpq).reverseAt c = ((D.permLegs (Equiv.swap p q)).reverseAt c).fuse p q hpq :=
  mk_congr_legs (Option D.V) {l : D.L // l ≠ q} (D.fuse p q hpq).graph (fun x => by
    change (if x = c then ((D.fuse p q hpq).legs x).reverse else (D.fuse p q hpq).legs x)
      = (if x = c then ((D.legs x).map (Equiv.swap p q)).reverse
          else (D.legs x).map (Equiv.swap p q)).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)
    split_ifs
    · rw [List.filterMap_reverse, D.filterMap_map_swap hpq hl]
      rfl
    · rw [D.filterMap_map_swap hpq hl]
      rfl) _ _ _ _ _ _

omit [DecidableEq X] in
/-- Exchanging two univalent vertices twice gives the diagram back. -/
theorem permLegs_swap_permLegs_swap (D : ListedDiagram X) (p q : D.L) :
    (D.permLegs (Equiv.swap p q)).permLegs (Equiv.swap p q) = D :=
  mk_congr_legs D.V D.L D.graph (fun x => by
    change ((D.legs x).map (Equiv.swap p q)).map (Equiv.swap p q) = D.legs x
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (D.legs x)]
    exact List.map_congr_left fun a _ => Equiv.swap_apply_self p q a) _ _ _
    D.legs_nodup D.legs_disjoint D.legs_cover

end ListedDiagram

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X] {closed : X → Bool}

/-- The signed reversed diagram has the same class for identified diagrams. -/
theorem reversalTerm_iso (c : X) {D E : ListedDiagram X} (h : ListedDiagram.Iso closed D E) :
    (-1 : k) ^ (E.legs c).length • of k closed (E.reverseAt c)
      = (-1 : k) ^ (D.legs c).length • of k closed (D.reverseAt c) := by
  rw [length_legs_eq_of_iso h, of_iso (iso_reverseAt h c)]

/-- The signed reversed diagram changes sign with the cyclic order at a trivalent vertex. -/
theorem reversalTerm_swapSlots (c : X) (D : ListedDiagram X) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) :
    (-1 : k) ^ ((D.swapSlots v i j).legs c).length • of k closed ((D.swapSlots v i j).reverseAt c)
      = - ((-1 : k) ^ (D.legs c).length • of k closed (D.reverseAt c)) := by
  have h := of_swapSlots (k := k) (closed := closed) (D.reverseAt c) v hij
  rw [← smul_neg, ← h]
  rfl

/-- The signed reversed diagrams satisfy the relation IHX. -/
theorem reversalTerm_ihx (c : X) (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    (-1 : k) ^ (D.legs c).length • of k closed (D.reverseAt c)
      = (-1 : k) ^ ((D.ihxH v w).legs c).length • of k closed ((D.ihxH v w).reverseAt c)
        - (-1 : k) ^ ((D.ihxX v w).legs c).length • of k closed ((D.ihxX v w).reverseAt c) := by
  have h := of_ihx (k := k) (closed := closed) (D.reverseAt c) hvw hD
  rw [h, smul_sub]
  rfl

/-- The signed reversed diagrams satisfy the relation STU: on the reversed component the two
univalent vertices are met in the other order, which the sign makes up for. -/
theorem reversalTerm_stu (c : X) (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    (-1 : k) ^ ((D.fuse p q hpq).legs c).length • of k closed ((D.fuse p q hpq).reverseAt c)
      = (-1 : k) ^ (D.legs c).length • of k closed (D.reverseAt c)
        - (-1 : k) ^ ((D.permLegs (Equiv.swap p q)).legs c).length
          • of k closed ((D.permLegs (Equiv.swap p q)).reverseAt c) := by
  have hU : ((D.permLegs (Equiv.swap p q)).legs c).length = (D.legs c).length :=
    List.length_map _
  rw [hU, ← smul_sub]
  by_cases hxc : x = c
  · subst hxc
    have hlen := D.length_legs_fuse_self hpq hl
    have hl' : ((D.permLegs (Equiv.swap p q)).reverseAt x).legs x
        = (l₂.map (Equiv.swap p q)).reverse ++ p :: q :: (l₁.map (Equiv.swap p q)).reverse := by
      rw [legs_reverseAt_self]
      change ((D.legs x).map (Equiv.swap p q)).reverse = _
      rw [hl]
      simp
    have h1 := of_stu (k := k) (closed := closed)
      ((D.permLegs (Equiv.swap p q)).reverseAt x) hpq hl'
    have h2 : ((D.permLegs (Equiv.swap p q)).reverseAt x).permLegs (Equiv.swap p q)
        = D.reverseAt x :=
      (reverseAt_permLegs (D.permLegs (Equiv.swap p q)) x (Equiv.swap p q)).symm.trans
        (congrArg (fun E => E.reverseAt x) (D.permLegs_swap_permLegs_swap p q))
    rw [h2, ← reverseAt_fuse_self D hpq hl] at h1
    rw [h1, ← hlen, pow_succ, mul_smul, neg_one_smul, neg_sub]
  · have hlen := D.length_legs_fuse_of_ne hpq hl (Ne.symm hxc)
    have hl' : (D.reverseAt c).legs x = l₁ ++ p :: q :: l₂ := by
      rw [legs_reverseAt_of_ne D hxc, hl]
    rw [hlen, reverseAt_fuse, of_stu (D.reverseAt c) hpq hl', reverseAt_permLegs]
    rfl

end SupportSpace

end Jacobi
