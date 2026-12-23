import Canon.Lemmas.Jacobi.SupportReverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Doubling a component of the support of a chord diagram

For a chord diagram `D` with support a 1-manifold with components `X`, a component `c` and a set
`A` of univalent vertices, `D.split c A` is the diagram with the same dashed graph on the support
in which `c` is replaced by two copies of itself, labelled `some c` and `none`: the univalent
vertices on `c` that belong to `A` stay on the first copy, the others go to the second copy, in the
same order. The sum of these diagrams over all sets `A` of univalent vertices on `c` respects the
identification of diagrams and the relations AS, IHX and STU; these are the lemmas under the
doubling map `Jacobi.SupportSpace.doubling`.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X : Type} [DecidableEq X]

/-- The kinds of the components of the support in which the component `c` is doubled: the
components `some x` are those of the given support, and the second copy `none` of `c` is a circle
exactly when `c` is. -/
def doubledClosed (closed : X → Bool) (c : X) : Option X → Bool
  | some x => closed x
  | none => closed c

/-- The chord diagram on the support in which the component `c` is doubled, with the dashed graph
of `D`: the univalent vertices on `c` that belong to `A` lie on the first copy `some c`, the
others on the second copy `none`, in the order in which they were met along `c`; the univalent
vertices on the other components stay in place. -/
def split (D : ListedDiagram X) (c : X) (A : Finset D.L) : ListedDiagram (Option X) :=
  .ofNames D.names
    (graph := D.graph)
    (legs := fun
      | some x => if x = c then (D.legs x).filter (· ∈ A) else D.legs x
      | none => (D.legs c).filter (· ∉ A))
    (legs_nodup := by
      rintro (_ | x)
      · exact (D.legs_nodup c).filter _
      · change (if x = c then (D.legs x).filter (· ∈ A) else D.legs x).Nodup
        split_ifs
        · exact (D.legs_nodup x).filter _
        · exact D.legs_nodup x)
    (legs_disjoint := by
      have hsub : ∀ x, ∀ a ∈ (if x = c then (D.legs x).filter (· ∈ A) else D.legs x),
          a ∈ D.legs x := by
        intro x a ha
        split_ifs at ha
        · exact List.mem_of_mem_filter ha
        · exact ha
      have hmix : ∀ x, ∀ a ∈ (if x = c then (D.legs x).filter (· ∈ A) else D.legs x),
          a ∈ (D.legs c).filter (· ∉ A) → False := by
        intro x a ha hb
        by_cases hx : x = c
        · rw [if_pos hx] at ha
          have h1 : a ∈ A := by simpa using (List.mem_filter.mp ha).2
          have h2 : a ∉ A := by simpa using (List.mem_filter.mp hb).2
          exact h2 h1
        · rw [if_neg hx] at ha
          exact D.legs_disjoint x c hx ha (List.mem_of_mem_filter hb)
      rintro (_ | x) (_ | y) hxy a ha hb
      · exact hxy rfl
      · exact hmix y a hb ha
      · exact hmix x a ha hb
      · exact D.legs_disjoint x y (fun h => hxy (congrArg some h)) (hsub x a ha) (hsub y a hb))
    (legs_cover := fun l => by
      obtain ⟨x, hx⟩ := D.legs_cover l
      by_cases hxc : x = c
      · by_cases hl : l ∈ A
        · refine ⟨some x, ?_⟩
          change l ∈ (if x = c then (D.legs x).filter (· ∈ A) else D.legs x)
          rw [if_pos hxc]
          exact List.mem_filter.mpr ⟨hx, by simpa using hl⟩
        · exact ⟨none, List.mem_filter.mpr ⟨hxc ▸ hx, by simpa using hl⟩⟩
      · refine ⟨some x, ?_⟩
        change l ∈ (if x = c then (D.legs x).filter (· ∈ A) else D.legs x)
        rw [if_neg hxc]
        exact hx)

theorem legs_split_some (D : ListedDiagram X) (c : X) (A : Finset D.L) (x : X) :
    (D.split c A).legs (some x) = if x = c then (D.legs x).filter (· ∈ A) else D.legs x :=
  rfl

theorem legs_split_some_self (D : ListedDiagram X) (c : X) (A : Finset D.L) :
    (D.split c A).legs (some c) = (D.legs c).filter (· ∈ A) :=
  if_pos rfl

theorem legs_split_some_of_ne (D : ListedDiagram X) {c x : X} (A : Finset D.L) (h : x ≠ c) :
    (D.split c A).legs (some x) = D.legs x :=
  if_neg h

theorem legs_split_none (D : ListedDiagram X) (c : X) (A : Finset D.L) :
    (D.split c A).legs none = (D.legs c).filter (· ∉ A) :=
  rfl

/-- Doubling a component keeps the degree. -/
theorem degree_split (D : ListedDiagram X) (c : X) (A : Finset D.L) :
    (D.split c A).degree = D.degree :=
  rfl

/-- Lists that differ by a rotation still do so after the entries are filtered. -/
theorem isRotated_filter {α : Type*} {l l' : List α} (h : l.IsRotated l') (P : α → Bool) :
    (l.filter P).IsRotated (l'.filter P) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
  have h2 : l.filter P = (l.take (n % l.length)).filter P ++ (l.drop (n % l.length)).filter P := by
    rw [← List.filter_append, List.take_append_drop]
  rw [h2]
  exact List.isRotated_append

/-- Doubling a component respects the identification of diagrams: the set of the univalent
vertices that stay on the first copy is carried along. -/
theorem iso_split {closed : X → Bool} {D E : ListedDiagram X} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hG : E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g))
    (hl : ∀ x, if closed x then (E.legs x).IsRotated ((D.legs x).map g)
      else E.legs x = (D.legs x).map g) (c : X) (A : Finset D.L) :
    Iso (doubledClosed closed c) (D.split c A) (E.split c (A.map g.toEmbedding)) := by
  have key : ∀ (x : X) (P : E.L → Bool) (Q : D.L → Bool), (∀ a, P (g a) = Q a) →
      if closed x then ((E.legs x).filter P).IsRotated (((D.legs x).filter Q).map g)
      else (E.legs x).filter P = ((D.legs x).filter Q).map g := by
    intro x P Q hPQ
    have hx := hl x
    have e : ((D.legs x).map g).filter P = ((D.legs x).filter Q).map g := by
      rw [List.filter_map]
      congr 1
      exact List.filter_congr fun a _ => hPQ a
    split_ifs with hc
    · rw [if_pos hc] at hx
      rw [← e]
      exact isRotated_filter hx P
    · rw [if_neg hc] at hx
      rw [hx, e]
  refine ⟨f, g, hG, ?_⟩
  rintro (_ | x)
  · exact key c _ _ fun a => by simp
  · change if closed x then
        (if x = c then (E.legs x).filter (· ∈ A.map g.toEmbedding) else E.legs x).IsRotated
          ((if x = c then (D.legs x).filter (· ∈ A) else D.legs x).map g)
      else (if x = c then (E.legs x).filter (· ∈ A.map g.toEmbedding) else E.legs x)
        = (if x = c then (D.legs x).filter (· ∈ A) else D.legs x).map g
    by_cases hxc : x = c
    · rw [if_pos hxc, if_pos hxc]
      exact key x _ _ fun a => by simp
    · rw [if_neg hxc, if_neg hxc]
      exact hl x

theorem split_swapSlots (D : ListedDiagram X) (c : X) (A : Finset D.L) (v : D.V)
    (i j : Fin 3) : (D.swapSlots v i j).split c A = (D.split c A).swapSlots v i j :=
  rfl

theorem split_ihxH (D : ListedDiagram X) (c : X) (A : Finset D.L) (v w : D.V) :
    (D.ihxH v w).split c A = (D.split c A).ihxH v w :=
  rfl

theorem split_ihxX (D : ListedDiagram X) (c : X) (A : Finset D.L) (v w : D.V) :
    (D.ihxX v w).split c A = (D.split c A).ihxX v w :=
  rfl

/-- Doubling a component commutes with a renaming of the univalent vertices that keeps the set
of those that stay on the first copy. -/
theorem split_permLegs (D : ListedDiagram X) (c : X) (A : Finset D.L) (σ : Equiv.Perm D.L)
    (hA : ∀ l, σ l ∈ A ↔ l ∈ A) :
    (D.permLegs σ).split c A = (D.split c A).permLegs σ := by
  have h1 : ∀ l : List D.L, (l.map σ).filter (· ∈ A) = (l.filter (· ∈ A)).map σ := fun l => by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun a _ => by simp [hA a]
  have h2 : ∀ l : List D.L, (l.map σ).filter (· ∉ A) = (l.filter (· ∉ A)).map σ := fun l => by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun a _ => by simp [hA a]
  refine mk_congr_legs D.V D.L D.graph ?_ _ _ _ _ _ _
  rintro (_ | x)
  · exact h2 _
  · change (if x = c then ((D.legs x).map σ).filter (· ∈ A) else (D.legs x).map σ)
      = (if x = c then (D.legs x).filter (· ∈ A) else D.legs x).map σ
    split_ifs
    · exact h1 _
    · rfl

/-- Removing `q` from a list commutes with keeping the entries that satisfy a condition. -/
theorem filter_filterMap_ne {α : Type*} [DecidableEq α] (q : α) (P : α → Bool)
    (P' : {a : α // a ≠ q} → Bool) (hP : ∀ a : {a : α // a ≠ q}, P' a = P a.1) (l : List α) :
    (l.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none).filter P'
      = (l.filter P).filterMap
        (fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = q
    · rw [List.filterMap_cons_none (dif_neg (not_not.mpr ha)), ih]
      by_cases hPa : P a = true
      · rw [List.filter_cons_of_pos hPa, List.filterMap_cons_none (dif_neg (not_not.mpr ha))]
      · rw [List.filter_cons_of_neg hPa]
    · rw [List.filterMap_cons_some (dif_pos ha)]
      by_cases hPa : P a = true
      · rw [List.filter_cons_of_pos (by rw [hP]; exact hPa), List.filter_cons_of_pos hPa,
          List.filterMap_cons_some (dif_pos ha), ih]
      · rw [List.filter_cons_of_neg (by rw [hP]; exact hPa), List.filter_cons_of_neg hPa, ih]

/-- Doubling a component commutes with merging two univalent vertices: the set of the vertices
that stay on the first copy is restricted to the vertices that remain. -/
theorem split_fuse (D : ListedDiagram X) (c : X) (A : Finset D.L) {p q : D.L} (hpq : p ≠ q) :
    (D.fuse p q hpq).split c (A.subtype (· ≠ q)) = (D.split c A).fuse p q hpq := by
  have h1 := filter_filterMap_ne q (fun a => decide (a ∈ A))
    (fun a => decide (a ∈ A.subtype (· ≠ q))) (fun a => by simp only [Finset.mem_subtype])
  have h2 := filter_filterMap_ne q (fun a => decide (a ∉ A))
    (fun a => decide (a ∉ A.subtype (· ≠ q))) (fun a => by simp only [Finset.mem_subtype])
  refine mk_congr_legs (Option D.V) {l : D.L // l ≠ q} (D.fuse p q hpq).graph ?_ _ _ _ _ _ _
  rintro (_ | x)
  · exact h2 (D.legs c)
  · change (if x = c then ((D.legs x).filterMap
          (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)).filter
          (· ∈ A.subtype (· ≠ q))
        else (D.legs x).filterMap
          (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none))
      = (if x = c then (D.legs x).filter (· ∈ A) else D.legs x).filterMap
        (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)
    by_cases hx : x = c
    · rw [if_pos hx, if_pos hx]
      exact h1 (D.legs x)
    · rw [if_neg hx, if_neg hx]

omit [DecidableEq X] in
/-- Two univalent vertices that follow each other on a component do not occur elsewhere on
it. -/
theorem notMem_of_legs_eq (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hl : D.legs x = l₁ ++ p :: q :: l₂) : (p ∉ l₁ ∧ q ∉ l₁) ∧ (p ∉ l₂ ∧ q ∉ l₂) := by
  have hnd := D.legs_nodup x
  rw [hl] at hnd
  have h1 := List.disjoint_of_nodup_append hnd
  have hnd' := (List.nodup_append.mp hnd).2.1
  rw [List.nodup_cons, List.nodup_cons] at hnd'
  exact ⟨⟨fun h => h1 h (by simp), fun h => h1 h (by simp)⟩,
    ⟨fun h => hnd'.1 (by simp [h]), fun h => hnd'.2.1 h⟩⟩

omit [DecidableEq X] in
/-- Exchanging two univalent vertices of a component does not change a list in which neither
occurs. -/
theorem map_swap_eq_self {α : Type*} [DecidableEq α] {p q : α} {l : List α} (hp : p ∉ l)
    (hq : q ∉ l) : l.map (Equiv.swap p q) = l := by
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun a ha => ?_
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ ha)) (fun h => hq (h ▸ ha))

omit [DecidableEq X] in
/-- Exchanging two univalent vertices of a component does not change the lists of the other
components. -/
theorem map_swap_legs_of_ne (D : ListedDiagram X) {x y : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hl : D.legs x = l₁ ++ p :: q :: l₂) (hyx : y ≠ x) :
    (D.legs y).map (Equiv.swap p q) = D.legs y := by
  have hp : p ∈ D.legs x := by rw [hl]; simp
  have hq : q ∈ D.legs x := by rw [hl]; simp
  exact map_swap_eq_self (fun h => D.legs_disjoint y x hyx h hp)
    (fun h => D.legs_disjoint y x hyx h hq)

omit [DecidableEq X] in
/-- Exchanging two univalent vertices that follow each other on a component exchanges them in
its list. -/
theorem map_swap_legs_self (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    (D.legs x).map (Equiv.swap p q) = l₁ ++ q :: p :: l₂ := by
  obtain ⟨h1, h2⟩ := D.notMem_of_legs_eq hl
  rw [hl, List.map_append, List.map_cons, List.map_cons, map_swap_eq_self h1.1 h1.2,
    map_swap_eq_self h2.1 h2.2, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- When exactly one of two univalent vertices that follow each other on the doubled component
stays on the first copy, exchanging them does not change the doubled diagram. -/
theorem split_permLegs_swap_of_xor (D : ListedDiagram X) {c : X} (A : Finset D.L)
    {l₁ l₂ : List D.L} {p q : D.L} (hl : D.legs c = l₁ ++ p :: q :: l₂)
    (hA : ¬ (p ∈ A ↔ q ∈ A)) :
    (D.permLegs (Equiv.swap p q)).split c A = D.split c A := by
  have h1 : ((D.legs c).map (Equiv.swap p q)).filter (· ∈ A) = (D.legs c).filter (· ∈ A) := by
    rw [D.map_swap_legs_self hl, hl]
    by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;> simp_all
  have h2 : ((D.legs c).map (Equiv.swap p q)).filter (· ∉ A) = (D.legs c).filter (· ∉ A) := by
    rw [D.map_swap_legs_self hl, hl]
    by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;> simp_all
  refine mk_congr_legs D.V D.L D.graph ?_ _ _ _ _ _ _
  rintro (_ | x)
  · exact h2
  · change (if x = c then ((D.legs x).map (Equiv.swap p q)).filter (· ∈ A)
        else (D.legs x).map (Equiv.swap p q))
      = (if x = c then (D.legs x).filter (· ∈ A) else D.legs x)
    split_ifs with hx
    · rw [hx]
      exact h1
    · exact D.map_swap_legs_of_ne hl hx

omit [DecidableEq X] in
/-- A univalent vertex of the merged diagram lies on a component exactly when it did before. -/
theorem mem_legs_fuse (D : ListedDiagram X) {p q : D.L} (hpq : p ≠ q) (x : X)
    (l : {l : D.L // l ≠ q}) : l ∈ (D.fuse p q hpq).legs x ↔ l.1 ∈ D.legs x := by
  change l ∈ (D.legs x).filterMap
    (fun a => if h : a ≠ q then some (⟨a, h⟩ : {l : D.L // l ≠ q}) else none) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    by_cases haq : a ≠ q
    · rw [dif_pos haq] at h
      rw [← Option.some.inj h]
      exact ha
    · rw [dif_neg haq] at h
      exact absurd h (by simp)
  · intro h
    exact ⟨l.1, h, by rw [dif_pos l.2]⟩

omit [DecidableEq X] in
/-- Exchanging two univalent vertices that follow each other on a component keeps the set of
the univalent vertices on each component. -/
theorem toFinset_legs_permLegs_swap (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L}
    {p q : D.L} (hl : D.legs x = l₁ ++ p :: q :: l₂) (y : X) :
    ((D.permLegs (Equiv.swap p q)).legs y).toFinset = (D.legs y).toFinset := by
  change ((D.legs y).map (Equiv.swap p q)).toFinset = _
  by_cases hyx : y = x
  · rw [hyx, D.map_swap_legs_self hl, hl]
    ext a
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  · rw [D.map_swap_legs_of_ne hl hyx]

end ListedDiagram

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X] {closed : X → Bool}

/-- The sum of the doubled diagrams is the same for identified diagrams. -/
theorem doublingTerm_iso (c : X) {D E : ListedDiagram X} (h : ListedDiagram.Iso closed D E) :
    ∑ B ∈ (E.legs c).toFinset.powerset, of k (doubledClosed closed c) (E.split c B)
      = ∑ A ∈ (D.legs c).toFinset.powerset, of k (doubledClosed closed c) (D.split c A) := by
  obtain ⟨f, g, hG, hl⟩ := h
  have hmem : ∀ a : D.L, g a ∈ E.legs c ↔ a ∈ D.legs c := fun a => by
    have hc := hl c
    have h1 : g a ∈ E.legs c ↔ g a ∈ (D.legs c).map g := by
      split_ifs at hc
      · exact hc.perm.mem_iff
      · rw [hc]
    rw [h1, List.mem_map]
    exact ⟨fun ⟨b, hb, hba⟩ => g.injective hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  have hmap : ∀ B : Finset E.L, (B.map g.symm.toEmbedding).map g.toEmbedding = B := fun B => by
    ext a
    simp
  refine Finset.sum_nbij' (fun B => B.map g.symm.toEmbedding) (fun A => A.map g.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_powerset] at hB ⊢
    intro a ha
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at ha
    exact List.mem_toFinset.mpr ((hmem a).mp (List.mem_toFinset.mp (hB ha)))
  · intro A hA
    rw [Finset.mem_powerset] at hA ⊢
    intro b hb
    rw [Finset.mem_map_equiv] at hb
    have := (hmem (g.symm b)).mpr (List.mem_toFinset.mp (hA hb))
    rw [Equiv.apply_symm_apply] at this
    exact List.mem_toFinset.mpr this
  · intro B _
    exact hmap B
  · intro A _
    ext a
    simp
  · intro B _
    have hiso := iso_split (closed := closed) f g hG hl c (B.map g.symm.toEmbedding)
    rw [hmap B] at hiso
    exact of_iso hiso

/-- The sum of the doubled diagrams changes sign with the cyclic order at a trivalent vertex. -/
theorem doublingTerm_swapSlots (c : X) (D : ListedDiagram X) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) :
    ∑ A ∈ ((D.swapSlots v i j).legs c).toFinset.powerset,
        of k (doubledClosed closed c) ((D.swapSlots v i j).split c A)
      = - ∑ A ∈ (D.legs c).toFinset.powerset, of k (doubledClosed closed c) (D.split c A) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun A _ => of_swapSlots (D.split c A) v hij

/-- The sums of the doubled diagrams satisfy the relation IHX. -/
theorem doublingTerm_ihx (c : X) (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    ∑ A ∈ (D.legs c).toFinset.powerset, of k (doubledClosed closed c) (D.split c A)
      = ∑ A ∈ ((D.ihxH v w).legs c).toFinset.powerset,
          of k (doubledClosed closed c) ((D.ihxH v w).split c A)
        - ∑ A ∈ ((D.ihxX v w).legs c).toFinset.powerset,
          of k (doubledClosed closed c) ((D.ihxX v w).split c A) := by
  exact (Finset.sum_congr rfl fun A _ => of_ihx (D.split c A) hvw hD).trans
    (Finset.sum_sub_distrib _ _)

/-- STU for a doubled diagram: for two univalent vertices `p`, `q` that follow each other on a
component and lie on the same copy, the merged doubled diagram is the doubled diagram minus the
doubled diagram in which `p` and `q` are exchanged. -/
theorem of_fuse_split (c : X) (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) {A : Finset D.L} (hiff : p ∈ A ↔ q ∈ A) :
    of k (doubledClosed closed c) ((D.split c A).fuse p q hpq)
      = of k (doubledClosed closed c) (D.split c A)
        - of k (doubledClosed closed c) ((D.permLegs (Equiv.swap p q)).split c A) := by
  have hinv : ∀ l, Equiv.swap p q l ∈ A ↔ l ∈ A := by
    intro l
    by_cases h1 : l = p
    · rw [h1, Equiv.swap_apply_left]
      exact hiff.symm
    · by_cases h2 : l = q
      · rw [h2, Equiv.swap_apply_right]
        exact hiff
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [split_permLegs D c A _ hinv]
  have hsite : ∃ (o : Option X) (m₁ m₂ : List D.L),
      (D.split c A).legs o = m₁ ++ p :: q :: m₂ := by
    by_cases hxc : x = c
    · subst hxc
      by_cases hpA : p ∈ A
      · have hqA : q ∈ A := hiff.mp hpA
        refine ⟨some x, l₁.filter (· ∈ A), l₂.filter (· ∈ A), ?_⟩
        rw [legs_split_some_self, hl, List.filter_append,
          List.filter_cons_of_pos (by simpa using hpA),
          List.filter_cons_of_pos (by simpa using hqA)]
      · have hqA : q ∉ A := fun h => hpA (hiff.mpr h)
        refine ⟨none, l₁.filter (· ∉ A), l₂.filter (· ∉ A), ?_⟩
        rw [legs_split_none, hl, List.filter_append,
          List.filter_cons_of_pos (by simpa using hpA),
          List.filter_cons_of_pos (by simpa using hqA)]
    · exact ⟨some x, l₁, l₂, by rw [legs_split_some_of_ne D A hxc, hl]⟩
  obtain ⟨o, m₁, m₂, ho⟩ := hsite
  exact of_stu (D.split c A) hpq ho

/-- For two univalent vertices `p`, `q` that follow each other on a component, the doubled
diagram minus the doubled diagram in which `p` and `q` are exchanged is the merged doubled
diagram when `p` and `q` lie on the same copy, and zero otherwise. -/
theorem of_split_sub_of_split_permLegs (c : X) (D : ListedDiagram X) {x : X}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂)
    {A : Finset D.L} (hA : A ⊆ (D.legs c).toFinset) :
    of k (doubledClosed closed c) (D.split c A)
        - of k (doubledClosed closed c) ((D.permLegs (Equiv.swap p q)).split c A)
      = if (p ∈ A ↔ q ∈ A) then of k (doubledClosed closed c) ((D.split c A).fuse p q hpq)
        else 0 := by
  have hp : p ∈ D.legs x := by rw [hl]; simp
  have hq : q ∈ D.legs x := by rw [hl]; simp
  split_ifs with hiff
  · exact (of_fuse_split c D hpq hl hiff).symm
  · have hxc : x = c := by
      by_contra hxc
      refine hiff ⟨fun h => ?_, fun h => ?_⟩
      · exact absurd (List.mem_toFinset.mp (hA h)) fun h' => D.legs_disjoint x c hxc hp h'
      · exact absurd (List.mem_toFinset.mp (hA h)) fun h' => D.legs_disjoint x c hxc hq h'
    subst hxc
    rw [split_permLegs_swap_of_xor D A hl hiff, sub_self]

/-- The sum of the doubled diagrams of the merged diagram is the sum, over the sets of univalent
vertices that hold both or neither of the two merged vertices, of the merged doubled diagrams. -/
theorem sum_split_fuse (c : X) (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    ∑ A ∈ ((D.fuse p q hpq).legs c).toFinset.powerset,
        of k (doubledClosed closed c) ((D.fuse p q hpq).split c A)
      = ∑ A ∈ (D.legs c).toFinset.powerset with (p ∈ A ↔ q ∈ A),
        of k (doubledClosed closed c) ((D.split c A).fuse p q hpq) := by
  have hp : p ∈ D.legs x := by rw [hl]; simp
  have hq : q ∈ D.legs x := by rw [hl]; simp
  let i : Finset {l : D.L // l ≠ q} → Finset D.L := fun A' =>
    A'.map (Function.Embedding.subtype _)
      ∪ (if (⟨p, hpq⟩ : {l : D.L // l ≠ q}) ∈ A' then {q} else ∅)
  have hmem : ∀ (A' : Finset {l : D.L // l ≠ q}) (a : D.L), a ∈ i A' ↔
      (∃ h : a ≠ q, (⟨a, h⟩ : {l : D.L // l ≠ q}) ∈ A') ∨
        (a = q ∧ (⟨p, hpq⟩ : {l : D.L // l ≠ q}) ∈ A') := by
    intro A' a
    change a ∈ A'.map (Function.Embedding.subtype _) ∪ _ ↔ _
    rw [Finset.mem_union, Finset.mem_map]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.2, hb⟩
    · rintro ⟨h, ha⟩
      exact ⟨⟨a, h⟩, ha, rfl⟩
    · intro ha
      split_ifs at ha with hp'
      · exact ⟨Finset.mem_singleton.mp ha, hp'⟩
      · exact absurd ha (Finset.notMem_empty a)
    · rintro ⟨rfl, hp'⟩
      rw [if_pos hp']
      exact Finset.mem_singleton_self a
  have hleft : ∀ A' : Finset {l : D.L // l ≠ q}, (i A').subtype (· ≠ q) = A' := by
    intro A'
    ext l
    rw [Finset.mem_subtype, hmem]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h l.2
    · intro h
      exact Or.inl ⟨l.2, h⟩
  refine Finset.sum_nbij' i (fun A => A.subtype (· ≠ q)) ?_ ?_ ?_ ?_ ?_
  · intro A' hA'
    rw [Finset.mem_powerset] at hA'
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [List.mem_toFinset]
      rcases (hmem A' a).mp ha with ⟨h, ha'⟩ | ⟨rfl, hp'⟩
      · exact (D.mem_legs_fuse hpq c ⟨a, h⟩).mp (List.mem_toFinset.mp (hA' ha'))
      · have hpc : p ∈ D.legs c :=
          (D.mem_legs_fuse hpq c ⟨p, hpq⟩).mp (List.mem_toFinset.mp (hA' hp'))
        have hxc : x = c := by
          by_contra hxc
          exact D.legs_disjoint x c hxc hp hpc
        exact hxc ▸ hq
    · refine (hmem A' p).trans (Iff.trans ⟨?_, ?_⟩ (hmem A' q).symm)
      · rintro (⟨_, h⟩ | ⟨h, -⟩)
        · exact Or.inr ⟨rfl, h⟩
        · exact absurd h hpq
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd rfl h
        · exact Or.inl ⟨hpq, h⟩
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    refine Finset.mem_powerset.mpr fun l hl' => ?_
    exact List.mem_toFinset.mpr
      ((D.mem_legs_fuse hpq c l).mpr (List.mem_toFinset.mp (hA.1 (Finset.mem_subtype.mp hl'))))
  · intro A' _
    exact hleft A'
  · intro A hA
    rw [Finset.mem_filter] at hA
    ext a
    rw [hmem]
    simp only [Finset.mem_subtype]
    constructor
    · rintro (⟨_, h⟩ | ⟨rfl, h⟩)
      · exact h
      · exact hA.2.mp h
    · intro h
      by_cases haq : a = q
      · exact Or.inr ⟨haq, hA.2.mpr (haq ▸ h)⟩
      · exact Or.inl ⟨haq, h⟩
  · intro A' _
    rw [← split_fuse D c (i A') hpq, hleft A']

/-- The sums of the doubled diagrams satisfy the relation STU: the terms in which the two
univalent vertices lie on different copies cancel, and the others satisfy STU on their copy. -/
theorem doublingTerm_stu (c : X) (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    ∑ A ∈ ((D.fuse p q hpq).legs c).toFinset.powerset,
        of k (doubledClosed closed c) ((D.fuse p q hpq).split c A)
      = ∑ A ∈ (D.legs c).toFinset.powerset, of k (doubledClosed closed c) (D.split c A)
        - ∑ A ∈ ((D.permLegs (Equiv.swap p q)).legs c).toFinset.powerset,
          of k (doubledClosed closed c) ((D.permLegs (Equiv.swap p q)).split c A) := by
  have h1 : ∑ A ∈ (D.legs c).toFinset.powerset with (p ∈ A ↔ q ∈ A),
        of k (doubledClosed closed c) ((D.split c A).fuse p q hpq)
      = ∑ A ∈ (D.legs c).toFinset.powerset, (of k (doubledClosed closed c) (D.split c A)
        - of k (doubledClosed closed c) ((D.permLegs (Equiv.swap p q)).split c A)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun A hA =>
      (of_split_sub_of_split_permLegs c D hpq hl (Finset.mem_powerset.mp hA)).symm
  have h2 : (D.legs c).toFinset.powerset
      = ((D.permLegs (Equiv.swap p q)).legs c).toFinset.powerset :=
    congrArg Finset.powerset (toFinset_legs_permLegs_swap D hl c).symm
  rw [sum_split_fuse c D hpq hl, h1, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr h2 fun _ _ => rfl

/-- STU for a doubled diagram, on the merged diagram: for two univalent vertices `p`, `q` that
follow each other on a component and lie on the same copy. -/
theorem of_split_fuse_of_iff (c : X) (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L}
    {p q : D.L} (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) (A : Finset D.L)
    (hiff : p ∈ A ↔ q ∈ A) :
    of k (doubledClosed closed c) ((D.fuse p q hpq).split c (A.subtype (· ≠ q)))
      = of k (doubledClosed closed c) (D.split c A)
        - of k (doubledClosed closed c) ((D.permLegs (Equiv.swap p q)).split c A) := by
  rw [split_fuse]
  exact of_fuse_split c D hpq hl hiff

variable (k closed) in
/-- The map of the spaces of chord diagrams induced by the inclusion of the support into the
support in which the component `c` is doubled, as the first copy of `c`: every univalent vertex
on `c` is placed on the first copy. -/
def firstCopy (c : X) : SupportSpace k closed →ₗ[k] SupportSpace k (doubledClosed closed c) :=
  lift (fun D => of k (doubledClosed closed c) (D.split c Finset.univ))
    (fun D E h => by
      obtain ⟨f, g, hG, hl⟩ := h
      have hiso := iso_split (closed := closed) f g hG hl c Finset.univ
      rw [Finset.map_univ_equiv] at hiso
      exact of_iso hiso)
    (fun D v _ _ hij => of_swapSlots (D.split c Finset.univ) v hij)
    (fun D v w hvw hD => by
      have h := of_ihx (k := k) (closed := doubledClosed closed c) (D.split c Finset.univ) hvw hD
      rw [← split_ihxH, ← split_ihxX] at h
      exact h)
    (fun D x l₁ l₂ p q hpq hl => by
      have h := of_split_fuse_of_iff (k := k) (closed := closed) c D hpq hl Finset.univ
        (by simp)
      rw [Finset.subtype_univ] at h
      exact h)

theorem firstCopy_of (c : X) (D : ListedDiagram X) :
    firstCopy k closed c (of k closed D)
      = of k (doubledClosed closed c) (D.split c Finset.univ) :=
  lift_of _ _ _ _ _ D

variable (k closed) in
/-- The map of the spaces of chord diagrams induced by the inclusion of the support into the
support in which the component `c` is doubled, as the second copy of `c`: every univalent vertex
on `c` is placed on the second copy. -/
def secondCopy (c : X) : SupportSpace k closed →ₗ[k] SupportSpace k (doubledClosed closed c) :=
  lift (fun D => of k (doubledClosed closed c) (D.split c ∅))
    (fun D E h => by
      obtain ⟨f, g, hG, hl⟩ := h
      have hiso := iso_split (closed := closed) f g hG hl c ∅
      rw [Finset.map_empty] at hiso
      exact of_iso hiso)
    (fun D v _ _ hij => of_swapSlots (D.split c ∅) v hij)
    (fun D v w hvw hD => by
      have h := of_ihx (k := k) (closed := doubledClosed closed c) (D.split c ∅) hvw hD
      rw [← split_ihxH, ← split_ihxX] at h
      exact h)
    (fun D x l₁ l₂ p q hpq hl => by
      have h := of_split_fuse_of_iff (k := k) (closed := closed) c D hpq hl ∅ (by simp)
      exact h)

theorem secondCopy_of (c : X) (D : ListedDiagram X) :
    secondCopy k closed c (of k closed D) = of k (doubledClosed closed c) (D.split c ∅) :=
  lift_of _ _ _ _ _ D

end SupportSpace

end Jacobi
