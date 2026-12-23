/-
The sign of a joining of insertions without one of its edges.
-/
import Canon.Lemmas.StatementNotions.BVBFV.LabelledJoinings

/-!
# Striking out an edge: signs

An edge taken out of a joining of the insertions of a collapsing graph leaves two more external
insertions, put at the end of the list of the external ones.  The sign of the order of the fields
changes by the degrees of the coefficients and of the edges before the one taken out.

## Main definitions

* `FurtherTheorems.BVBFVGluing.edgesBefore`: the number of edges before a given one.
* `FurtherTheorems.BVBFVGluing.joiningSign`: the sign of a joining.

## Main results

* `FurtherTheorems.BVBFVGluing.joiningSign_cutPair`: **the sign without an edge.**
* `FurtherTheorems.BVBFVGluing.sum_eraseIdx_joinEdges`: leaving out one edge after the other.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section Lists

variable {I : Type*}

/-- The total degree of the elements with a smaller key than `a`. -/
def degreeBefore (deg : I → ℤ) (f : I → ℕ) (L : List I) (a : I) : ℤ :=
  ((L.filter fun x => f x < f a).map deg).sum

/-- The degree before an element does not depend on the order of the list. -/
theorem degreeBefore_perm (deg : I → ℤ) (f : I → ℕ) {L L' : List I} (h : L.Perm L') (a : I) :
    degreeBefore deg f L a = degreeBefore deg f L' a :=
  ((h.filter _).map deg).sum_eq

/-- **Moving two neighbours** past others costs the sign of their total degree. -/
theorem sortingSign_keyed_pair (deg : I → ℤ) {L : List I} (hL : L.Nodup) {a b : I} (ha : a ∈ L)
    (hb : b ∈ L) {f g : I → ℕ}
    (hfg : ∀ x ∈ L, x ≠ a → x ≠ b → f x = g x ∧ (f x < f a ∨ f b < f x) ∧ (g x < g a ∨ g b < g x))
    (hf : f b = f a + 1) (hg : g b = g a + 1) :
    sortingSign (keyed deg f L) =
      ((deg a + deg b) * (degreeBefore deg f L a + degreeBefore deg g L a)).negOnePow *
        sortingSign (keyed deg g L) := by
  have hab : b ≠ a := fun h => by rw [h] at hf; omega
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
  have hb' : b ∈ pre ++ post := by simpa [hab] using hb
  obtain ⟨pre', post', hR⟩ := List.append_of_mem hb'
  have hperm : (pre ++ a :: post).Perm (b :: a :: (pre' ++ post')) := by
    refine (List.perm_middle.trans (List.Perm.cons a ?_)).trans (List.Perm.swap b a _)
    rw [hR]
    exact List.perm_middle
  have hnd := hperm.nodup hL
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hne : ∀ x ∈ pre' ++ post', x ∈ pre ++ a :: post ∧ x ≠ a ∧ x ≠ b := fun x hx =>
    ⟨hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      fun h => hnd.2.1 (h ▸ hx), fun h => hnd.1.2 (h ▸ hx)⟩
  have key : ∀ f : I → ℕ, f b = f a + 1 →
      (∀ x ∈ pre' ++ post', f x < f a ∨ f b < f x) →
      sortingSign (keyed deg f (pre ++ a :: post)) =
        ((deg a * (pre.map deg).sum).negOnePow *
          ((deg b * (deg a + (pre'.map deg).sum)).negOnePow * (deg b * deg a).negOnePow)) *
        (((deg a + deg b) * degreeBefore deg f (pre ++ a :: post) a).negOnePow *
          sortingSign (keyed deg f (pre' ++ post'))) := by
    intro f hf hx
    have hx' : ∀ x ∈ pre ++ post, f x ≠ f a := fun x h => by
      rw [hR, List.perm_middle.mem_iff, List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · have := hx x h; omega
    have h1 := sortingSign_move_front (keyed deg f pre) (keyed deg f post) (deg a, f a)
      fun y hy => by
        obtain ⟨x, h, rfl⟩ := List.mem_map.1 hy
        exact hx' x (List.mem_append_left _ h)
    have h2 := sortingSign_move_front (keyed deg f (a :: pre')) (keyed deg f post') (deg b, f b)
      fun y hy => by
        obtain ⟨x, h, rfl⟩ := List.mem_map.1 hy
        change f x ≠ f b
        rcases List.mem_cons.1 h with rfl | h
        · omega
        · have := hx x (List.mem_append_left _ h)
          omega
    have h3 : keyed deg f (pre ++ a :: post) =
        keyed deg f pre ++ (deg a, f a) :: keyed deg f post := by simp [keyed]
    have h4 : (deg a, f a) :: keyed deg f pre ++ keyed deg f post =
        keyed deg f (a :: pre') ++ (deg b, f b) :: keyed deg f post' := by
      have := congrArg (List.map fun x => (deg x, f x)) hR
      simp only [List.map_append, List.map_cons] at this
      simp only [keyed, List.cons_append, this, List.map_cons]
    have h5 : (keyed deg f (pre' ++ post')).filter (fun y => y.2 < f b) =
        (keyed deg f (pre' ++ post')).filter fun y => y.2 < f a := by
      refine List.filter_congr fun y hy => ?_
      obtain ⟨x, h, rfl⟩ := List.mem_map.1 hy
      have := hx x h
      rw [decide_eq_decide]
      change f x < f b ↔ f x < f a
      omega
    have h6 : (deg b, f b) :: keyed deg f (a :: pre') ++ keyed deg f post' =
        (deg b, f b) :: (deg a, f a) :: keyed deg f (pre' ++ post') := by simp [keyed]
    have h7 : degreeBefore deg f (pre ++ a :: post) a =
        (((keyed deg f (pre' ++ post')).filter fun y => y.2 < f a).map Prod.fst).sum := by
      rw [degreeBefore_perm deg f hperm, degreeBefore, List.filter_cons_of_neg (by simp [hf]),
        List.filter_cons_of_neg (by simp), keyed, List.filter_map, List.map_map]
      rfl
    rw [h3, h1, h4, h2, h6, sortingSign_cons, sortingSign_cons, mul_assoc (sortingSign _),
      ← Int.negOnePow_add, h7]
    have h8 : (crossParity [(deg a, f a)] (keyed deg f (pre' ++ post')) +
        crossParity [(deg b, f b)] ((deg a, f a) :: keyed deg f (pre' ++ post'))) =
        deg b * deg a + (deg a + deg b) *
          (((keyed deg f (pre' ++ post')).filter fun y => y.2 < f a).map Prod.fst).sum := by
      simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.filter_cons, h5, decide_eq_true (show f a < f b by omega), if_true]
      ring
    rw [h8, Int.negOnePow_add]
    simp only [degreeTotal, keyed, List.map_map, Function.comp_def, List.map_cons, List.sum_cons]
    ac_rfl
  have hs : keyed deg f (pre' ++ post') = keyed deg g (pre' ++ post') :=
    List.map_congr_left fun x hx => by rw [(hfg x (hne x hx).1 (hne x hx).2.1 (hne x hx).2.2).1]
  rw [key f hf fun x hx => (hfg x (hne x hx).1 (hne x hx).2.1 (hne x hx).2.2).2.1,
    key g hg fun x hx => (hfg x (hne x hx).1 (hne x hx).2.1 (hne x hx).2.2).2.2, hs,
    mul_add (deg a + deg b) (degreeBefore deg f (pre ++ a :: post) a), Int.negOnePow_add]
  have hsq : ∀ s : ℤˣ, s * s = 1 := Int.units_mul_self
  have : ∀ A B C D : ℤˣ, A * (B * D) = B * C * (A * (C * D)) := fun A B C D => by
    rw [show B * C * (A * (C * D)) = A * (B * D) * (C * C) by ac_rfl, hsq, mul_one]
  exact this _ _ _ _

/-- Leaving out one member of a list after the other, with its place. -/
theorem sum_eraseIdx_filterMap {J A : Type*} [DecidableEq I] [AddCommMonoid A] {key : I → ℕ}
    {L : List I} (hL : L.Pairwise fun x y => key x < key y) (f : I → Option J)
    (F : ℕ → List J → A) :
    ∑ k : Fin (L.filterMap f).length, F k ((L.filterMap f).eraseIdx k) =
      (L.map fun a => if (f a).isSome then
        F (L.countP fun x => (f x).isSome ∧ key x < key a)
          (L.filterMap fun x => if x = a then none else f x) else 0).sum := by
  induction L generalizing F with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.pairwise_cons.1 hL
    have hne : ∀ a ∈ L, x ≠ a := fun a ha h => (hx a ha).ne (congrArg key h)
    have hself : (L.filterMap fun y => if y = x then none else f y) = L.filterMap f :=
      List.filterMap_congr fun y hy => if_neg (hne y hy).symm
    have hzero : ((x :: L).countP fun y => (f y).isSome ∧ key y < key x) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · simp [(hx y hy).le]
    cases h : f x with
    | none =>
      rw [List.filterMap_cons_none h, ih hL, List.map_cons, List.sum_cons, h]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, zero_add]
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      rw [List.filterMap_cons_none (by rw [if_neg (hne a ha), h]),
        List.countP_cons_of_neg (by simp [h])]
    | some y =>
      rw [List.filterMap_cons_some h, List.map_cons, List.sum_cons, hzero, h]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.eraseIdx_cons_zero,
        Fin.val_succ, List.eraseIdx_cons_succ]
      rw [ih hL fun k l => F (k + 1) (y :: l), Option.isSome_some, if_pos rfl,
        List.filterMap_cons_none (f := fun z => if z = x then none else f z) (if_pos rfl), hself]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      rw [List.filterMap_cons_some (by rw [if_neg (hne a ha), h]),
        List.countP_cons_of_pos (by simp [h, hx a ha])]

end Lists

section Joinings

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {k N : ℕ} {τ : Fin k → V.Monomial}
  {Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)} {a b : BulkInsertion V G τ}
  {x : Fin N → BulkInsertion V G τ}

/-- The degree before a slot, over the vertices and the insertions. -/
theorem degreeBefore_actionSlots (f : GraphSlot V G τ [] → ℕ) (z : GraphSlot V G τ []) :
    degreeBefore slotItemDegree f (actionSlots V G τ []) z =
      (∑ v, if f (Sum.inl (Sum.inl v)) < f z then (V.coeffDegree (τ v) : ℤ) else 0) +
        ∑ h : BulkInsertion V G τ, if f (Sum.inr h) < f z then fieldDegree n h.field else 0 := by
  classical
  have huniv : (actionSlots V G τ ([] : List (G.variables ι).Point)).toFinset = Finset.univ := by
    ext s; simp [mem_actionSlots]
  rw [degreeBefore, ← List.sum_toFinset _ (nodup_actionSlots.filter _), List.toFinset_filter,
    huniv, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have : IsEmpty (Fin (boundaryCount G ([] : List (G.variables ι).Point))) := Fin.isEmpty
  simp [slotItemDegree]

/-- The vertices and the insertions of a subgraph have total degree the dimension each. -/
theorem sum_degrees :
    (∑ v, (V.coeffDegree (τ v) : ℤ)) + ∑ h : BulkInsertion V G τ, fieldDegree n h.field =
      k * (n + 1) := by
  have : IsEmpty (Fin (boundaryCount G ([] : List (G.variables ι).Point))) := Fin.isEmpty
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.univ_eq_empty (α := Σ b, _),
    Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun v _ => V.degree_eq (τ v)).trans (by simp)

/-- The number of edges of a joining before that with the `A`-end `a`. -/
def edgesBefore (Q : BulkInsertion V G τ → Option (BulkInsertion V G τ))
    (a : BulkInsertion V G τ) : ℕ :=
  (Finset.univ.filter fun h => isInternalHead Q h = true ∧ h.position < a.position).card

/-- The internal `A`-ends are those with an edge. -/
theorem isInternalHead_iff {h : BulkInsertion V G τ} :
    isInternalHead Q h = true ↔ (∃ h', Q h = some h') ∧ h.field.isLeft := by
  rw [isInternalHead, Bool.and_eq_true, Option.isSome_iff_exists]

/-- The `B`-ends whose partners lie before an insertion are as many as these partners. -/
theorem card_partners (hQ : IsJoining V G τ [] Q) (a : BulkInsertion V G τ) :
    (Finset.univ.filter fun h : BulkInsertion V G τ => h.field.isLeft = false ∧
      ∃ h', Q h = some h' ∧ h'.position < a.position).card = edgesBefore Q a := by
  classical
  have hfield : ∀ {h h'}, Q h = some h' → (h'.field.isLeft = true ↔ h.field.isLeft = false) :=
    fun {h h'} e => by
      rcases (hQ h h' e).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp [h1, h2]
  refine Finset.card_bij' (fun h _ => (Q h).getD h) (fun h _ => (Q h).getD h) ?_ ?_ ?_ ?_
  · intro h hh
    obtain ⟨hl, h', e, hp⟩ := (Finset.mem_filter.1 hh).2
    simp only [e, Option.getD_some]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, isInternalHead_iff.2
      ⟨⟨h, (hQ h h' e).1⟩, (hfield e).2 hl⟩, hp⟩
  · intro h hh
    obtain ⟨hi, hp⟩ := (Finset.mem_filter.1 hh).2
    obtain ⟨⟨h', e⟩, hl⟩ := isInternalHead_iff.1 hi
    simp only [e, Option.getD_some]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfield (hQ h h' e).1).1 hl, h,
      (hQ h h' e).1, hp⟩
  · intro h hh
    obtain ⟨hl, h', e, hp⟩ := (Finset.mem_filter.1 hh).2
    simp [e, (hQ h h' e).1]
  · intro h hh
    obtain ⟨⟨h', e⟩, hl⟩ := isInternalHead_iff.1 (Finset.mem_filter.1 hh).2.1
    simp [e, (hQ h h' e).1]

/-- **The degree before an edge**: that of the coefficients and of the edges before it. -/
theorem degreeBefore_edge (hQ : IsJoining V G τ [] Q) (hab : Q a = some b)
    (ha : a.field.isLeft) (key : BulkInsertion V G τ → ℕ) :
    degreeBefore slotItemDegree (slotKey (collapsedRank V G τ [] Q key))
        (actionSlots V G τ []) (Sum.inr a) =
      (∑ v, (V.coeffDegree (τ v) : ℤ)) + n * edgesBefore Q a := by
  classical
  have hrank := (collapsedRank_of_head hQ hab ha key).1
  rw [degreeBefore_actionSlots]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => if_pos ?_) ?_
  · show v.1 < collapsedRank V G τ [] Q key a
    have := v.2
    omega
  have hterm : ∀ h : BulkInsertion V G τ,
      (if slotKey (collapsedRank V G τ [] Q key) (Sum.inr h) <
          slotKey (collapsedRank V G τ [] Q key) (Sum.inr a) then fieldDegree n h.field else 0) =
        (if isInternalHead Q h = true ∧ h.position < a.position then (1 : ℤ) else 0) +
          if h.field.isLeft = false ∧ ∃ h', Q h = some h' ∧ h'.position < a.position then
            (n : ℤ) - 1 else 0 := fun h => by
    simp only [slotKey, hrank]
    have hpos := position_lt_insertionCount (V := V) (G := G) (τ := τ) (S := []) a
    rcases e : Q h with _ | h'
    · have : ¬collapsedRank V G τ [] Q key h <
          k + boundaryCount G ([] : List (G.variables ι).Point) + 2 * a.position := by
        rw [collapsedRank_eq, e, Option.elim_none]
        omega
      simp [this, isInternalHead, e]
    · have h1 : collapsedRank V G τ [] Q key h =
          k + boundaryCount G ([] : List (G.variables ι).Point) +
            if h.field.isLeft then 2 * h.position else 2 * h'.position + 1 := by
        rw [collapsedRank_eq, e, Option.elim_some]
      rw [h1]
      rcases hf : h.field with i | i
      · simp [isInternalHead, e, hf, fieldDegree]
      · have : 2 * h'.position + 1 < 2 * a.position ↔ h'.position < a.position := by omega
        simp [isInternalHead, e, hf, fieldDegree, this]
  rw [Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, card_partners hQ a, edgesBefore]
  simp only [nsmul_eq_mul]
  ring

/-- The total degree of the two ends of an edge. -/
theorem fieldDegree_add_of_join (hQ : IsJoining V G τ [] Q) (hab : Q a = some b) :
    fieldDegree n a.field + fieldDegree n b.field = n := by
  rcases (hQ a b hab).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp [h1, h2, fieldDegree]

/-- The sign of the order of the fields of a joining with listed external insertions. -/
def joiningSign (Q : BulkInsertion V G τ → Option (BulkInsertion V G τ))
    (x : Fin N → BulkInsertion V G τ) : ℤˣ :=
  sortingSign (actionOrder V G τ [] (collapsedRank V G τ [] Q (extend x (fun c => c.1) 0)))

/-- **The sign of a joining without an edge**, whose ends become the last external insertions. -/
theorem joiningSign_cutPair (hQ : IsJoining V G τ [] Q) (hx : Enumerates x fun h => Q h = none)
    (hab : Q a = some b) (ha : a.field.isLeft) (hi : Injective (Fin.append x ![a, b])) :
    joiningSign Q x =
      ((n : ℤ) * ((∑ v, (V.coeffDegree (τ v) : ℤ)) + edgesBefore Q a + 1)).negOnePow *
        joiningSign (cutPair Q a b) (Fin.append x ![a, b]) := by
  unfold joiningSign
  set x' := Fin.append x ![a, b] with hx'
  have hval : ∀ c, extend x' (fun c => c.1) 0 (x' c) = c.1 := fun c => hi.extend_apply _ _ c
  have hva : extend x' (fun c => c.1) 0 a = N := by
    have := hval (Fin.natAdd N 0)
    rwa [hx', Fin.append_right] at this
  have hvb : extend x' (fun c => c.1) 0 b = N + 1 := by
    have := hval (Fin.natAdd N 1)
    rwa [hx', Fin.append_right] at this
  obtain ⟨hfa, hfb⟩ := collapsedRank_of_head hQ hab ha (extend x (fun c => c.1) 0)
  have hpos := position_lt_insertionCount (V := V) (G := G) (τ := τ) (S := [])
  set T := (∑ v, V.arity (τ v)) +
    ∑ b : Fin (boundaryCount G ([] : List (G.variables ι).Point)), (blockAt G [] b).2.length with hT
  have hext : ∀ (R : BulkInsertion V G τ → Option (BulkInsertion V G τ))
      (key : BulkInsertion V G τ → ℕ) h, R h = none → collapsedRank V G τ [] R key h =
        k + boundaryCount G ([] : List (G.variables ι).Point) + (2 * T + key h) :=
    fun R key h hR => by rw [collapsedRank_eq, hR, Option.elim_none]
  have hga := hext _ (extend x' (fun c => c.1) 0) a (cutPair_left (Q := Q) (b := b))
  have hgb := hext _ (extend x' (fun c => c.1) 0) b (cutPair_right (Q := Q) (a := a))
  rw [hva] at hga
  rw [hvb] at hgb
  have hne : a ≠ b := fun h => by
    rw [h] at hva
    omega
  have hpa := hpos a
  -- where the other slots lie
  have hslot : ∀ s : GraphSlot V G τ [], s ≠ Sum.inr a → s ≠ Sum.inr b →
      slotKey (collapsedRank V G τ [] Q (extend x (fun c => c.1) 0)) s =
        slotKey (collapsedRank V G τ [] (cutPair Q a b) (extend x' (fun c => c.1) 0)) s ∧
      (slotKey (collapsedRank V G τ [] Q (extend x (fun c => c.1) 0)) s <
          k + boundaryCount G ([] : List (G.variables ι).Point) + 2 * a.position ∨
        k + boundaryCount G ([] : List (G.variables ι).Point) + (2 * a.position + 1) <
          slotKey (collapsedRank V G τ [] Q (extend x (fun c => c.1) 0)) s) ∧
      slotKey (collapsedRank V G τ [] (cutPair Q a b) (extend x' (fun c => c.1) 0)) s <
        k + boundaryCount G ([] : List (G.variables ι).Point) + (2 * T + N) := by
    intro s hsa hsb
    rcases s with (v | v) | h
    · have := v.2
      simp only [slotKey, true_and]
      omega
    · have := v.2
      simp only [slotKey, true_and]
      omega
    · have hha : h ≠ a := fun e => hsa (congrArg _ e)
      have hhb : h ≠ b := fun e => hsb (congrArg _ e)
      have hph := hpos h
      have hnp : h.position ≠ a.position := position_injective.ne hha
      rcases hh : Q h with _ | h'
      · obtain ⟨c, rfl⟩ := (hx.2 h).1 hh
        have h1 : extend x (fun c => c.1) 0 (x c) = c.1 := hx.1.extend_apply _ _ c
        have h2 := hval (Fin.castAdd 2 c)
        rw [hx', Fin.append_left, ← hx', Fin.val_castAdd] at h2
        have := c.2
        simp only [slotKey, hext _ _ _ hh, hext _ _ _ ((cutPair_of_ne hha hhb).trans hh), h1, h2,
          true_and]
        omega
      · have hne' : h'.position ≠ a.position := position_injective.ne fun e => hhb <| by
          have := (hQ h h' hh).1
          rw [e, hab] at this
          exact (Option.some.inj this).symm
        have hph' := hpos h'
        simp only [slotKey, collapsedRank_eq, cutPair_of_ne hha hhb, hh, Option.elim_some, true_and]
        split_ifs <;> omega
  rw [_root_.BVBFV.actionOrder_eq_keyed, _root_.BVBFV.actionOrder_eq_keyed]
  refine (sortingSign_keyed_pair slotItemDegree nodup_actionSlots (mem_actionSlots (Sum.inr a))
    (mem_actionSlots (Sum.inr b)) (fun s _ hsa hsb => ?_)
    (by simp only [slotKey, hfa, hfb]; omega) (by simp only [slotKey, hga, hgb]; omega)).trans
      (congrArg (· * _) ?_)
  · obtain ⟨h1, h2, h3⟩ := hslot s hsa hsb
    refine ⟨h1, ?_, Or.inl ?_⟩
    · simpa only [slotKey, hfa, hfb] using h2
    · simpa only [slotKey, hga] using h3
  · have hlast : degreeBefore slotItemDegree
        (slotKey (collapsedRank V G τ [] (cutPair Q a b) (extend x' (fun c => c.1) 0)))
        (actionSlots V G τ []) (Sum.inr a) = k * (n + 1) - n := by
      classical
      have hv : ∀ v : Fin k, (if slotKey (collapsedRank V G τ [] (cutPair Q a b)
          (extend x' (fun c => c.1) 0)) (Sum.inl (Sum.inl v)) <
            slotKey (collapsedRank V G τ [] (cutPair Q a b) (extend x' (fun c => c.1) 0))
              (Sum.inr a) then (V.coeffDegree (τ v) : ℤ) else 0) = V.coeffDegree (τ v) :=
        fun v => if_pos (by
          have := v.2
          simp only [slotKey, hga]
          omega)
      have hh : ∀ h : BulkInsertion V G τ, (if slotKey (collapsedRank V G τ [] (cutPair Q a b)
          (extend x' (fun c => c.1) 0)) (Sum.inr h) <
            slotKey (collapsedRank V G τ [] (cutPair Q a b) (extend x' (fun c => c.1) 0))
              (Sum.inr a) then fieldDegree n h.field else 0) =
          fieldDegree n h.field - ((if h = a then fieldDegree n h.field else 0) +
            if h = b then fieldDegree n h.field else 0) := fun h => by
        by_cases h1 : h = a
        · subst h1
          simp [hne]
        by_cases h2 : h = b
        · subst h2
          simp [slotKey, hga, hgb, h1]
        · have h3 := (hslot (Sum.inr h) (fun e => h1 (Sum.inr.inj e))
            fun e => h2 (Sum.inr.inj e)).2.2
          rw [if_pos (by simpa only [slotKey, hga] using h3), if_neg h1, if_neg h2]
          ring
      rw [degreeBefore_actionSlots, Finset.sum_congr rfl fun v _ => hv v,
        Finset.sum_congr rfl fun h _ => hh h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' , Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
        if_pos (Finset.mem_univ _), fieldDegree_add_of_join hQ hab, ← sum_degrees (V := V) (G := G)
          (τ := τ)]
      ring
    rw [degreeBefore_edge hQ hab ha, hlast, show slotItemDegree (Sum.inr a) +
      slotItemDegree (Sum.inr b) = (n : ℤ) from fieldDegree_add_of_join hQ hab,
      Int.negOnePow_eq_iff]
    have h1 : Even ((n : ℤ) * (n + 1)) := Int.even_mul_succ_self _
    obtain ⟨m, hm⟩ := h1
    refine ⟨m * edgesBefore Q a - n * edgesBefore Q a + m * k - m, ?_⟩
    linear_combination (edgesBefore Q a + k - 1 : ℤ) * hm

open Classical in
/-- **Leaving out one edge of a joining** after the other, with its place. -/
theorem sum_eraseIdx_joinEdges {A : Type*} [AddCommMonoid A] (hQ : IsJoining V G τ [] Q)
    (F : ℕ → List (Fin k × Fin k) → A) :
    ∑ s : Fin (joinEdges τ Q).length, F s ((joinEdges τ Q).eraseIdx s) =
      ∑ a, ∑ b, if Q a = some b ∧ a.field.isLeft then
        F (edgesBefore Q a) (joinEdges τ (cutPair Q a b)) else 0 := by
  have hsome : ∀ h, (edgeAt Q h).isSome = isInternalHead Q h := fun h => by
    rw [edgeAt, isInternalHead]
    rcases Q h with _ | h' <;> rcases h.field with i | i <;> rfl
  have hcount : ∀ a, ((insertionList V G τ []).countP fun x =>
      (edgeAt Q x).isSome ∧ x.position < a.position) = edgesBefore Q a := fun a => by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup_insertionList.filter _),
      edgesBefore]
    congr 1
    ext h
    simp [mem_insertionList, hsome]
  rw [joinEdges_eq, sum_eraseIdx_filterMap pairwise_position_insertionList,
    ← List.sum_toFinset _ nodup_insertionList,
    show (insertionList V G τ []).toFinset = Finset.univ by ext; simp [mem_insertionList]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcount, hsome]
  by_cases ha : isInternalHead Q a = true
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h1
    rw [if_pos ha, Finset.sum_eq_single b, if_pos ⟨hb, h2⟩, joinEdges_cutPair hQ hb h2]
    · exact fun b' _ hb' => if_neg fun h => hb' (Option.some.inj (h.1.symm.trans hb))
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [if_neg ha]
    refine (Finset.sum_eq_zero fun b _ => if_neg fun h => ha ?_).symm
    rw [isInternalHead, h.1, h.2]
    rfl

end Joinings

end FurtherTheorems.BVBFVGluing

end
