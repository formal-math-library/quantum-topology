import Canon.Lemmas.KLR.StackCategory
import Canon.Lemmas.KLR.StendhalNeighbours
import Canon.Lemmas.KLR.StendhalPicture.Reading
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Relation

/-!
# Events on strands and stacks of pieces

A stack of pieces of a Stendhal diagram is given by its events, the crossings and dots as they
happen to the named strands from the bottom to the top. Two stacks are the same diagram up to
isotopy exactly when the same events happen on every strand, in the same order.

## Main statements

* `KLR.StrandRow.swaps_of_filter_eq`: lists of events that agree on every strand are related by
  exchanging successive events on different strands.
* `KLR.StrandRow.Run.swap`: such an exchange keeps the diagram.
* `KLR.StrandRow.Run.filter_eq`: the diagram determines the events on every strand.
* `KLR.StrandRow.exists_run`: every stack is the stack of some events.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalDiagram (Piece Neighbours IsStack Slide Exchange)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StrandRow

/-! ### Lists of events -/

/-- Two successive events on different strands change places. -/
def Swap (M M' : List (Sym2 (Strand l ν))) : Prop :=
  ∃ u v e e', (∀ s, ¬ (s ∈ e ∧ s ∈ e')) ∧ M = u ++ e :: e' :: v ∧ M' = u ++ e' :: e :: v

theorem Swap.symm {M M' : List (Sym2 (Strand l ν))} (h : Swap M M') : Swap M' M := by
  obtain ⟨u, v, e, e', he, rfl, rfl⟩ := h
  exact ⟨u, v, e', e, fun s hs => he s hs.symm, rfl, rfl⟩

theorem Swap.cons {M M' : List (Sym2 (Strand l ν))} (e : Sym2 (Strand l ν)) (h : Swap M M') :
    Swap (e :: M) (e :: M') := by
  obtain ⟨u, v, e₁, e₂, he, rfl, rfl⟩ := h
  exact ⟨e :: u, v, e₁, e₂, he, rfl, rfl⟩

/-- A swap keeps the events on every strand and their order. -/
theorem Swap.filter_eq {M M' : List (Sym2 (Strand l ν))} (h : Swap M M') (s : Strand l ν) :
    M.filter (fun e => decide (s ∈ e)) = M'.filter (fun e => decide (s ∈ e)) := by
  obtain ⟨u, v, e, e', he, rfl, rfl⟩ := h
  have := he s
  by_cases h1 : s ∈ e <;> by_cases h2 : s ∈ e' <;> simp_all

/-- Swaps keep the events. -/
theorem perm_of_swaps {M M' : List (Sym2 (Strand l ν))} (h : Relation.ReflTransGen Swap M M') :
    M.Perm M' := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih =>
    obtain ⟨u, v, e, e', -, rfl, rfl⟩ := hs
    exact ih.trans ((List.Perm.swap e' e v).append_left u)

/-- An event passes events on other strands. -/
theorem swaps_append_cons (e : Sym2 (Strand l ν)) (v : List (Sym2 (Strand l ν))) :
    ∀ u : List (Sym2 (Strand l ν)), (∀ e' ∈ u, ∀ s, ¬ (s ∈ e ∧ s ∈ e')) →
      Relation.ReflTransGen Swap (e :: (u ++ v)) (u ++ e :: v)
  | [], _ => .refl
  | e' :: u, h => .head ⟨[], u ++ v, e, e', h e' List.mem_cons_self, rfl, rfl⟩
      ((swaps_append_cons e v u fun e'' he => h e'' (List.mem_cons_of_mem _ he)).lift (e' :: ·)
        fun _ _ => Swap.cons e')

/-- If `e` is the first event on its strands, it stands after events on other strands only. -/
theorem exists_eq_append {e : Sym2 (Strand l ν)} : ∀ M : List (Sym2 (Strand l ν)),
    (∀ s ∈ e, (M.filter fun e' => decide (s ∈ e')).head? = some e) →
      ∃ u v, M = u ++ e :: v ∧ ∀ e' ∈ u, ∀ s, ¬ (s ∈ e ∧ s ∈ e')
  | [], h => by simpa using h _ (Sym2.out_fst_mem e)
  | e' :: M, h => by
    by_cases hs : ∃ s ∈ e, s ∈ e'
    · obtain ⟨s, hs, hs'⟩ := hs
      have := h s hs
      rw [List.filter_cons, if_pos (by simpa using hs'), List.head?_cons, Option.some_inj] at this
      exact ⟨[], M, by rw [this, List.nil_append], by simp⟩
    · push Not at hs
      obtain ⟨u, v, rfl, hu⟩ := exists_eq_append M fun s hse => by
        have := h s hse
        rwa [List.filter_cons, if_neg (by simpa using hs s hse)] at this
      refine ⟨e' :: u, v, rfl, fun e'' he'' s hse => ?_⟩
      rcases List.mem_cons.1 he'' with rfl | he''
      · exact hs s hse.1 hse.2
      · exact hu e'' he'' s hse

/-- Lists with the same events on every strand, in the same order, are related by swaps. -/
theorem swaps_of_filter_eq {M M' : List (Sym2 (Strand l ν))}
    (h : ∀ s, M.filter (fun e => decide (s ∈ e)) = M'.filter (fun e => decide (s ∈ e))) :
    Relation.ReflTransGen Swap M M' := by
  induction M generalizing M' with
  | nil =>
    rcases M' with _ | ⟨e, M'⟩
    · exact .refl
    · have := h e.out.1
      rw [List.filter_cons, if_pos (by simpa using Sym2.out_fst_mem e)] at this
      simp at this
  | cons e M ih =>
    obtain ⟨u, v, rfl, hu⟩ := exists_eq_append (e := e) M' fun s hs => by
      rw [← h s, List.filter_cons, if_pos (by simpa using hs), List.head?_cons]
    have hs := swaps_append_cons e v u hu
    refine .trans ((ih fun s => ?_).lift (e :: ·) fun _ _ => Swap.cons e) hs
    have h1 : ∀ {N N' : List (Sym2 (Strand l ν))}, Relation.ReflTransGen Swap N N' →
        N.filter (fun e => decide (s ∈ e)) = N'.filter (fun e => decide (s ∈ e)) := fun hN => by
      induction hN with
      | refl => rfl
      | tail _ hb ih => exact ih.trans (hb.filter_eq s)
    have h2 := (h s).trans (h1 hs).symm
    rw [List.filter_cons, List.filter_cons] at h2
    split_ifs at h2
    · exact (List.cons.inj h2).2
    · exact h2

/-! ### Events and pieces -/

variable {i : Seq ν} {r r' r'' : StrandRow l ν} {M M' : List (Sym2 (Strand l ν))}
  {w w' : List (Piece lam ν)} {e e' : Sym2 (Strand l ν)} {p p' : Piece lam ν}

/-- The piece of an event is a local picture between the triples of the two rows. -/
theorem Draws.isValid (h : Draws i r e p r') :
    p.IsValid ∧ p.bottom = r.triple i ∧ p.top = r'.triple i := by
  cases h with
  | dot r j => exact ⟨trivial, rfl, rfl⟩
  | cross r j h => exact ⟨h, rfl, rfl⟩
  | left r r' m ho h => exact ⟨h, rfl, rfl⟩
  | right r r' m ho h => exact ⟨h, rfl, rfl⟩

/-- The pieces of successive events are a stack. -/
theorem Run.isStack (h : Run i r M w r') : IsStack w (r.triple i) (r'.triple i) := by
  induction h with
  | nil r => exact rfl
  | cons h _ ih => exact ih.append ⟨h.isValid.1, h.isValid.2.2, h.isValid.2.1.symm⟩

/-- Successive runs. -/
theorem Run.append (h : Run i r M w r') (h' : Run i r' M' w' r'') :
    Run i r (M ++ M') (w' ++ w) r'' := by
  induction h with
  | nil r => rwa [List.append_nil]
  | cons h _ ih =>
    rw [← List.append_assoc]
    exact .cons h (ih h')

/-- A run ends with a run for the last events. -/
theorem Run.exists_append (h : Run i r (M ++ M') w r'') :
    ∃ r' w₁ w₂, Run i r M w₁ r' ∧ Run i r' M' w₂ r'' ∧ w = w₂ ++ w₁ := by
  induction M generalizing r w with
  | nil => exact ⟨r, [], w, .nil r, h, by rw [List.append_nil]⟩
  | cons e M ih =>
    cases h with
    | cons h hM =>
      obtain ⟨r', w₁, w₂, h1, h2, rfl⟩ := ih hM
      exact ⟨r', _, w₂, .cons h h1, h2, by rw [List.append_assoc]⟩

/-- A triple with the black labels of a row is that of a row with the same black strands. -/
theorem exists_row {t : StendhalTriple lam ν}
    (h : t.seq = (r.triple i : StendhalTriple lam ν).seq) :
    ∃ r' : StrandRow l ν, r'.order = r.order ∧ r'.triple i = t := by
  obtain ⟨q, κ⟩ := t
  subst h
  exact ⟨⟨r.order, κ⟩, rfl, rfl⟩

/-- Every local picture over a row is the piece of an event. -/
theorem exists_draws (hp : p.IsValid) (h : p.bottom = r.triple i) :
    ∃ e r', Draws i r e p r' ∧ r'.triple i = p.top := by
  rcases p with ⟨j, s⟩ | ⟨j, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩
  · obtain rfl : s = r.triple i := h
    exact ⟨_, _, .dot r j, rfl⟩
  · obtain rfl : s = r.triple i := h
    exact ⟨_, _, .cross r j hp, rfl⟩
  · obtain rfl : s = r.triple i := h
    obtain ⟨r', ho, rfl⟩ := exists_row hp.1
    exact ⟨_, _, .left r r' m ho hp, rfl⟩
  · obtain rfl : t = r.triple i := h
    obtain ⟨r', ho, rfl⟩ := exists_row hp.1.symm
    exact ⟨_, _, .right r' r m ho.symm hp, rfl⟩

/-- Every stack is the stack of some events. -/
theorem exists_run {t : StendhalTriple lam ν} (h : IsStack w (r.triple i) t) :
    ∃ M r', Run i r M w r' ∧ r'.triple i = t := by
  induction w generalizing t with
  | nil => exact ⟨[], r, .nil r, h⟩
  | cons p w ih =>
    obtain ⟨M, r', hr, ht⟩ := ih h.2.2
    obtain ⟨e, r'', he, ht'⟩ := exists_draws h.1 ht.symm
    exact ⟨M ++ [e], r'', hr.append (.cons he (.nil _)), ht'.trans h.2.1⟩

theorem lo_injective {n : ℕ} {a b : Fin (n - 1)} (h : lo a = lo b) : a = b :=
  Fin.ext (Fin.mk.inj_iff.1 h)

/-- Two rows to which the same black strand crosses the same red strand to its left are equal. -/
theorem eq_of_step (ho : r'.order = r''.order)
    {m : Fin l} (h : (r.triple i : StendhalTriple lam ν).Step m (r'.triple i))
    (h' : (r.triple i : StendhalTriple lam ν).Step m (r''.triple i)) : r' = r'' := by
  refine StrandRow.ext ho (OrderHom.ext _ _ (funext fun m' => ?_))
  by_cases hm : m' = m
  · subst hm
    exact Fin.ext (h.2.1.trans h'.2.1.symm)
  · exact (h.2.2 m' hm).trans (h'.2.2 m' hm).symm

theorem eq_of_step' (ho : r'.order = r''.order)
    {m : Fin l} (h : (r'.triple i : StendhalTriple lam ν).Step m (r.triple i))
    (h' : (r''.triple i : StendhalTriple lam ν).Step m (r.triple i)) : r' = r'' := by
  refine StrandRow.ext ho (OrderHom.ext _ _ (funext fun m' => ?_))
  by_cases hm : m' = m
  · subst hm
    exact Fin.ext (Nat.succ_injective (h.2.1.symm.trans h'.2.1))
  · exact (h.2.2 m' hm).symm.trans (h'.2.2 m' hm)

theorem hi_injective {n : ℕ} {a b : Fin (n - 1)} (h : hi a = hi b) : a = b :=
  Fin.ext (Nat.succ_injective (Fin.mk.inj_iff.1 h))

theorem lo_ne_hi {n : ℕ} (a : Fin (n - 1)) : lo a ≠ hi a := fun h => by
  have := Fin.mk.inj_iff.1 h
  omega

/-- The black strand that crosses a red strand to its left stands on the right of it, and the one
that crosses it to its right stands on its left. -/
theorem not_left_eq_right (ho : r.order = r''.order) {m m' : Fin l}
    (h : (r.triple i : StendhalTriple lam ν).Step m (r'.triple i))
    (h' : (r''.triple i : StendhalTriple lam ν).Step m' (r.triple i)) :
    s((Sum.inl m : Strand l ν), Sum.inr (r.order h.strand)) ≠
      s((Sum.inl m' : Strand l ν), Sum.inr (r''.order h'.strand)) := fun he => by
  have h1 : m = m' ∧ h.strand = h'.strand := by
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  obtain ⟨rfl, h2⟩ := h1
  have h3 := Fin.mk.inj_iff.1 h2
  have h4 := h'.2.1
  omega

/-- An event determines its piece and the row above it. -/
theorem Draws.unique (h : Draws i r e p r') (h' : Draws i r e' p' r'') (he : e = e') :
    p = p' ∧ r' = r'' := by
  cases h with
  | dot _ j =>
    cases h' with
    | dot _ j' =>
      obtain rfl : j = j' := by simpa using he
      exact ⟨rfl, rfl⟩
    | cross _ j' h' =>
      have : lo j' = hi j' := by
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simpa using h1.symm.trans h2
        · simpa using h2.symm.trans h1
      exact absurd this (lo_ne_hi j')
    | left _ _ m' ho' h' => simp at he
    | right _ _ m' ho' h' => simp at he
  | cross _ j h =>
    cases h' with
    | dot _ j' =>
      have : lo j = hi j := by
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simpa using h1.trans h2.symm
      exact absurd this (lo_ne_hi j)
    | cross _ j' h' =>
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : j = j' := lo_injective (by simpa using h1)
        exact ⟨rfl, rfl⟩
      · have h1 : lo j = hi j' := by simpa using h1
        have h2 : hi j = lo j' := by simpa using h2
        have h1 := Fin.mk.inj_iff.1 h1
        have h2 := Fin.mk.inj_iff.1 h2
        omega
    | left _ _ m' ho' h' => simp at he
    | right _ _ m' ho' h' => simp at he
  | left _ _ m ho h =>
    cases h' with
    | dot _ j' => simp at he
    | cross _ j' h' => simp at he
    | left _ _ m' ho' h' =>
      obtain rfl : m = m' := by
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      obtain rfl := eq_of_step (ho.trans ho'.symm) h h'
      exact ⟨rfl, rfl⟩
    | right _ _ m' ho' h' => exact (not_left_eq_right ho' h h' he).elim
  | right _ _ m ho h =>
    cases h' with
    | dot _ j' => simp at he
    | cross _ j' h' => simp at he
    | left _ _ m' ho' h' => exact (not_left_eq_right ho h' h he.symm).elim
    | right _ _ m' ho' h' =>
      obtain rfl : m = m' := by
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      obtain rfl := eq_of_step' (ho.symm.trans ho') h h'
      exact ⟨rfl, rfl⟩

/-- The events determine the stack and the row at the top. -/
theorem Run.unique (h : Run i r M w r') (h' : Run i r M w' r'') : w = w' ∧ r' = r'' := by
  induction h generalizing w' with
  | nil r =>
    cases h'
    exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    cases h' with
    | cons h₁ h₂ =>
      obtain ⟨rfl, rfl⟩ := h.unique h₁ rfl
      obtain ⟨rfl, rfl⟩ := ih h₂
      exact ⟨rfl, rfl⟩

/-- A piece over a row determines its event and the row above it. -/
theorem Draws.unique_of_piece (h : Draws i r e p r') (h' : Draws i r e' p' r'') (hp : p = p') :
    e = e' ∧ r' = r'' := by
  cases h with
  | dot _ j =>
    cases h' with
    | dot _ j' =>
      obtain rfl : j = j' := (Prod.mk.inj (Sum.inl.inj hp)).1
      exact ⟨rfl, rfl⟩
    | cross _ j' h' => cases hp
    | left _ _ m' ho' h' => cases hp
    | right _ _ m' ho' h' => cases hp
  | cross _ j h =>
    cases h' with
    | dot _ j' => cases hp
    | cross _ j' h' =>
      obtain rfl : j = j' := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hp))).1
      exact ⟨rfl, rfl⟩
    | left _ _ m' ho' h' => cases hp
    | right _ _ m' ho' h' => cases hp
  | left _ _ m ho h =>
    cases h' with
    | dot _ j' => cases hp
    | cross _ j' h' => cases hp
    | left _ _ m' ho' h' =>
      obtain rfl : m = m' := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hp)))).1
      obtain rfl := eq_of_step (ho.trans ho'.symm) h h'
      exact ⟨rfl, rfl⟩
    | right _ _ m' ho' h' => cases hp
  | right _ _ m ho h =>
    cases h' with
    | dot _ j' => cases hp
    | cross _ j' h' => cases hp
    | left _ _ m' ho' h' => cases hp
    | right _ _ m' ho' h' =>
      obtain rfl : m = m' := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hp)))).1
      obtain rfl := eq_of_step' (ho.symm.trans ho') h h'
      exact ⟨rfl, rfl⟩

/-- The stack determines the events and the row at the top. -/
theorem Run.unique_of_stack (h : Run i r M w r') (h' : Run i r M' w r'') :
    M = M' ∧ r' = r'' := by
  induction h generalizing M' with
  | nil r =>
    generalize hw : ([] : List (Piece lam ν)) = w at h'
    cases h' with
    | nil r => exact ⟨rfl, rfl⟩
    | cons h hM => exact (List.append_ne_nil_of_right_ne_nil _ (by simp) hw.symm).elim
  | @cons r r₁ r₂ e p M w h _ ih =>
    generalize hw : w ++ [p] = w' at h'
    cases h' with
    | nil r => exact (List.append_ne_nil_of_right_ne_nil _ (by simp) hw).elim
    | cons h₁ h₂ =>
      obtain ⟨rfl, hp⟩ := List.append_inj' hw rfl
      obtain ⟨rfl, rfl⟩ := h.unique_of_piece h₁ (List.cons.inj hp).1
      obtain ⟨rfl, rfl⟩ := ih h₂
      exact ⟨rfl, rfl⟩

/-! ### Exchanging two successive events -/

theorem neighbours_iff {j : Fin (Multiset.card ν - 1)} :
    Neighbours (r.triple i : StendhalTriple lam ν) j ↔ ∀ m, r.kappa m ≠ (j : ℕ) + 1 :=
  ⟨fun h => StendhalTriple.adjacent_of_neighbours h,
    fun h => StendhalTriple.neighbours_of_adjacent h⟩

theorem step_of_order_eq (ho : r'.order = r.order) {m : Fin l}
    (h : (r'.kappa m : ℕ) = r.kappa m + 1) (h' : ∀ a, a ≠ m → r'.kappa a = r.kappa a) :
    (r.triple i : StendhalTriple lam ν).Step m (r'.triple i) :=
  ⟨Subtype.ext (congrArg (fun σ : Equiv.Perm _ => i.1 ∘ σ) ho), h, h'⟩

/-- One red strand may be moved among the black ones when it does not pass another red one. -/
theorem exists_update (r : StrandRow l ν) (m : Fin l) (c : Fin (Multiset.card ν + 1))
    (h : ∀ a, a < m → r.kappa a ≤ c) (h' : ∀ a, m < a → c ≤ r.kappa a) :
    ∃ r' : StrandRow l ν, r'.order = r.order ∧ r'.kappa m = c ∧
      ∀ a, a ≠ m → r'.kappa a = r.kappa a := by
  refine ⟨⟨r.order, ⟨Function.update r.kappa m c, fun a b hab => ?_⟩⟩, rfl,
    Function.update_self .., fun a ha => Function.update_of_ne ha ..⟩
  rcases eq_or_ne a m with rfl | ha
  · rcases eq_or_ne b a with rfl | hb
    · exact le_rfl
    · rw [Function.update_self, Function.update_of_ne hb]
      exact h' b (lt_of_le_of_ne hab hb.symm)
  · rcases eq_or_ne b m with rfl | hb
    · rw [Function.update_self, Function.update_of_ne ha]
      exact h a (lt_of_le_of_ne hab ha)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact r.kappa.monotone hab

/-- The row after the black strands in the positions `j` and `j + 1` have changed places. -/
abbrev crossed (r : StrandRow l ν) (j : Fin (Multiset.card ν - 1)) : StrandRow l ν :=
  ⟨(Equiv.swap (lo j) (hi j)).trans r.order, r.kappa⟩

theorem crossed_order (r : StrandRow l ν) {j : Fin (Multiset.card ν - 1)}
    {x : Fin (Multiset.card ν)} (h : x ≠ lo j) (h' : x ≠ hi j) :
    (r.crossed j).order x = r.order x :=
  congrArg r.order (Equiv.swap_apply_of_ne_of_ne h h')

theorem crossed_comm (r : StrandRow l ν) {j j' : Fin (Multiset.card ν - 1)} (h : j ≠ j')
    (h1 : hi j ≠ lo j') (h2 : hi j' ≠ lo j) :
    (r.crossed j).crossed j' = (r.crossed j').crossed j := by
  have h3 : Commute (Equiv.swap (lo j) (hi j)) (Equiv.swap (lo j') (hi j')) := by
    refine (Equiv.Perm.disjoint_swap_swap ?_).commute
    have := lo_ne_hi j
    have := lo_ne_hi j'
    have h4 : lo j ≠ lo j' := fun h' => h (lo_injective h')
    have h5 : hi j ≠ hi j' := fun h' => h (Fin.ext (Nat.succ_injective (Fin.mk.inj_iff.1 h')))
    simp_all [eq_comm]
  refine StrandRow.ext (Equiv.ext fun x => congrArg r.order ?_) rfl
  exact DFunLike.congr_fun h3 x

/-- Two successive events on different strands may be exchanged, and so may their pieces. -/
theorem Draws.exists_swap (h : Draws i r e p r') (h' : Draws i r' e' p' r'')
    (he : ∀ s, ¬ (s ∈ e ∧ s ∈ e')) :
    ∃ r₁ q q', Draws i r e' q r₁ ∧ Draws i r₁ e q' r'' ∧
      (Exchange [p', p] [q', q] ∨ Exchange [q', q] [p', p]) := by
  cases h with
  | dot _ j =>
    have hj := he (Sum.inr (r.order j))
    cases h' with
    | dot _ j' =>
      refine ⟨_, _, _, .dot r j', .dot r j, .inl (.inl ⟨j', j, _, ?_, rfl, rfl⟩)⟩
      rintro rfl
      exact hj ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    | cross _ j' h' =>
      have h1 : j ≠ lo j' := by
        rintro rfl
        exact hj ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      have h2 : j ≠ hi j' := by
        rintro rfl
        exact hj ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      have h3 := Draws.dot (lam := lam) (i := i)
        (⟨(Equiv.swap (lo j') (hi j')).trans r.order, r.kappa⟩ : StrandRow l ν) j
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] at h3
      exact ⟨_, _, _, .cross r j' h', h3, .inl (.inr (.inl ⟨j', j, _, h1, h2, rfl, rfl⟩))⟩
    | left _ _ m' ho' h' =>
      refine ⟨_, _, _, .left r r'' m' ho' h', ho' ▸ .dot r'' j,
        .inl (.inr (.inr (.inr (.inl ⟨j, m', _, _, ?_, rfl, rfl⟩))))⟩
      intro h1
      refine hj ⟨Sym2.mem_mk_left _ _, ?_⟩
      rw [show j = h'.strand from Fin.ext h1]
      exact Sym2.mem_mk_right _ _
    | right _ _ m' ho' h' =>
      refine ⟨_, _, _, .right r'' r m' ho' h', ho' ▸ .dot r'' j,
        .inl (.inr (.inr (.inr (.inr (.inl ⟨j, m', _, _, ?_, rfl, rfl⟩)))))⟩
      intro h1
      refine hj ⟨Sym2.mem_mk_left _ _, ?_⟩
      rw [show j = h'.strand from Fin.ext h1, ho']
      exact Sym2.mem_mk_right _ _
  | cross _ j h =>
    have h1 := he (Sum.inr (r.order (lo j)))
    have h2 := he (Sum.inr (r.order (hi j)))
    simp only [Sym2.mem_mk_left, Sym2.mem_mk_right, true_and] at h1 h2
    cases h' with
    | dot _ j' =>
      have h3 : j' ≠ lo j := by
        rintro rfl
        simp at h2
      have h4 : j' ≠ hi j := by
        rintro rfl
        simp at h1
      exact ⟨_, _, _, by rw [crossed_order r h3 h4]; exact .dot r j', .cross r j h,
        .inr (.inr (.inl ⟨j, j', _, h3, h4, rfl, rfl⟩))⟩
    | cross _ j' h' =>
      have h3 : lo j' ≠ lo j := fun h3 => by simp [h3] at h2
      have h4 : lo j' ≠ hi j := fun h3 => by simp [h3] at h1
      have h5 : hi j' ≠ lo j := fun h3 => by simp [h3] at h2
      have h6 : hi j' ≠ hi j := fun h3 => by simp [h3] at h1
      have h7 : j ≠ j' := fun h7 => h3 (congrArg lo h7).symm
      have h8 := Draws.cross (lam := lam) (i := i) (r.crossed j') j
        (neighbours_iff.2 ((neighbours_iff (r := r)).1 h))
      rw [crossed_order r h3.symm h5.symm, crossed_order r h4.symm h6.symm] at h8
      refine ⟨r.crossed j', _, _, ?_, ?_, .inl (.inr (.inr (.inl
        ⟨j', j, r.triple i, h7.symm, h5, h4.symm, rfl, rfl⟩)))⟩
      · rw [crossed_order r h3 h4, crossed_order r h5 h6]
        exact .cross r j' (neighbours_iff.2 ((neighbours_iff (r := r.crossed j)).1 h'))
      · change Draws i _ _ _ ((r.crossed j).crossed j')
        rw [crossed_comm r h7 h4.symm h5]
        exact h8
    | left _ _ m' ho' h' =>
      obtain ⟨o, κ⟩ := r''
      obtain rfl := ho'
      have h3 : h'.strand ≠ lo j := fun h3 => by simp [h3] at h2
      have h4 : h'.strand ≠ hi j := fun h3 => by simp [h3] at h1
      have h5 : (r.triple i : StendhalTriple lam ν).Step m'
          ((⟨r.order, κ⟩ : StrandRow l ν).triple i) :=
        step_of_order_eq (r := r) (r' := ⟨r.order, κ⟩) rfl h'.2.1 h'.2.2
      refine ⟨⟨r.order, κ⟩, _, _, ?_, .cross _ j (neighbours_iff.2 fun a => ?_),
        .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, m', r.triple i, _, rfl, rfl⟩))))))⟩
      · rw [crossed_order r h3 h4]
        exact .left r ⟨r.order, κ⟩ m' rfl h5
      · rcases eq_or_ne a m' with rfl | ha
        · exact fun h6 => h3 (Fin.ext (Nat.succ_injective (h'.2.1.symm.trans h6)))
        · exact fun h6 => (neighbours_iff.1 h) a ((congrArg Fin.val (h'.2.2 a ha)).symm.trans h6)
    | right _ _ m' ho' h' =>
      obtain ⟨o, κ⟩ := r''
      obtain rfl := ho'
      have h3 : h'.strand ≠ lo j := fun h3 => by simp [h3] at h2
      have h4 : h'.strand ≠ hi j := fun h3 => by simp [h3] at h1
      have h5 : ((⟨r.order, κ⟩ : StrandRow l ν).triple i : StendhalTriple lam ν).Step m'
          (r.triple i) :=
        step_of_order_eq (r := ⟨r.order, κ⟩) (r' := r) rfl h'.2.1 h'.2.2
      refine ⟨⟨r.order, κ⟩, _, _, ?_, .cross _ j (neighbours_iff.2 fun a => ?_),
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, m', _, r.triple i, rfl, rfl⟩)))))))⟩
      · change Draws i r s(Sum.inl m', Sum.inr ((r.crossed j).order h'.strand)) _ _
        rw [crossed_order r h3 h4]
        exact .right ⟨r.order, κ⟩ r m' rfl h5
      · rcases eq_or_ne a m' with rfl | ha
        · exact fun h6 => h4 (Fin.ext h6)
        · exact fun h6 => (neighbours_iff.1 h) a ((congrArg Fin.val (h'.2.2 a ha)).trans h6)
  | left _ _ m ho h =>
    have h1 := he (Sum.inl m)
    have h2 := he (Sum.inr (r.order h.strand))
    simp only [Sym2.mem_mk_left, Sym2.mem_mk_right, true_and] at h1 h2
    cases h' with
    | dot _ j' =>
      have h3 : (j' : ℕ) ≠ r.kappa m := fun h3 => h2 (by
        rw [ho, show j' = h.strand from Fin.ext h3]
        exact Sym2.mem_mk_left _ _)
      exact ⟨_, _, _, by rw [ho]; exact .dot r j', .left r r' m ho h,
        .inr (.inr (.inr (.inr (.inl ⟨j', m, _, _, h3, rfl, rfl⟩))))⟩
    | cross _ j' h' =>
      have h3 : h.strand ≠ lo j' := fun h3 => h2 (by
        rw [h3, ho]
        exact Sym2.mem_mk_left _ _)
      have h4 : h.strand ≠ hi j' := fun h3 => h2 (by
        rw [h3, ho]
        exact Sym2.mem_mk_right _ _)
      have h7 : (r'.crossed j').order = (r.crossed j').order := congrArg (Equiv.trans _) ho
      have h5 : ((r.crossed j').triple i : StendhalTriple lam ν).Step m
          ((r'.crossed j').triple i) :=
        step_of_order_eq (r := r.crossed j') (r' := r'.crossed j') h7 h.2.1 h.2.2
      have h8 : Neighbours (r.triple i : StendhalTriple lam ν) j' := neighbours_iff.2 fun a h6 => by
        rcases eq_or_ne a m with rfl | ha
        · exact h4 (Fin.ext h6)
        · exact (neighbours_iff.1 h') a ((congrArg Fin.val (h.2.2 a ha)).trans h6)
      refine ⟨r.crossed j', _, _, by rw [ho]; exact .cross r j' h8, ?_,
        .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨j', m, r.triple i, r'.triple i, rfl, rfl⟩))))))⟩
      rw [← crossed_order r h3 h4]
      exact .left (r.crossed j') (r'.crossed j') m h7 h5
    | left _ _ m' ho' h' =>
      have hm : m' ≠ m := fun hm => h1 (Sym2.mem_iff.2 (.inl (congrArg Sum.inl hm.symm)))
      have k1 : (r'.kappa m : ℕ) = r.kappa m + 1 := h.2.1
      have k2 : (r''.kappa m' : ℕ) = r'.kappa m' + 1 := h'.2.1
      have k3 : (r'.kappa m' : ℕ) = r.kappa m' := congrArg Fin.val (h.2.2 m' hm)
      have k4 : (r''.kappa m : ℕ) = r'.kappa m := congrArg Fin.val (h'.2.2 m hm.symm)
      have h3 : (r.kappa m : ℕ) ≠ r.kappa m' := fun h3 => h2 (by
        rw [ho, show h.strand = h'.strand from Fin.ext (h3.trans k3.symm)]
        exact Sym2.mem_mk_right _ _)
      obtain ⟨r₁, ho₁, hk, hk'⟩ := exists_update r m' (r''.kappa m')
        (fun a ha => by
          have : (r.kappa a : ℕ) ≤ r.kappa m' := r.kappa.monotone ha.le
          exact Fin.le_def.2 (by omega))
        (fun a ha => by
          rcases eq_or_ne a m with rfl | ham
          · have : (r.kappa m' : ℕ) ≤ r.kappa a := r.kappa.monotone ha.le
            exact Fin.le_def.2 (by omega)
          · exact (r''.kappa.monotone ha.le).trans_eq
              ((h'.2.2 a ha.ne').trans (h.2.2 a ham)))
      have k5 : (r₁.kappa m : ℕ) = r.kappa m := congrArg Fin.val (hk' m hm.symm)
      have h5 : (r.triple i : StendhalTriple lam ν).Step m' (r₁.triple i) :=
        step_of_order_eq ho₁ (by omega) hk'
      have ho₂ : r''.order = r₁.order := ho'.trans (ho.trans ho₁.symm)
      have h6 : (r₁.triple i : StendhalTriple lam ν).Step m (r''.triple i) :=
        step_of_order_eq ho₂ (by omega) fun a ha => by
          rcases eq_or_ne a m' with rfl | ham
          · exact hk.symm
          · exact (h'.2.2 a ham).trans ((h.2.2 a ha).trans (hk' a ham).symm)
      refine ⟨r₁, _, _, ?_, ?_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨m, m', _, _, r₁.triple i, _, hm.symm, rfl, rfl⟩))))))))⟩
      · rw [ho, show h'.strand = h5.strand from Fin.ext k3]
        exact .left r r₁ m' ho₁ h5
      · rw [← ho₁, show h.strand = h6.strand from Fin.ext k5.symm]
        exact .left r₁ r'' m ho₂ h6
    | right _ _ m' ho' h' =>
      have hm : m' ≠ m := fun hm => h1 (Sym2.mem_iff.2 (.inl (congrArg Sum.inl hm.symm)))
      have k1 : (r'.kappa m : ℕ) = r.kappa m + 1 := h.2.1
      have k2 : (r'.kappa m' : ℕ) = r''.kappa m' + 1 := h'.2.1
      have k3 : (r'.kappa m' : ℕ) = r.kappa m' := congrArg Fin.val (h.2.2 m' hm)
      have k4 : (r'.kappa m : ℕ) = r''.kappa m := congrArg Fin.val (h'.2.2 m hm.symm)
      obtain ⟨r₁, ho₁, hk, hk'⟩ := exists_update r m' (r''.kappa m')
        (fun a ha => by
          have h3 : (r''.kappa a : ℕ) ≤ r''.kappa m' := r''.kappa.monotone ha.le
          rcases eq_or_ne a m with rfl | ham
          · exact Fin.le_def.2 (by omega)
          · exact ((h.2.2 a ham).symm.trans (h'.2.2 a ha.ne)).trans_le h3)
        (fun a ha => by
          have : (r.kappa m' : ℕ) ≤ r.kappa a := r.kappa.monotone ha.le
          exact Fin.le_def.2 (by omega))
      have k5 : (r₁.kappa m : ℕ) = r.kappa m := congrArg Fin.val (hk' m hm.symm)
      have k6 : (r''.kappa m' : ℕ) = r₁.kappa m' := congrArg Fin.val hk.symm
      have h5 : (r₁.triple i : StendhalTriple lam ν).Step m' (r.triple i) :=
        step_of_order_eq ho₁.symm (by omega) fun a ha => (hk' a ha).symm
      have ho₂ : r''.order = r₁.order := ho'.symm.trans (ho.trans ho₁.symm)
      have h6 : (r₁.triple i : StendhalTriple lam ν).Step m (r''.triple i) :=
        step_of_order_eq ho₂ (by omega) fun a ha => by
          rcases eq_or_ne a m' with rfl | ham
          · exact hk.symm
          · exact (h'.2.2 a ham).symm.trans ((h.2.2 a ha).trans (hk' a ham).symm)
      refine ⟨r₁, _, _, ?_, ?_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨m, m', _, _, r₁.triple i, _, hm.symm, rfl, rfl⟩)))))))))⟩
      · rw [ho₂, show h'.strand = h5.strand from Fin.ext k6]
        exact .right r₁ r m' ho₁.symm h5
      · rw [← ho₁, show h.strand = h6.strand from Fin.ext k5.symm]
        exact .left r₁ r'' m ho₂ h6
  | right _ _ m ho h =>
    have h1 := he (Sum.inl m)
    have h2 := he (Sum.inr (r'.order h.strand))
    simp only [Sym2.mem_mk_left, Sym2.mem_mk_right, true_and] at h1 h2
    cases h' with
    | dot _ j' =>
      have h3 : (j' : ℕ) ≠ r'.kappa m := fun h3 => h2 (by
        rw [show j' = h.strand from Fin.ext h3]
        exact Sym2.mem_mk_left _ _)
      exact ⟨_, _, _, by rw [← ho]; exact .dot r j', .right r' r m ho h,
        .inr (.inr (.inr (.inr (.inr (.inl ⟨j', m, _, _, h3, rfl, rfl⟩)))))⟩
    | cross _ j' h' =>
      have h3 : h.strand ≠ lo j' := fun h3 => h2 (by
        rw [h3]
        exact Sym2.mem_mk_left _ _)
      have h4 : h.strand ≠ hi j' := fun h3 => h2 (by
        rw [h3]
        exact Sym2.mem_mk_right _ _)
      have h7 : (r.crossed j').order = (r'.crossed j').order := congrArg (Equiv.trans _) ho
      have h5 : ((r'.crossed j').triple i : StendhalTriple lam ν).Step m
          ((r.crossed j').triple i) :=
        step_of_order_eq (r := r'.crossed j') (r' := r.crossed j') h7 h.2.1 h.2.2
      have h8 : Neighbours (r.triple i : StendhalTriple lam ν) j' := neighbours_iff.2 fun a h6 => by
        rcases eq_or_ne a m with rfl | ha
        · exact h3 (Fin.ext (Nat.succ_injective (h.2.1.symm.trans h6)))
        · exact (neighbours_iff.1 h') a ((congrArg Fin.val (h.2.2 a ha)).symm.trans h6)
      refine ⟨r.crossed j', _, _, by rw [← ho]; exact .cross r j' h8, ?_,
        .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨j', m, r'.triple i, r.triple i, rfl, rfl⟩)))))))⟩
      rw [← crossed_order r' h3 h4]
      exact .right (r'.crossed j') (r.crossed j') m h7 h5
    | left _ _ m' ho' h' =>
      have hm : m' ≠ m := fun hm => h1 (Sym2.mem_iff.2 (.inl (congrArg Sum.inl hm.symm)))
      have k1 : (r.kappa m : ℕ) = r'.kappa m + 1 := h.2.1
      have k2 : (r''.kappa m' : ℕ) = r'.kappa m' + 1 := h'.2.1
      have k3 : (r.kappa m' : ℕ) = r'.kappa m' := congrArg Fin.val (h.2.2 m' hm)
      have k4 : (r''.kappa m : ℕ) = r'.kappa m := congrArg Fin.val (h'.2.2 m hm.symm)
      obtain ⟨r₁, ho₁, hk, hk'⟩ := exists_update r m' (r''.kappa m')
        (fun a ha => by
          have : (r.kappa a : ℕ) ≤ r.kappa m' := r.kappa.monotone ha.le
          exact Fin.le_def.2 (by omega))
        (fun a ha => by
          have h3 : (r''.kappa m' : ℕ) ≤ r''.kappa a := r''.kappa.monotone ha.le
          rcases eq_or_ne a m with rfl | ham
          · exact Fin.le_def.2 (by omega)
          · exact Fin.le_def.2 (h3.trans_eq (congrArg Fin.val
              ((h'.2.2 a ha.ne').trans (h.2.2 a ham).symm))))
      have k5 : (r₁.kappa m : ℕ) = r.kappa m := congrArg Fin.val (hk' m hm.symm)
      have h5 : (r.triple i : StendhalTriple lam ν).Step m' (r₁.triple i) :=
        step_of_order_eq ho₁ (by omega) hk'
      have ho₂ : r₁.order = r''.order := ho₁.trans (ho.trans ho'.symm)
      have h6 : (r''.triple i : StendhalTriple lam ν).Step m (r₁.triple i) :=
        step_of_order_eq ho₂ (by omega) fun a ha => by
          rcases eq_or_ne a m' with rfl | ham
          · exact hk
          · exact (hk' a ham).trans ((h.2.2 a ha).trans (h'.2.2 a ham).symm)
      refine ⟨r₁, _, _, ?_, ?_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨m', m, _, r₁.triple i, r'.triple i, _, hm, rfl, rfl⟩)))))))))⟩
      · rw [← ho, show h'.strand = h5.strand from Fin.ext k3.symm]
        exact .left r r₁ m' ho₁ h5
      · rw [← ho', show h.strand = h6.strand from Fin.ext k4.symm]
        exact .right r'' r₁ m ho₂ h6
    | right _ _ m' ho' h' =>
      have hm : m' ≠ m := fun hm => h1 (Sym2.mem_iff.2 (.inl (congrArg Sum.inl hm.symm)))
      have k1 : (r.kappa m : ℕ) = r'.kappa m + 1 := h.2.1
      have k2 : (r'.kappa m' : ℕ) = r''.kappa m' + 1 := h'.2.1
      have k3 : (r.kappa m' : ℕ) = r'.kappa m' := congrArg Fin.val (h.2.2 m' hm)
      have k4 : (r'.kappa m : ℕ) = r''.kappa m := congrArg Fin.val (h'.2.2 m hm.symm)
      have h3 : (r'.kappa m : ℕ) ≠ r''.kappa m' := fun h3 => h2 (by
        rw [ho', show h.strand = h'.strand from Fin.ext h3]
        exact Sym2.mem_mk_right _ _)
      obtain ⟨r₁, ho₁, hk, hk'⟩ := exists_update r m' (r''.kappa m')
        (fun a ha => by
          have h3 : (r''.kappa a : ℕ) ≤ r''.kappa m' := r''.kappa.monotone ha.le
          rcases eq_or_ne a m with rfl | ham
          · exact Fin.le_def.2 (by omega)
          · exact ((h.2.2 a ham).trans (h'.2.2 a ha.ne)).trans_le h3)
        (fun a ha => by
          have : (r.kappa m' : ℕ) ≤ r.kappa a := r.kappa.monotone ha.le
          exact Fin.le_def.2 (by omega))
      have k5 : (r₁.kappa m : ℕ) = r.kappa m := congrArg Fin.val (hk' m hm.symm)
      have k6 : (r''.kappa m' : ℕ) = r₁.kappa m' := congrArg Fin.val hk.symm
      have h5 : (r₁.triple i : StendhalTriple lam ν).Step m' (r.triple i) :=
        step_of_order_eq ho₁.symm (by omega) fun a ha => (hk' a ha).symm
      have ho₂ : r₁.order = r''.order := ho₁.trans (ho.trans ho')
      have h6 : (r''.triple i : StendhalTriple lam ν).Step m (r₁.triple i) :=
        step_of_order_eq ho₂ (by omega) fun a ha => by
          rcases eq_or_ne a m' with rfl | ham
          · exact hk
          · exact (hk' a ham).trans ((h.2.2 a ha).trans (h'.2.2 a ham))
      refine ⟨r₁, _, _, ?_, ?_, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨m', m, _, _, r₁.triple i, _, hm, rfl, rfl⟩)))))))))⟩
      · rw [← ho₂, show h'.strand = h5.strand from Fin.ext k6]
        exact .right r₁ r m' ho₁.symm h5
      · rw [ho', show h.strand = h6.strand from Fin.ext k4]
        exact .right r'' r₁ m ho₂ h6

theorem mk_eq_of_exchange {s t : StendhalTriple lam ν} {u v x y : List (Piece lam ν)}
    (h : Exchange x y ∨ Exchange y x) (hw : IsStack w s t) (hw' : IsStack w' s t)
    (hx : w = u ++ x ++ v) (hy : w' = u ++ y ++ v) :
    StendhalDiagram.mk w hw = StendhalDiagram.mk w' hw' := by
  rcases h with h | h
  · exact Quot.sound ⟨u, v, x, y, h, hx, hy⟩
  · exact (Quot.sound ⟨u, v, y, x, h, hy, hx⟩ :
      StendhalDiagram.mk w' hw' = StendhalDiagram.mk w hw).symm

/-- A swap keeps the two rows and the diagram. -/
theorem Run.swap (h : Run i r M w r') (hM : Swap M M') :
    ∃ (w' : List (Piece lam ν)) (h' : Run i r M' w' r'),
      StendhalDiagram.mk w h.isStack = StendhalDiagram.mk w' h'.isStack := by
  obtain ⟨u, v, e, e', he, rfl, rfl⟩ := hM
  obtain ⟨r₁, w₁, w₂, h1, h2, rfl⟩ := h.exists_append
  cases h2 with
  | cons h2 h3 =>
    cases h3 with
    | @cons _ r₃ _ _ p' _ w₃ h3 h4 =>
      obtain ⟨r₂, q, q', h5, h6, h7⟩ := h2.exists_swap h3 he
      have h8 := h1.append (.cons h5 (.cons h6 h4))
      refine ⟨_, h8, ?_⟩
      exact mk_eq_of_exchange h7 _ _ (u := w₃) (v := w₁) (by simp) (by simp)

theorem Draws.of_dot {j : Fin (Multiset.card ν)} {s : StendhalTriple lam ν}
    (h : Draws i r e (StendhalDiagram.dot j s) r') :
    r' = r ∧ e = s(Sum.inr (r.order j), Sum.inr (r.order j)) := by
  cases h
  exact ⟨rfl, rfl⟩

theorem Draws.of_cross {j : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (h : Draws i r e (StendhalDiagram.cross j s) r') :
    r' = r.crossed j ∧ e = s(Sum.inr (r.order (lo j)), Sum.inr (r.order (hi j))) ∧
      ∀ m, r.kappa m ≠ (j : ℕ) + 1 := by
  cases h with
  | cross _ _ h => exact ⟨rfl, rfl, neighbours_iff.1 h⟩

theorem Draws.of_left {m : Fin l} {s t : StendhalTriple lam ν}
    (h : Draws i r e (StendhalDiagram.left m s t) r') :
    t = r'.triple i ∧ r'.order = r.order ∧ (r'.kappa m : ℕ) = r.kappa m + 1 ∧
      (∀ a, a ≠ m → r'.kappa a = r.kappa a) ∧
      ∃ b : Fin (Multiset.card ν), (b : ℕ) = r.kappa m ∧ e = s(Sum.inl m, Sum.inr (r.order b)) := by
  cases h with
  | left _ _ _ ho h => exact ⟨rfl, ho, h.2.1, h.2.2, h.strand, rfl, rfl⟩

theorem Draws.of_right {m : Fin l} {s t : StendhalTriple lam ν}
    (h : Draws i r e (StendhalDiagram.right m s t) r') :
    s = r'.triple i ∧ r.order = r'.order ∧ (r.kappa m : ℕ) = r'.kappa m + 1 ∧
      (∀ a, a ≠ m → r.kappa a = r'.kappa a) ∧
      ∃ b : Fin (Multiset.card ν), (b : ℕ) = r'.kappa m ∧
        e = s(Sum.inl m, Sum.inr (r'.order b)) := by
  cases h with
  | right _ _ _ ho h => exact ⟨rfl, ho, h.2.1, h.2.2, h.strand, rfl, rfl⟩

theorem eq_of_triple_eq (ho : r'.order = r''.order)
    (h : (r'.triple i : StendhalTriple lam ν) = r''.triple i) : r' = r'' :=
  StrandRow.ext ho (congrArg StendhalTriple.kappa h)

/-- When the pieces of two successive events may be exchanged, the events are on different
strands, and they are exchanged. -/
theorem events_of_exchange {q q' : Piece lam ν} {f f' : Sym2 (Strand l ν)} {r₁ r₂ : StrandRow l ν}
    (hE : Exchange [p', p] [q', q]) (h : Draws i r e p r') (h' : Draws i r' e' p' r'')
    (g : Draws i r f q r₁) (g' : Draws i r₁ f' q' r₂) :
    f = e' ∧ f' = e ∧ r₂ = r'' ∧ ∀ s, ¬ (s ∈ e ∧ s ∈ e') := by
  rcases hE with ⟨a, b, s, hab, hp, hq⟩ | ⟨a, b, s, h1, h2, hp, hq⟩ |
    ⟨a, b, s, h1, h2, h3, hp, hq⟩ | ⟨b, m, s, t, hb, hp, hq⟩ | ⟨b, m, s, t, hb, hp, hq⟩ |
    ⟨a, m, s, t, hp, hq⟩ | ⟨a, m, s, t, hp, hq⟩ | ⟨m, m', s, t, t', u, hm, hp, hq⟩ |
    ⟨m, m', s, t, t', u, hm, hp, hq⟩ | ⟨m, m', s, t, t', u, hm, hp, hq⟩ <;>
    simp only [List.cons.injEq, and_true] at hp hq <;>
    obtain ⟨rfl, rfl⟩ := hp <;> obtain ⟨rfl, rfl⟩ := hq
  · obtain ⟨rfl, rfl⟩ := h.of_dot
    obtain ⟨rfl, rfl⟩ := h'.of_dot
    obtain ⟨rfl, rfl⟩ := g.of_dot
    obtain ⟨rfl, rfl⟩ := g'.of_dot
    refine ⟨rfl, rfl, rfl, fun x hx => hab ?_⟩
    simp only [Sym2.mem_iff, or_self] at hx
    simpa using hx.2.symm.trans hx.1
  · obtain ⟨rfl, rfl⟩ := h.of_dot
    obtain ⟨rfl, rfl, -⟩ := h'.of_cross
    obtain ⟨rfl, rfl, -⟩ := g.of_cross
    obtain ⟨rfl, rfl⟩ := g'.of_dot
    refine ⟨rfl, by rw [crossed_order r' h1 h2], rfl, fun x hx => ?_⟩
    simp only [Sym2.mem_iff, or_self] at hx
    rcases hx with ⟨rfl, h3 | h3⟩
    · exact h1 (by simpa using h3)
    · exact h2 (by simpa using h3)
  · obtain ⟨rfl, rfl, -⟩ := h.of_cross
    obtain ⟨rfl, rfl, -⟩ := h'.of_cross
    obtain ⟨rfl, rfl, -⟩ := g.of_cross
    obtain ⟨rfl, rfl, -⟩ := g'.of_cross
    have h4 : lo a ≠ lo b := fun h4 => h1 (lo_injective h4)
    have h5 : hi a ≠ hi b := fun h5 => h1 (hi_injective h5)
    rw [crossed_order r h4 h3.symm, crossed_order r h2 h5, crossed_order r h4.symm h2.symm,
      crossed_order r h3 h5.symm]
    refine ⟨rfl, rfl, crossed_comm r h1 h2 h3, fun x hx => ?_⟩
    simp only [Sym2.mem_iff] at hx
    rcases hx with ⟨rfl | rfl, h6 | h6⟩
    · exact h4 (by simpa using h6.symm)
    · exact h2 (by simpa using h6.symm)
    · exact h3 (by simpa using h6)
    · exact h5 (by simpa using h6.symm)
  · obtain ⟨rfl, rfl⟩ := h.of_dot
    obtain ⟨ht, ho, -, -, c, hc, rfl⟩ := h'.of_left
    obtain ⟨ht', ho', -, -, c', hc', rfl⟩ := g.of_left
    obtain ⟨rfl, rfl⟩ := g'.of_dot
    obtain rfl : c = c' := Fin.ext (hc.trans hc'.symm)
    refine ⟨rfl, by rw [ho'], eq_of_triple_eq (ho'.trans ho.symm) (ht'.symm.trans ht),
      fun x hx => ?_⟩
    simp only [Sym2.mem_iff, or_self] at hx
    rcases hx with ⟨rfl, h1 | h1⟩
    · simp at h1
    · obtain rfl : b = c := by simpa using h1
      exact hb (hc.trans (congrArg Fin.val (congrArg (fun s => s.kappa m) h.isValid.2.1.symm)))
  · obtain ⟨rfl, rfl⟩ := h.of_dot
    obtain ⟨hs, ho, -, -, c, hc, rfl⟩ := h'.of_right
    obtain ⟨hs', ho', -, -, c', hc', rfl⟩ := g.of_right
    obtain ⟨rfl, rfl⟩ := g'.of_dot
    obtain rfl := eq_of_triple_eq (ho'.symm.trans ho) (hs'.symm.trans hs)
    obtain rfl : c = c' := Fin.ext (hc.trans hc'.symm)
    refine ⟨rfl, by rw [ho], rfl, fun x hx => ?_⟩
    simp only [Sym2.mem_iff, or_self] at hx
    rcases hx with ⟨rfl, h1 | h1⟩
    · simp at h1
    · rw [ho] at h1
      obtain rfl : b = c := by simpa using h1
      exact hb (hc.trans (congrArg Fin.val (congrArg (fun s => s.kappa m) hs.symm)))
  · obtain ⟨ht, ho, hk, -, c, hc, rfl⟩ := h.of_left
    obtain ⟨rfl, rfl, hn'⟩ := h'.of_cross
    obtain ⟨rfl, rfl, hn⟩ := g.of_cross
    obtain ⟨ht', ho', -, -, c', hc', rfl⟩ := g'.of_left
    obtain rfl : c = c' := Fin.ext (hc.trans hc'.symm)
    have h1 : c ≠ lo a := fun h1 => hn' m (hk.trans (by rw [← hc, h1]; rfl))
    have h2 : c ≠ hi a := fun h2 => hn m (by rw [← hc, h2]; rfl)
    refine ⟨by rw [ho], by rw [crossed_order r h1 h2], eq_of_triple_eq (lam := lam) (i := i)
      (ho'.trans (congrArg (Equiv.trans _) ho.symm)) (ht'.symm.trans (congrArg _ ht)),
      fun x hx => ?_⟩
    rw [ho] at hx
    simp only [Sym2.mem_iff] at hx
    rcases hx with ⟨rfl | rfl, h3 | h3⟩
    · simp at h3
    · simp at h3
    · exact h1 (by simpa using h3)
    · exact h2 (by simpa using h3)
  · obtain ⟨hs, ho, hk, -, c, hc, rfl⟩ := h.of_right
    obtain ⟨rfl, rfl, hn'⟩ := h'.of_cross
    obtain ⟨rfl, rfl, hn⟩ := g.of_cross
    obtain ⟨hs', ho', hk', -, c', hc', rfl⟩ := g'.of_right
    obtain rfl : c = c' := Fin.ext (by
      have hk' : (r.kappa m : ℕ) = r₂.kappa m + 1 := hk'
      omega)
    have h1 : c ≠ lo a := fun h1 => hn m (hk.trans (by rw [← hc, h1]; rfl))
    have h2 : c ≠ hi a := fun h2 => hn' m (by rw [← hc, h2]; rfl)
    refine ⟨by rw [ho], by rw [← ho', crossed_order r h1 h2, ho], eq_of_triple_eq (lam := lam)
      (i := i) (ho'.symm.trans (congrArg (Equiv.trans _) ho)) (hs'.symm.trans (congrArg _ hs)),
      fun x hx => ?_⟩
    simp only [Sym2.mem_iff] at hx
    rcases hx with ⟨rfl | rfl, h3 | h3⟩
    · simp at h3
    · simp at h3
    · exact h1 (by simpa using h3)
    · exact h2 (by simpa using h3)
  · obtain ⟨ht, ho, hk, hn, c, hc, rfl⟩ := h.of_left
    obtain ⟨hu, ho', -, -, d, hd, rfl⟩ := h'.of_left
    obtain ⟨ht', ho₁, hk₁, hn₁, d', hd', rfl⟩ := g.of_left
    obtain ⟨hu', ho₂, -, -, c', hc', rfl⟩ := g'.of_left
    have h1 : (r'.kappa m' : ℕ) = r.kappa m' := congrArg Fin.val (hn m' hm.symm)
    have h2 : (r₁.kappa m : ℕ) = r.kappa m := congrArg Fin.val (hn₁ m hm)
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : d = d' := Fin.ext (by omega)
    refine ⟨by rw [ho], by rw [ho₁], eq_of_triple_eq ((ho₂.trans ho₁).trans (ho'.trans ho).symm)
      (hu'.symm.trans hu), fun x hx => ?_⟩
    rw [ho] at hx
    simp only [Sym2.mem_iff] at hx
    rcases hx with ⟨rfl | rfl, h3 | h3⟩
    · exact hm (Sum.inl.inj h3)
    · simp at h3
    · simp at h3
    · obtain rfl : c = d := by simpa using h3
      rcases lt_or_gt_of_ne hm with h4 | h4
      · have : (r'.kappa m : ℕ) ≤ r'.kappa m' := r'.kappa.monotone h4.le
        omega
      · have : (r₁.kappa m' : ℕ) ≤ r₁.kappa m := r₁.kappa.monotone h4.le
        omega
  · obtain ⟨ht, ho, hk, hn, c, hc, rfl⟩ := h.of_right
    obtain ⟨hu, ho', hk', hn', d, hd, rfl⟩ := h'.of_right
    obtain ⟨ht', ho₁, hk₁, hn₁, d', hd', rfl⟩ := g.of_right
    obtain ⟨hu', ho₂, hk₂, hn₂, c', hc', rfl⟩ := g'.of_right
    have h1 : (r.kappa m : ℕ) = r'.kappa m := congrArg Fin.val (hn m hm)
    have h2 : (r.kappa m' : ℕ) = r₁.kappa m' := congrArg Fin.val (hn₁ m' hm.symm)
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : d = d' := Fin.ext (by omega)
    have h5 : r₂ = r'' := eq_of_triple_eq ((ho₁.trans ho₂).symm.trans (ho.trans ho'))
      (hu'.symm.trans hu)
    refine ⟨by rw [← ho', ← ho, ho₁], by rw [← ho₂, ← ho₁, ho], h5, fun x hx => ?_⟩
    rw [ho'] at hx
    simp only [Sym2.mem_iff] at hx
    rcases hx with ⟨rfl | rfl, h3 | h3⟩
    · exact hm (Sum.inl.inj h3).symm
    · simp at h3
    · simp at h3
    · obtain rfl : c = d := by simpa using h3
      rcases lt_or_gt_of_ne hm with h4 | h4
      · have : (r'.kappa m : ℕ) ≤ r'.kappa m' := r'.kappa.monotone h4.le
        omega
      · have : (r₁.kappa m' : ℕ) ≤ r₁.kappa m := r₁.kappa.monotone h4.le
        omega
  · obtain ⟨ht, ho, hk, hn, c, hc, rfl⟩ := h.of_left
    obtain ⟨hu, ho', hk', hn', d, hd, rfl⟩ := h'.of_right
    obtain ⟨ht', ho₁, hk₁, hn₁, d', hd', rfl⟩ := g.of_right
    obtain ⟨hu', ho₂, hk₂, hn₂, c', hc', rfl⟩ := g'.of_left
    have h1 : (r'.kappa m' : ℕ) = r.kappa m' := congrArg Fin.val (hn m' hm.symm)
    have h2 : (r.kappa m : ℕ) = r₁.kappa m := congrArg Fin.val (hn₁ m hm)
    have h3 : (r'.kappa m : ℕ) = r''.kappa m := congrArg Fin.val (hn' m hm)
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : d = d' := Fin.ext (by omega)
    refine ⟨by rw [← ho₁, ← ho', ho], by rw [ho₁], eq_of_triple_eq
      ((ho₂.trans ho₁.symm).trans (ho.symm.trans ho')) (hu'.symm.trans hu), fun x hx => ?_⟩
    rw [← ho', ho] at hx
    simp only [Sym2.mem_iff] at hx
    rcases hx with ⟨rfl | rfl, h3 | h3⟩
    · exact hm (Sum.inl.inj h3)
    · simp at h3
    · simp at h3
    · obtain rfl : c = d := by simpa using h3
      rcases lt_or_gt_of_ne hm with h4 | h4
      · have : (r''.kappa m : ℕ) ≤ r''.kappa m' := r''.kappa.monotone h4.le
        omega
      · have : (r.kappa m' : ℕ) ≤ r.kappa m := r.kappa.monotone h4.le
        omega

/-- A run starts with a run for the lower part of its stack. -/
theorem Run.exists_append_stack {w₁ w₂ : List (Piece lam ν)} (h : Run i r M (w₂ ++ w₁) r') :
    ∃ r₁ M₁ M₂, Run i r M₁ w₁ r₁ ∧ Run i r₁ M₂ w₂ r' ∧ M = M₁ ++ M₂ := by
  generalize hw : w₂ ++ w₁ = w at h
  induction h generalizing w₁ with
  | nil r =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hw
    exact ⟨r, [], [], .nil r, .nil r, rfl⟩
  | cons h hM ih =>
    rcases List.eq_nil_or_concat' w₁ with rfl | ⟨w₁, p', rfl⟩
    · rw [List.append_nil] at hw
      subst hw
      exact ⟨_, [], _, .nil _, .cons h hM, rfl⟩
    · rw [← List.append_assoc] at hw
      obtain ⟨hw', hp⟩ := List.append_inj' hw rfl
      obtain rfl := (List.cons.inj hp).1
      obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := ih hw'
      exact ⟨r₁, _, M₂, .cons h h1, h2, rfl⟩

theorem Run.exists_pair (h : Run i r M [p', p] r'') :
    ∃ e e' r', M = [e, e'] ∧ Draws i r e p r' ∧ Draws i r' e' p' r'' := by
  have h1 : ∀ {r r' : StrandRow l ν} {M : List (Sym2 (Strand l ν))} {p : Piece lam ν},
      Run i r M [p] r' → ∃ e, M = [e] ∧ Draws i r e p r' := fun {r r' M p} h => by
    generalize hw : [p] = w at h
    cases h with
    | nil => cases hw
    | cons h hM =>
      obtain ⟨hw', hp⟩ := List.append_inj' (s₁ := []) hw rfl
      obtain rfl := (List.cons.inj hp).1
      subst hw'
      obtain ⟨rfl, rfl⟩ := hM.unique_of_stack (.nil _)
      exact ⟨_, rfl, h⟩
  obtain ⟨r', M₁, M₂, h2, h3, rfl⟩ := h.exists_append_stack (w₂ := [p']) (w₁ := [p])
  obtain ⟨e, rfl, h4⟩ := h1 h2
  obtain ⟨e', rfl, h5⟩ := h1 h3
  exact ⟨e, e', r', rfl, h4, h5⟩

theorem exists_pair_of_exchange {x y : List (Piece lam ν)} (h : Exchange x y) :
    ∃ p p' q q', x = [p', p] ∧ y = [q', q] := by
  rcases h with ⟨a, b, s, hab, hp, hq⟩ | ⟨a, b, s, h1, h2, hp, hq⟩ |
    ⟨a, b, s, h1, h2, h3, hp, hq⟩ | ⟨b, m, s, t, hb, hp, hq⟩ | ⟨b, m, s, t, hb, hp, hq⟩ |
    ⟨a, m, s, t, hp, hq⟩ | ⟨a, m, s, t, hp, hq⟩ | ⟨m, m', s, t, t', u, hm, hp, hq⟩ |
    ⟨m, m', s, t, t', u, hm, hp, hq⟩ | ⟨m, m', s, t, t', u, hm, hp, hq⟩ <;>
  exact ⟨_, _, _, _, hp, hq⟩

/-- Runs whose stacks differ by a slide have the same row at the top, and their events differ by a
swap. -/
theorem Run.swap_of_slide (h : Run i r M w r') (h' : Run i r M' w' r'') (hw : Slide w w') :
    Swap M M' ∧ r'' = r' := by
  obtain ⟨u, v, x, y, hE, rfl, rfl⟩ := hw
  obtain ⟨p, p', q, q', rfl, rfl⟩ := exists_pair_of_exchange hE
  obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := h.exists_append_stack
  obtain ⟨r₁', M₁', M₂', h1', h2', rfl⟩ := h'.exists_append_stack
  obtain ⟨rfl, rfl⟩ := h1.unique_of_stack h1'
  obtain ⟨r₂, N₁, N₂, h3, h4, rfl⟩ := h2.exists_append_stack
  obtain ⟨r₂', N₁', N₂', h3', h4', rfl⟩ := h2'.exists_append_stack
  obtain ⟨e, e', r₃, rfl, h5, h6⟩ := h3.exists_pair
  obtain ⟨f, f', r₄, rfl, h7, h8⟩ := h3'.exists_pair
  obtain ⟨rfl, rfl, rfl, he⟩ := events_of_exchange hE h5 h6 h7 h8
  obtain ⟨rfl, rfl⟩ := h4.unique_of_stack h4'
  exact ⟨⟨M₁, N₂, _, _, he, by simp, by simp⟩, rfl⟩

/-- Events with the same diagram are the same on every strand, in the same order. -/
theorem Run.filter_eq (h : Run i r M w r') (h' : Run i r M' w' r'')
    (e : r'.triple i = (r''.triple i : StendhalTriple lam ν))
    (hw : StendhalDiagram.mk w h.isStack = StendhalDiagram.mk w' (e ▸ h'.isStack)) :
    r' = r'' ∧ ∀ s, M.filter (fun e => decide (s ∈ e)) = M'.filter (fun e => decide (s ∈ e)) := by
  have h1 : ∀ {t : StendhalTriple lam ν}
      {x y : {w : List (Piece lam ν) // IsStack w (r.triple i) t}},
      Relation.EqvGen (fun x y => Slide x.1 y.1) x y → ∀ {M M' r₁ r₂}, Run i r M x.1 r₁ →
        Run i r M' y.1 r₂ → r₁ = r₂ ∧ ∀ s, M.filter (fun e => decide (s ∈ e)) =
          M'.filter (fun e => decide (s ∈ e)) := fun {t x y} hxy => by
    induction hxy with
    | rel x y hxy =>
      intro M M' r₁ r₂ h h'
      obtain ⟨h1, rfl⟩ := h.swap_of_slide h' hxy
      exact ⟨rfl, h1.filter_eq⟩
    | refl x =>
      intro M M' r₁ r₂ h h'
      obtain ⟨rfl, rfl⟩ := h.unique_of_stack h'
      exact ⟨rfl, fun _ => rfl⟩
    | symm x y _ ih =>
      intro M M' r₁ r₂ h h'
      obtain ⟨h1, h2⟩ := ih h' h
      exact ⟨h1.symm, fun s => (h2 s).symm⟩
    | trans x y z _ _ ih ih' =>
      intro M M' r₁ r₂ h h'
      obtain ⟨M₀, r₀, h₀, -⟩ := exists_run y.2
      obtain ⟨h1, h2⟩ := ih h h₀
      obtain ⟨h3, h4⟩ := ih' h₀ h'
      exact ⟨h1.trans h3, fun s => (h2 s).trans (h4 s)⟩
  exact h1 (Quot.eqvGen_exact hw) h h'

end StrandRow

end KLR
