import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Lemmas.Links2.CycleSurgery

/-!
# Cyclic orders and marked plaquettes under moves on fat graphs

The cyclic orders at the vertices of a fat graph are the cycles of a permutation, and its plaquettes
are those of another one. This file follows both when an edge is contracted, a vertex is expanded,
and links slide along another link.
-/

open Equiv Equiv.Perm

namespace FatGraph

variable {V L : Type*} (Γ : FatGraph V L)

theorem target_eq_of_sameCycle {i j : L} (h : Γ.next.SameCycle i j) : Γ.target i = Γ.target j :=
  SameCycle.rel_of_forall_rel_apply (r := fun i j => Γ.target i = Γ.target j)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (fun i => (Γ.target_next i).symm) h

theorem reverse_eq_or_eq_iff {e i : L} :
    Γ.reverse i = e ∨ Γ.reverse i = Γ.reverse e ↔ i = e ∨ i = Γ.reverse e := by
  have h : Function.Involutive Γ.reverse := Γ.reverse_reverse
  rw [h.injective.eq_iff, h.eq_iff, or_comm]

section Contract

open Classical

variable {e i j : L}

/-- The cyclic orders after the contraction of the edge `e`, as a permutation of all links that
fixes both ends of `e`. -/
noncomputable def joinNext (e : L) : Perm L :=
  ((Γ.next * swap e (Γ.reverse e)).takeOut e).takeOut (Γ.reverse e)

theorem joinNext_eq_or_eq_iff : Γ.joinNext e i = e ∨ Γ.joinNext e i = Γ.reverse e ↔
    i = e ∨ i = Γ.reverse e := by
  have h1 : Γ.joinNext e (Γ.reverse e) = Γ.reverse e := takeOut_self _
  have h2 : Γ.joinNext e e = e := by
    rw [joinNext, takeOut_apply_of_ne _ (Γ.reverse_ne e).symm] <;> rw [takeOut_self]
    exact (Γ.reverse_ne e).symm
  constructor <;> rintro (h | h)
  · exact .inl ((Γ.joinNext e).injective (h.trans h2.symm))
  · exact .inr ((Γ.joinNext e).injective (h.trans h1.symm))
  · exact .inl (h ▸ h2)
  · exact .inr (h ▸ h1)

/-- A function of the links that takes the same value on a link and the next one, and at both ends
of `e`, is also constant on the joined cyclic orders. -/
theorem apply_joinNext {β : Sort*} {f : L → β} (hf : ∀ i, f (Γ.next i) = f i)
    (he : f (Γ.reverse e) = f e) : f (Γ.joinNext e i) = f i := by
  have h (i) : f ((Γ.next * swap e (Γ.reverse e)) i) = f i := by
    rw [mul_apply, hf, swap_apply_def]
    split_ifs with h1 h2
    exacts [he.trans (congrArg f h1.symm), he.symm.trans (congrArg f h2.symm), rfl]
  have h' (i) : f ((Γ.next * swap e (Γ.reverse e)).takeOut e i) = f i := by
    rw [apply_takeOut _ f (h e), h]
  rw [joinNext, apply_takeOut _ f (h' _), h']

/-- The links that end at one vertex after the contraction are on one cycle. -/
theorem sameCycle_joinNext (he : Γ.source e ≠ Γ.target e) (hi : ¬ (i = e ∨ i = Γ.reverse e))
    (hj : ¬ (j = e ∨ j = Γ.reverse e))
    (h : (if Γ.target i = Γ.source e then Γ.target e else Γ.target i) =
      if Γ.target j = Γ.source e then Γ.target e else Γ.target j) :
    (Γ.joinNext e).SameCycle i j := by
  have := Γ.finite_links
  have hne : ¬ Γ.next.SameCycle e (Γ.reverse e) := fun h => he (Γ.target_eq_of_sameCycle h).symm
  rw [not_or] at hi hj
  rw [joinNext, sameCycle_takeOut_iff _ hi.2 hj.2, sameCycle_takeOut_iff _ hi.1 hj.1]
  have h1 {k l : L} (h : Γ.target k = Γ.target l) :
      (Γ.next * swap e (Γ.reverse e)).SameCycle k l :=
    .mul_swap_of_not_sameCycle hne (Γ.sameCycle _ _ h)
  have h2 := sameCycle_mul_swap_self_of_not_sameCycle hne
  split_ifs at h with hi' hj' hj'
  · exact h1 (hi'.trans hj'.symm)
  · exact ((h1 hi').trans h2.symm).trans (h1 h)
  · exact ((h1 h).trans h2).trans (h1 hj').symm
  · exact h1 h

/-- The plaquettes keep their marks when an edge is left out of their boundaries. -/
theorem reverse_joinNext_mem_marked (hi : ¬ (i = e ∨ i = Γ.reverse e)) :
    Γ.reverse (Γ.joinNext e i) ∈ Γ.marked ↔ i ∈ Γ.marked := by
  let f (i : L) : Prop := Γ.reverse i ∈ Γ.marked
  have h (i) : f ((Γ.next * swap e (Γ.reverse e)) i) ↔ swap e (Γ.reverse e) i ∈ Γ.marked :=
    Γ.marked_face _
  have h1 (i) : f ((Γ.next * swap e (Γ.reverse e)).takeOut e i) =
      f ((Γ.next * swap e (Γ.reverse e)) i) :=
    apply_takeOut _ f (propext ((h e).trans (by rw [swap_apply_left])))
  have h2 := apply_takeOut ((Γ.next * swap e (Γ.reverse e)).takeOut e) (a := Γ.reverse e) (i := i) f
    ((h1 _).trans (propext ((h _).trans (by rw [swap_apply_right]; simp [f, Γ.reverse_reverse]))))
  refine (iff_of_eq (h2.trans (h1 i))).trans ((h i).trans ?_)
  rw [not_or] at hi
  rw [swap_apply_of_ne_of_ne hi.1 hi.2]

/-- Away from `e` the cyclic orders stay. -/
theorem joinNext_apply_of_ne (hi : ¬ (i = e ∨ i = Γ.reverse e)) (h : Γ.next i ≠ e)
    (h' : Γ.next i ≠ Γ.reverse e) : Γ.joinNext e i = Γ.next i := by
  rw [not_or] at hi
  have h1 : (Γ.next * swap e (Γ.reverse e)) i = Γ.next i := by
    rw [mul_apply, swap_apply_of_ne_of_ne hi.1 hi.2]
  have h2 : (Γ.next * swap e (Γ.reverse e)).takeOut e i = Γ.next i := by
    rw [takeOut_apply_of_ne _ hi.1 (h1 ▸ h), h1]
  rw [joinNext, takeOut_apply_of_ne _ hi.2 (h2 ▸ h'), h2]

/-- The link before `e` is followed by the links after the reversal of `e`. -/
theorem joinNext_apply_of_next_eq (hi : ¬ (i = e ∨ i = Γ.reverse e)) (h : Γ.next i = e) :
    Γ.joinNext e i =
      if Γ.next (Γ.reverse e) = Γ.reverse e then Γ.next e else Γ.next (Γ.reverse e) := by
  rw [not_or] at hi
  have h1 : (Γ.next * swap e (Γ.reverse e)) i = e := by
    rw [mul_apply, swap_apply_of_ne_of_ne hi.1 hi.2, h]
  have h2 : (Γ.next * swap e (Γ.reverse e)).takeOut e i = Γ.next (Γ.reverse e) := by
    rw [takeOut_apply_of_eq _ h1, mul_apply, swap_apply_left]
  split_ifs with h3
  · have h4 : (Γ.next * swap e (Γ.reverse e)) (Γ.reverse e) = Γ.next e := by
      rw [mul_apply, swap_apply_right]
    rw [joinNext, takeOut_apply_of_eq _ (h2.trans h3), takeOut_apply_of_ne _ (Γ.reverse_ne e), h4]
    rw [h4]
    exact fun h5 => hi.1 (Γ.next.injective (h.trans h5.symm))
  · rw [joinNext, takeOut_apply_of_ne _ hi.2 (h2 ▸ h3), h2]

/-- The link before the reversal of `e` is followed by the links after `e`. -/
theorem joinNext_apply_of_next_eq_reverse (hi : ¬ (i = e ∨ i = Γ.reverse e))
    (h : Γ.next i = Γ.reverse e) :
    Γ.joinNext e i = if Γ.next e = e then Γ.next (Γ.reverse e) else Γ.next e := by
  rw [not_or] at hi
  have h1 : (Γ.next * swap e (Γ.reverse e)) i = Γ.reverse e := by
    rw [mul_apply, swap_apply_of_ne_of_ne hi.1 hi.2, h]
  have h2 : (Γ.next * swap e (Γ.reverse e)).takeOut e i = Γ.reverse e := by
    rw [takeOut_apply_of_ne _ hi.1 (h1.trans_ne (Γ.reverse_ne e)), h1]
  have h4 : (Γ.next * swap e (Γ.reverse e)) (Γ.reverse e) = Γ.next e := by
    rw [mul_apply, swap_apply_right]
  rw [joinNext, takeOut_apply_of_eq _ h2]
  split_ifs with h3
  · rw [takeOut_apply_of_eq _ (h4.trans h3), mul_apply, swap_apply_left]
  · rw [takeOut_apply_of_ne _ (Γ.reverse_ne e) (h4 ▸ h3), h4]

/-- The contracted vertex has no link exactly when `e` was an edge on its own. -/
theorem forall_ite_target_ne_iff (he : Γ.source e ≠ Γ.target e) :
    (∀ i, ¬ (i = e ∨ i = Γ.reverse e) →
      (if Γ.target i = Γ.source e then Γ.target e else Γ.target i) ≠ Γ.target e) ↔
      Γ.next e = e ∧ Γ.next (Γ.reverse e) = Γ.reverse e := by
  constructor
  · intro h
    refine ⟨by_contra fun h' => h (Γ.next e) ?_ ?_, by_contra fun h' =>
      h (Γ.next (Γ.reverse e)) ?_ ?_⟩
    · exact not_or.2 ⟨h', fun h1 => he ((congrArg Γ.target h1).symm.trans (Γ.target_next e))⟩
    · rw [Γ.target_next, ite_eq_left_iff]
      exact fun _ => rfl
    · exact not_or.2 ⟨fun h1 => he ((Γ.target_next _).symm.trans (congrArg Γ.target h1)), h'⟩
    · exact if_pos (Γ.target_next _)
  · rintro ⟨h1, h2⟩ i hi
    rw [not_or] at hi
    split_ifs with h
    · exact fun _ => hi.2 ((Γ.sameCycle i _ h).symm.eq_of_left h2).symm
    · exact fun h => hi.1 ((Γ.sameCycle i _ h).symm.eq_of_left h1).symm

/-- A vertex without links, old or new, has no link after the contraction. -/
theorem ite_target_ne (he : Γ.source e ≠ Γ.target e) (hi : ¬ (i = e ∨ i = Γ.reverse e)) {x : V}
    (hx : x ∈ Γ.markedVertices ∨ x = Γ.target e ∧ e ∈ Γ.marked ∧ Γ.next e = e ∧
      Γ.next (Γ.reverse e) = Γ.reverse e) :
    (if Γ.target i = Γ.source e then Γ.target e else Γ.target i) ≠ x := by
  rcases hx with hx | ⟨rfl, -, hx⟩
  · split_ifs
    exacts [Γ.target_ne_markedVertices e x hx, Γ.target_ne_markedVertices i x hx]
  · exact (Γ.forall_ite_target_ne_iff he).2 hx i hi

end Contract

section Expand

open Classical

variable (a b : L)

/-- The cyclic orders after a new edge is added, with the end `inr false` after `a` and the end
`inr true` after `b`. -/
noncomputable def insertNext : Perm (L ⊕ Bool) :=
  Γ.next.sumCongr 1 * swap (.inl a) (.inr false) * swap (.inl b) (.inr true)

/-- The cyclic orders after the expansion of a vertex into an edge with the ends `inr true` and
`inr false`. -/
noncomputable def expandNext : Perm (L ⊕ Bool) :=
  Γ.insertNext a b * swap (.inr true) (.inr false)

variable {a b} {i j : L} {k l : L ⊕ Bool}

theorem expandNext_inl_of_ne (ha : i ≠ a) (hb : i ≠ b) :
    Γ.expandNext a b (.inl i) = .inl (Γ.next i) := by
  simp [expandNext, insertNext, swap_apply_of_ne_of_ne, ha, hb]

theorem expandNext_inl_left (hab : a ≠ b) : Γ.expandNext a b (.inl a) = .inr false := by
  simp [expandNext, insertNext, swap_apply_of_ne_of_ne, hab]

theorem expandNext_inl_right : Γ.expandNext a b (.inl b) = .inr true := by
  simp [expandNext, insertNext, swap_apply_def]

theorem expandNext_inr_true : Γ.expandNext a b (.inr true) = .inl (Γ.next a) := by
  simp [expandNext, insertNext, swap_apply_def]

theorem expandNext_inr_false (hab : a ≠ b) :
    Γ.expandNext a b (.inr false) = .inl (Γ.next b) := by
  simp [expandNext, insertNext, swap_apply_of_ne_of_ne, hab.symm]

theorem expandNext_self_inr_false : Γ.expandNext a a (.inr false) = .inr false := by
  simp [expandNext, insertNext]

theorem sameCycle_sumCongr (h : Γ.next.SameCycle i j) :
    (Γ.next.sumCongr (1 : Perm Bool)).SameCycle (.inl i) (.inl j) :=
  h.rel_of_forall_rel_apply
    (r := fun i j => (Γ.next.sumCongr (1 : Perm Bool)).SameCycle (.inl i) (.inl j))
    ⟨fun _ => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
    fun i => ⟨1, by simp⟩

/-- The links at one vertex are on one cycle, also with the ends of the new edge. -/
theorem sameCycle_insertNext (hab : Γ.target a = Γ.target b)
    (h : Sum.elim Γ.target (fun _ => Γ.target a) k = Sum.elim Γ.target (fun _ => Γ.target a) l) :
    (Γ.insertNext a b).SameCycle k l := by
  have := Γ.finite_links
  have hN (s : Bool) (i : L) : ¬ (Γ.next.sumCongr 1).SameCycle (.inl i) (.inr s) := fun h =>
    Sum.inl_ne_inr (h.symm.eq_of_left (by simp [Function.IsFixedPt])).symm
  have h1 : ¬ (Γ.next.sumCongr 1 * swap (Sum.inl a : L ⊕ Bool) (.inr false)).SameCycle (.inl b)
      (.inr true) := fun h => Sum.inl_ne_inr (h.symm.eq_of_left (by simp [Function.IsFixedPt,
        swap_apply_of_ne_of_ne])).symm
  have h2 {i j : L} (h : Γ.target i = Γ.target j) :
      (Γ.insertNext a b).SameCycle (.inl i) (.inl j) :=
    ((Γ.sameCycle_sumCongr (Γ.sameCycle _ _ h)).mul_swap_of_not_sameCycle (hN _ _))
      |>.mul_swap_of_not_sameCycle h1
  have h3 (s : Bool) : (Γ.insertNext a b).SameCycle (.inl a) (.inr s) := by
    cases s
    · exact (sameCycle_mul_swap_self_of_not_sameCycle (hN _ _)).mul_swap_of_not_sameCycle h1
    · exact (h2 hab).trans (sameCycle_mul_swap_self_of_not_sameCycle h1)
  rcases k with i | s <;> rcases l with j | t
  · exact h2 h
  · exact (h2 h).trans (h3 t)
  · exact (h3 s).symm.trans (h2 h)
  · exact (h3 s).symm.trans (h3 t)

/-- The new vertex has the links after `a` up to `b`, and one end of the new edge. -/
theorem sameCycle_expandNext_iff (hab : Γ.target a = Γ.target b) :
    (Γ.expandNext a b).SameCycle (.inr true) k ↔ Sum.elim (· ∈ Γ.next.arc a b) (· = true) k := by
  have := Γ.finite_links
  rcases k with i | s | s
  · rw [← Γ.expandNext_inl_right, sameCycle_apply_left]
    refine (CombinatorialMapB.sameCycle_iff_of_firstReturn (Γ.expandNext a b) (Γ.next * swap a b)
      Sum.inl Sum.inl_injective (fun i => ?_) b i).symm
    by_cases h : i = a ∨ i = b
    · refine ⟨1, ?_, ?_⟩
      · rcases eq_or_ne i b with rfl | hb
        · simp [expandNext_inl_right, expandNext_inr_true]
        · obtain rfl := h.resolve_right hb
          simp [expandNext_inl_left, expandNext_inr_false, hb]
      · rintro m hm ⟨j, hj⟩
        obtain rfl : m = 0 := by omega
        rcases eq_or_ne i b with rfl | hb
        · simp [expandNext_inl_right] at hj
        · obtain rfl := h.resolve_right hb
          simp [expandNext_inl_left, hb] at hj
    · rw [not_or] at h
      exact ⟨0, by simp [expandNext_inl_of_ne, swap_apply_of_ne_of_ne, h.1, h.2], by simp⟩
  · simp only [Sum.elim_inr, Bool.false_eq_true, iff_false]
    exact not_sameCycle_mul_swap_self_of_sameCycle (by simp) (Γ.sameCycle_insertNext hab rfl)
  · simp [SameCycle.refl]

/-- The vertex at which a link ends does not change along the cyclic order. -/
theorem elim_target_expandNext (hab : Γ.target a = Γ.target b) :
    Sum.elim Γ.target (fun _ => Γ.target a) (Γ.expandNext a b k) =
      Sum.elim Γ.target (fun _ => Γ.target a) k := by
  set t : L ⊕ Bool → V := Sum.elim Γ.target fun _ => Γ.target a
  have h (k) : t (Γ.next.sumCongr (1 : Perm Bool) k) = t k := by
    rcases k with i | s
    exacts [Γ.target_next i, rfl]
  have h1 : t (.inl a) = t (.inr false) := rfl
  have h2 : t (.inl b) = t (.inr true) := hab.symm
  have h3 : t (.inr true) = t (.inr false) := rfl
  rw [expandNext, insertNext, mul_apply, mul_apply, mul_apply, h, apply_swap_eq_self h1,
    apply_swap_eq_self h2, apply_swap_eq_self h3]

/-- The vertex at which a link ends after the expansion. -/
theorem elim_expand_target (hab : Γ.target a = Γ.target b) :
    Sum.elim (fun i => if i ∈ Γ.next.arc a b then none else some (Γ.target i))
      (fun s => if s then none else some (Γ.target a)) k =
      if (Γ.expandNext a b).SameCycle (.inr true) k then none else
        some (Sum.elim Γ.target (fun _ => Γ.target a) k) := by
  rcases k with i | s
  · exact if_congr (Γ.sameCycle_expandNext_iff (k := .inl i) hab).symm rfl rfl
  · exact if_congr (Γ.sameCycle_expandNext_iff (k := .inr s) hab).symm rfl rfl

/-- The links that end at one vertex after the expansion are on one cycle. -/
theorem sameCycle_expandNext (hab : Γ.target a = Γ.target b)
    (hk : ¬ (Γ.expandNext a b).SameCycle (.inr true) k)
    (hl : ¬ (Γ.expandNext a b).SameCycle (.inr true) l)
    (h : Sum.elim Γ.target (fun _ => Γ.target a) k = Sum.elim Γ.target (fun _ => Γ.target a) l) :
    (Γ.expandNext a b).SameCycle k l := by
  have := Γ.finite_links
  rcases (sameCycle_iff_mul_swap_of_sameCycle (p := Sum.inr true) (q := Sum.inr false) (by simp)
    (Γ.sameCycle_insertNext hab rfl) k l).1 (Γ.sameCycle_insertNext hab h) with h | h | h
  exacts [h, (hk h.1.symm).elim, (hl h.2).elim]

/-- The new edge lies on the plaquettes that follow `a` and `b`. -/
theorem elim_expandNext_mem_marked :
    Sum.elim id (fun s => if s then a else b) (Sum.map Γ.reverse not (Γ.expandNext a b k)) ∈
      Γ.marked ↔ Sum.elim id (fun s => if s then a else b) k ∈ Γ.marked := by
  let f : L ⊕ Bool → Prop := Sum.elim (· ∈ Γ.marked) fun s => (if s then b else a) ∈ Γ.marked
  have h (k) : Sum.elim id (fun s => if s then a else b)
      (Sum.map Γ.reverse not (Γ.next.sumCongr (1 : Perm Bool) k)) ∈ Γ.marked ↔ f k := by
    rcases k with i | s | s
    exacts [Γ.marked_face i, Iff.rfl, Iff.rfl]
  have h1 : f (.inl a) = f (.inr false) := rfl
  have h2 : f (.inl b) = f (.inr true) := rfl
  rw [expandNext, insertNext, mul_apply, mul_apply, mul_apply, h, apply_swap_eq_self h1,
    apply_swap_eq_self h2]
  rcases k with i | s | s <;> simp [f, swap_apply_of_ne_of_ne]

end Expand

section Slide

open Classical

variable (a b : L)

/-- The cyclic orders after the links after `a` up to `b` have slid along the next link. -/
noncomputable def slideNext : Perm L :=
  Γ.next * swap a b * swap b (Γ.reverse (Γ.next b))

variable {a b} {i j : L}

/-- The vertex at which a link ends after the slide does not change along the cyclic order. -/
theorem ite_target_slideNext (hab : Γ.target a = Γ.target b)
    (h' : Γ.reverse (Γ.next b) ∉ Γ.next.arc a b) :
    (if Γ.slideNext a b i ∈ Γ.next.arc a b then Γ.source (Γ.next b) else
      Γ.target (Γ.slideNext a b i)) =
      if i ∈ Γ.next.arc a b then Γ.source (Γ.next b) else Γ.target i := by
  set t : L → V := fun i => if i ∈ Γ.next.arc a b then Γ.source (Γ.next b) else Γ.target i
  have h (i) : t ((Γ.next * swap a b) i) = t i := by
    have h1 : (Γ.next * swap a b) i ∈ Γ.next.arc a b ↔ i ∈ Γ.next.arc a b := sameCycle_apply_right
    simp only [t, h1]
    rw [mul_apply, Γ.target_next, apply_swap_eq_self hab]
  have h1 : t b = t (Γ.reverse (Γ.next b)) := by
    simp only [t, right_mem_arc, if_true, if_neg h']
    rfl
  change t (Γ.slideNext a b i) = t i
  rw [slideNext, mul_apply, h, apply_swap_eq_self h1]

/-- The links that end at one vertex after the slide are on one cycle. -/
theorem sameCycle_slideNext (hab : Γ.target a = Γ.target b)
    (h' : Γ.reverse (Γ.next b) ∉ Γ.next.arc a b)
    (h : (if i ∈ Γ.next.arc a b then Γ.source (Γ.next b) else Γ.target i) =
      if j ∈ Γ.next.arc a b then Γ.source (Γ.next b) else Γ.target j) :
    (Γ.slideNext a b).SameCycle i j := by
  have := Γ.finite_links
  have h1 {k l : L} (hkl : (Γ.next * swap a b).SameCycle k l) : (Γ.slideNext a b).SameCycle k l :=
    hkl.mul_swap_of_not_sameCycle h'
  have h2 : (Γ.slideNext a b).SameCycle b (Γ.reverse (Γ.next b)) :=
    sameCycle_mul_swap_self_of_not_sameCycle h'
  have h3 {k l : L} (hk : k ∉ Γ.next.arc a b) (hl : l ∉ Γ.next.arc a b)
      (hkl : Γ.target k = Γ.target l) : (Γ.slideNext a b).SameCycle k l :=
    h1 (sameCycle_mul_swap_of_notMem_arc _ (Γ.sameCycle _ _ hab) hk hl (Γ.sameCycle _ _ hkl))
  split_ifs at h with hi hj hj
  · exact h1 (hi.symm.trans hj)
  · exact ((h1 hi).symm.trans h2).trans (h3 h' hj h)
  · exact (h3 hi h' h).trans (h2.symm.trans (h1 hj))
  · exact h3 hi hj h

/-- The link along which the others slide is afterwards on the plaquette that follows `a`. -/
theorem ite_slideNext_mem_marked (h : Γ.next b ∉ Γ.next.arc a b)
    (h' : Γ.reverse (Γ.next b) ∉ Γ.next.arc a b) :
    (if Γ.reverse (Γ.slideNext a b i) = Γ.reverse (Γ.next b) then a else
      Γ.reverse (Γ.slideNext a b i)) ∈ Γ.marked ↔
      (if i = Γ.reverse (Γ.next b) then a else i) ∈ Γ.marked := by
  have hab : a ≠ b := by
    rintro rfl
    exact h (apply_left_mem_arc _)
  have hb : b ≠ Γ.reverse (Γ.next b) := fun hb => h' (hb ▸ right_mem_arc _)
  have hr : Function.Involutive Γ.reverse := Γ.reverse_reverse
  let f (i : L) : Prop := (if i = b then a else i) ∈ Γ.marked
  have h1 (i) : (if Γ.reverse (Γ.next i) = Γ.reverse (Γ.next b) then a else
      Γ.reverse (Γ.next i)) ∈ Γ.marked ↔ f i := by
    simp only [f, hr.injective.eq_iff, Γ.next.injective.eq_iff]
    split_ifs
    exacts [Iff.rfl, Γ.marked_face i]
  have h2 : f a = f b := by simp [f]
  rw [slideNext, mul_apply, mul_apply, h1, apply_swap_eq_self h2]
  by_cases hi : i = b
  · rw [hi, swap_apply_left, if_neg hb]
    exact (iff_of_eq (congrArg (· ∈ Γ.marked) (if_neg hb.symm))).trans (Γ.marked_face b)
  · by_cases hi' : i = Γ.reverse (Γ.next b)
    · simp [f, hi']
    · simp [f, swap_apply_of_ne_of_ne, hi, hi']

end Slide

end FatGraph
