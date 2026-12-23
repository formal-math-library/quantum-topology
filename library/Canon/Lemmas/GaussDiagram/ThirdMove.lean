/-
The chain of second moves that changes the version of a third Reidemeister move on a Gauss
diagram.
-/
import Canon.GaussDiagram.Reidemeister

/-!
# Changing the version of a third move on a Gauss diagram

The third Reidemeister move on Gauss diagrams, `GaussDiagramB.VirtualEquiv.IsOmega3Move`, comes in
eight versions, one for each choice of the signs of its three arrows.  Together with the second
move, any one of them gives all the others (Östlund): a third move is the composite of a second
move that adds two arrows next to the triangle, a third move on one of the new arrows and two of
the old ones, in which one sign is the opposite one, and a second move that removes the other new
arrow together with the third old one.  This file builds the diagrams of that chain for a triangle
in any Gauss diagram, and proves that its first and last steps are second moves.

## Main definitions and results

* `GaussDiagramB.substCycle`, `GaussDiagramB.substEnds`: substitution of words for the entries of a
  cyclic word, and the Gauss diagram obtained by substituting words for the arrow ends.
* `GaussDiagramB.addPair`: a Gauss diagram with two more arrows next to two given ends, and
  `GaussDiagramB.isOmega2Move_addPair`: adding them is a second move.
* `GaussDiagramB.addPairSwap`, `GaussDiagramB.swapEnds`: the diagrams after the exchange of ends,
  and `GaussDiagramB.isOmega2Move_swapEnds_addPairSwap`: removing the first new arrow together with
  an old one is a second move.
* `GaussDiagramB.eqvGen_of_addPair`: the chain.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-! ### Substitution in cyclic words -/

section Subst

variable {α β γ : Type*}

/-- Replacing the entries of two lists that are rotations of each other by words gives rotations
of each other. -/
theorem isRotated_flatMap (f : α → List β) {l₁ l₂ : List α} (h : l₁ ~r l₂) :
    l₁.flatMap f ~r l₂.flatMap f := by
  obtain ⟨k, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
  have e : l₁.flatMap f =
      (l₁.take (k % l₁.length)).flatMap f ++ (l₁.drop (k % l₁.length)).flatMap f := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [e]
  exact List.isRotated_append

/-- The cyclic word obtained from a cyclic word by replacing every entry `x` by the word `f x`. -/
def substCycle (f : α → List β) : Cycle α → Cycle β :=
  Quotient.map' (List.flatMap f) fun _ _ h => isRotated_flatMap f h

/-- On the cycle of a list, `substCycle f` is the cycle of `List.flatMap f`. -/
theorem substCycle_coe (f : α → List β) (l : List α) :
    substCycle f (l : Cycle α) = (l.flatMap f : Cycle β) :=
  rfl

/-- The members of `substCycle f s` are the members of the words `f x`, `x ∈ s`. -/
theorem mem_substCycle {f : α → List β} {s : Cycle α} {y : β} :
    y ∈ substCycle f s ↔ ∃ x ∈ s, y ∈ f x := by
  induction s using Quotient.inductionOn' with
  | h l => exact List.mem_flatMap

/-- `substCycle f s` has no repetition as soon as `s` has none, no word `f x` has one, and
words of distinct members of `s` are disjoint. -/
theorem nodup_substCycle {f : α → List β} {s : Cycle α} (hs : s.Nodup)
    (hf : ∀ x ∈ s, (f x).Nodup) (hd : ∀ x ∈ s, ∀ x' ∈ s, ∀ y, y ∈ f x → y ∈ f x' → x = x') :
    (substCycle f s).Nodup := by
  induction s using Quotient.inductionOn' with
  | h l =>
    show (l.flatMap f).Nodup
    rw [List.nodup_flatMap]
    refine ⟨hf, List.Pairwise.imp_of_mem ?_ hs⟩
    intro a b ha hb hab
    exact List.disjoint_left.2 fun y hy hy' => hab (hd a ha b hb y hy hy')

/-- Mapping a function over `substCycle f s` maps it over each substituted word. -/
theorem map_substCycle (g : β → γ) (f : α → List β) (s : Cycle α) :
    (substCycle f s).map g = substCycle (fun x => (f x).map g) s := by
  induction s using Quotient.inductionOn' with
  | h l =>
    show ((l.flatMap f).map g : Cycle γ) = (l.flatMap fun x => (f x).map g : Cycle γ)
    rw [List.map_flatMap]

/-- `Cycle.map g` is the substitution of the one-letter word `[g x]` for each `x`. -/
theorem map_eq_substCycle (g : α → β) (s : Cycle α) : s.map g = substCycle (fun x => [g x]) s := by
  induction s using Quotient.inductionOn' with
  | h l =>
    show ((l.map g : List β) : Cycle β) = (l.flatMap fun x => [g x] : Cycle β)
    rw [List.map_eq_flatMap]

/-- Filtering `substCycle f s` filters each substituted word. -/
theorem filterCycle_substCycle (p : β → Bool) (f : α → List β) (s : Cycle α) :
    filterCycle p (substCycle f s) = substCycle (fun x => (f x).filter p) s := by
  induction s using Quotient.inductionOn' with
  | h l =>
    show ((l.flatMap f).filter p : Cycle β) = (l.flatMap fun x => (f x).filter p : Cycle β)
    rw [List.filter_flatMap]

/-- `substCycle f s` only depends on the values of `f` on the members of `s`. -/
theorem substCycle_congr {f g : α → List β} {s : Cycle α} (h : ∀ x ∈ s, f x = g x) :
    substCycle f s = substCycle g s := by
  induction s using Quotient.inductionOn' with
  | h l =>
    show (l.flatMap f : Cycle β) = (l.flatMap g : Cycle β)
    rw [List.flatMap_congr h]

/-- Two substitutions in a cyclic word without repetition agree if they agree away from two
consecutive entries and replace these two entries by the same word. -/
theorem substCycle_cons_cons {f g : α → List β} {x y : α} {l : List α}
    (hn : (x :: y :: l).Nodup) (h : f x ++ f y = g x ++ g y)
    (hoff : ∀ e, e ≠ x → e ≠ y → f e = g e) :
    substCycle f ((x :: y :: l : List α) : Cycle α) =
      substCycle g ((x :: y :: l : List α) : Cycle α) := by
  show (((x :: y :: l).flatMap f : List β) : Cycle β) = ((x :: y :: l).flatMap g : List β)
  have hl : l.flatMap f = l.flatMap g := by
    refine List.flatMap_congr fun e he => hoff e ?_ ?_
    · rintro rfl
      exact (List.nodup_cons.1 hn).1 (List.mem_cons_of_mem _ he)
    · rintro rfl
      exact (List.nodup_cons.1 (List.nodup_cons.1 hn).2).1 he
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
    ← List.append_assoc, ← List.append_assoc, h, hl]

end Subst

/-! ### The step along the circles, read on words -/

/-- A product of permutations that all fix `x` fixes `x`. -/
private theorem prod_apply_of_forall_fix {α : Type*} (l : List (Equiv.Perm α)) (x : α)
    (h : ∀ p ∈ l, p x = x) : l.prod x = x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    exact h p List.mem_cons_self

/-- A product of permutations of which only the `i`-th one moves `x`, while the others fix `x`
and its image, acts on `x` as the `i`-th one. -/
private theorem prod_map_apply {ι α : Type*} (f : ι → Equiv.Perm α) (l : List ι) (hl : l.Nodup)
    (i : ι) (hi : i ∈ l) (x : α) (h : ∀ j, j ≠ i → f j x = x ∧ f j (f i x) = f i x) :
    (l.map f).prod x = f i x := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [List.nodup_cons] at hl
    by_cases hji : j = i
    · subst hji
      rw [prod_apply_of_forall_fix]
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      exact (h k fun hkj => hl.1 (hkj ▸ hk)).1
    · have hi' : i ∈ l := by
        rcases List.mem_cons.1 hi with rfl | h'
        · exact absurd rfl hji
        · exact h'
      rw [ih hl.2 hi']
      exact (h j hji).2

/-- The successor in a cyclic word given by a list is the cyclic successor in the list. -/
private theorem cycle_next_eq {α : Type*} [DecidableEq α] (s : Cycle α) (l : List α)
    (hs : s = (l : Cycle α)) (hn : s.Nodup) (x : α) (hx : x ∈ s) (hx' : x ∈ l) :
    s.next hn x hx = l.next x hx' := by
  subst hs
  rfl

/-- On the ends of a circle, `next` is the successor in the cyclic word of that circle. -/
theorem next_eq_cycle_next (D : GaussDiagramB n) {i : Fin n} {x : Fin D.arrows × Bool}
    (hx : x ∈ D.circle i) : D.next x = (D.circle i).next (D.nodup i) x hx := by
  have huniq : ∀ (y : Fin D.arrows × Bool) (j : Fin n), y ∈ D.circle i → y ∈ D.circle j →
      j = i := by
    intro y j hi hj
    obtain ⟨i₀, h₀⟩ := D.mem_iff y
    rw [(h₀ j).1 hj, (h₀ i).1 hi]
  rw [← Cycle.formPerm_apply_mem_eq_next]
  unfold next
  rw [List.ofFn_eq_map]
  refine prod_map_apply (fun j => (D.circle j).formPerm (D.nodup j)) _ (List.nodup_finRange n) i
    (List.mem_finRange i) x ?_
  intro j hj
  constructor
  · exact Cycle.formPerm_eq_self_of_notMem _ _ _ fun hxj => hj (huniq x j hx hxj)
  · refine Cycle.formPerm_eq_self_of_notMem _ _ _ fun hxj => hj (huniq _ j ?_ hxj)
    rw [Cycle.formPerm_apply_mem_eq_next _ _ _ hx]
    exact Cycle.next_mem _ _ _ _

/-- Two consecutive entries of the word of a circle: the second is the `next` of the first. -/
theorem next_eq_of_circle_eq (D : GaussDiagramB n) {i : Fin n} {l₁ l₂ : List (Fin D.arrows × Bool)}
    {x y : Fin D.arrows × Bool}
    (h : D.circle i = ((l₁ ++ x :: y :: l₂ : List _) : Cycle (Fin D.arrows × Bool))) :
    D.next x = y := by
  have hrot : D.circle i = ((x :: y :: (l₂ ++ l₁) : List _) : Cycle (Fin D.arrows × Bool)) := by
    rw [h]
    exact Cycle.coe_eq_coe.2 (by simpa using List.isRotated_append (l := l₁) (l' := x :: y :: l₂))
  have hx : x ∈ D.circle i := by rw [hrot]; exact List.mem_cons_self
  rw [D.next_eq_cycle_next hx,
    cycle_next_eq (D.circle i) _ hrot (D.nodup i) x hx List.mem_cons_self]
  exact List.next_cons_cons_eq _ _ _ _

/-- If `next x = y` and `y ≠ x`, then the word of the circle of `x` can be read as `x`, `y`
followed by the other ends. -/
theorem exists_circle_eq_of_next_eq (D : GaussDiagramB n) {i : Fin n} {x y : Fin D.arrows × Bool}
    (hx : x ∈ D.circle i) (h : D.next x = y) (hne : x ≠ y) :
    ∃ l, D.circle i = ((x :: y :: l : List _) : Cycle (Fin D.arrows × Bool)) := by
  have hc : D.circle i = ((Quotient.out (D.circle i) : List _) : Cycle (Fin D.arrows × Bool)) :=
    (Quotient.out_eq (D.circle i)).symm
  have hx' : x ∈ (Quotient.out (D.circle i) : List _) := by
    have := hx
    rw [hc] at this
    exact this
  obtain ⟨s, t, hst⟩ := List.append_of_mem hx'
  have hrot : D.circle i = ((x :: (t ++ s) : List _) : Cycle (Fin D.arrows × Bool)) := by
    rw [hc, hst]
    exact Cycle.coe_eq_coe.2 (by simpa using List.isRotated_append (l := s) (l' := x :: t))
  have hnext : D.next x = (x :: (t ++ s)).next x List.mem_cons_self := by
    rw [D.next_eq_cycle_next hx]
    exact cycle_next_eq (D.circle i) _ hrot (D.nodup i) x hx List.mem_cons_self
  cases hts : t ++ s with
  | nil =>
    exfalso
    apply hne
    rw [← h, hnext]
    simp only [hts]
    exact (List.next_singleton _ _ _).symm
  | cons y' l =>
    refine ⟨l, ?_⟩
    rw [hrot, hts]
    have : y' = y := by
      rw [← h, hnext]
      simp only [hts]
      exact (List.next_cons_cons_eq _ _ _ _).symm
    rw [this]

/-- Two substitutions in the word of a circle agree if they agree away from two consecutive ends
`u`, `next u` and replace these two ends by the same word. -/
theorem substCycle_circle_eq_of_next (D : GaussDiagramB n) (i : Fin n) {β : Type*}
    {f g : Fin D.arrows × Bool → List β} {u v : Fin D.arrows × Bool} (huv : D.next u = v)
    (hne : u ≠ v) (h : f u ++ f v = g u ++ g v) (hoff : ∀ e, e ≠ u → e ≠ v → f e = g e) :
    substCycle f (D.circle i) = substCycle g (D.circle i) := by
  by_cases hu : u ∈ D.circle i
  · obtain ⟨l, hl⟩ := D.exists_circle_eq_of_next_eq hu huv hne
    have hn : (u :: v :: l).Nodup := by
      have := D.nodup i
      rw [hl] at this
      exact this
    rw [hl]
    exact substCycle_cons_cons hn h hoff
  · refine substCycle_congr fun e he => hoff e ?_ ?_
    · rintro rfl
      exact hu he
    · intro hev
      rw [hev, ← huv] at he
      obtain ⟨j, hj⟩ := D.mem_iff u
      have hvj : D.next u ∈ D.circle j := by
        rw [D.next_eq_cycle_next ((hj j).2 rfl)]
        exact Cycle.next_mem _ _ _ _
      obtain ⟨k, hk⟩ := D.mem_iff (D.next u)
      have h1 := (hk j).1 hvj
      have h2 := (hk i).1 he
      exact hu ((hj i).2 (h2.trans h1.symm))

/-! ### Diagrams obtained by substitution -/

/-- The Gauss diagram whose circles are those of `D` with every arrow end `u` replaced by the
word `F u`, when every new arrow end occurs once in exactly one of these words. -/
def substEnds (D : GaussDiagramB n) {m : ℕ} (F : Fin D.arrows × Bool → List (Fin m × Bool))
    (sign : Fin m → ℤˣ) (hnd : ∀ u, (F u).Nodup) (hex : ∀ e, ∃ u, e ∈ F u)
    (hinj : ∀ u u' e, e ∈ F u → e ∈ F u' → u = u') : GaussDiagramB n where
  arrows := m
  circle i := substCycle F (D.circle i)
  nodup i := nodup_substCycle (D.nodup i) (fun x _ => hnd x)
    fun x _ x' _ y hy hy' => hinj x x' y hy hy'
  mem_iff e := by
    obtain ⟨u, hu⟩ := hex e
    obtain ⟨i, hi⟩ := D.mem_iff u
    refine ⟨i, fun j => ?_⟩
    rw [mem_substCycle]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have := hinj x u e hxe hu
      subst this
      exact (hi j).1 hx
    · rintro rfl
      exact ⟨u, (hi j).2 rfl, hu⟩
  sign := sign

section SubstEnds

variable (D : GaussDiagramB n) {m : ℕ} (F : Fin D.arrows × Bool → List (Fin m × Bool))
  (sign : Fin m → ℤˣ) (hnd : ∀ u, (F u).Nodup) (hex : ∀ e, ∃ u, e ∈ F u)
  (hinj : ∀ u u' e, e ∈ F u → e ∈ F u' → u = u')

/-- Two consecutive entries of one of the substituted words are consecutive on the new
diagram. -/
theorem substEnds_next_of_eq {u : Fin D.arrows × Bool} {l₁ l₂ : List (Fin m × Bool)}
    {p q : Fin m × Bool} (hu : F u = l₁ ++ p :: q :: l₂) :
    (D.substEnds F sign hnd hex hinj).next p = q := by
  obtain ⟨i, hi⟩ := D.mem_iff u
  have hui : u ∈ D.circle i := (hi i).2 rfl
  have hc : D.circle i = ((Quotient.out (D.circle i) : List _) : Cycle (Fin D.arrows × Bool)) :=
    (Quotient.out_eq (D.circle i)).symm
  have hu' : u ∈ (Quotient.out (D.circle i) : List _) := by
    have := hui
    rw [hc] at this
    exact this
  obtain ⟨s, t, hst⟩ := List.append_of_mem hu'
  have key : substCycle F (D.circle i) =
      ((s.flatMap F ++ l₁ ++ p :: q :: (l₂ ++ t.flatMap F) : List (Fin m × Bool)) :
        Cycle (Fin m × Bool)) := by
    rw [hc, hst, substCycle_coe, List.flatMap_append, List.flatMap_cons, hu]
    simp only [List.append_assoc, List.cons_append]
  exact (D.substEnds F sign hnd hex hinj).next_eq_of_circle_eq (i := i) key

/-- The last entry of the word of an end and the first entry of the word of the next end are
consecutive on the new diagram. -/
theorem substEnds_next_of_next {x y : Fin D.arrows × Bool} (hxy : D.next x = y) (hne : x ≠ y)
    {l₁ l₂ : List (Fin m × Bool)} {p q : Fin m × Bool} (hx : F x = l₁ ++ [p])
    (hy : F y = q :: l₂) : (D.substEnds F sign hnd hex hinj).next p = q := by
  obtain ⟨i, hi⟩ := D.mem_iff x
  have hxi : x ∈ D.circle i := (hi i).2 rfl
  obtain ⟨l, hl⟩ := D.exists_circle_eq_of_next_eq hxi hxy hne
  have key : substCycle F (D.circle i) =
      ((l₁ ++ p :: q :: (l₂ ++ l.flatMap F) : List (Fin m × Bool)) : Cycle (Fin m × Bool)) := by
    rw [hl, substCycle_coe, List.flatMap_cons, List.flatMap_cons, hx, hy]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact (D.substEnds F sign hnd hex hinj).next_eq_of_circle_eq (i := i) key

end SubstEnds

/-! ### Two new arrows next to two ends -/

section AddPair

/-- In `Fin (m + 2)`, an old index `Fin.castAdd 2 x` is not one of the two new indices. -/
theorem castAdd_two_ne_natAdd {m : ℕ} (x : Fin m) (j : Fin 2) :
    Fin.castAdd 2 x ≠ Fin.natAdd m j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The two new indices of `Fin (m + 2)` are distinct. -/
theorem natAdd_zero_ne_natAdd_one {m : ℕ} : Fin.natAdd m (0 : Fin 2) ≠ Fin.natAdd m 1 := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd] at this
  simp at this

variable (D : GaussDiagramB n) (z x₁ x₂ : Fin D.arrows) (β₁ β₂ : Bool) (d₁ d₂ : ℤˣ)

/-- The words that replace the ends of `D` when two arrows `w = natAdd _ 0` and `w' = natAdd _ 1`
are added with their tails next to the end `(x₁, β₁)` and their heads next to the end `(x₂, β₂)`,
the ends of `w` nearer to these ends.  The new tails come before `(x₁, β₁)` if `d₁ = 1` and after
it otherwise, and the new heads come before `(x₂, β₂)` if `d₂ = 1` and after it otherwise. -/
def addPairWord (u : Fin D.arrows × Bool) : List (Fin (D.arrows + 2) × Bool) :=
  if u = (x₁, β₁) then
    if d₁ = 1 then
      [(Fin.natAdd D.arrows 1, false), (Fin.natAdd D.arrows 0, false), (Fin.castAdd 2 x₁, β₁)]
    else [(Fin.castAdd 2 x₁, β₁), (Fin.natAdd D.arrows 0, false), (Fin.natAdd D.arrows 1, false)]
  else if u = (x₂, β₂) then
    if d₂ = 1 then
      [(Fin.natAdd D.arrows 1, true), (Fin.natAdd D.arrows 0, true), (Fin.castAdd 2 x₂, β₂)]
    else [(Fin.castAdd 2 x₂, β₂), (Fin.natAdd D.arrows 0, true), (Fin.natAdd D.arrows 1, true)]
  else [(Fin.castAdd 2 u.1, u.2)]

/-- The word that `addPairWord` puts in place of the first chosen end `(x₁, β₁)`: that end
with the tails of the two new arrows on the side given by `d₁`. -/
theorem addPairWord_left :
    D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ (x₁, β₁) =
      if d₁ = 1 then
        [(Fin.natAdd D.arrows 1, false), (Fin.natAdd D.arrows 0, false), (Fin.castAdd 2 x₁, β₁)]
      else [(Fin.castAdd 2 x₁, β₁), (Fin.natAdd D.arrows 0, false),
        (Fin.natAdd D.arrows 1, false)] := by
  rw [addPairWord, if_pos rfl]

variable {x₁ x₂}

/-- The word that `addPairWord` puts in place of the second chosen end `(x₂, β₂)`: that end
with the heads of the two new arrows on the side given by `d₂`. -/
theorem addPairWord_right (h12 : x₁ ≠ x₂) :
    D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ (x₂, β₂) =
      if d₂ = 1 then
        [(Fin.natAdd D.arrows 1, true), (Fin.natAdd D.arrows 0, true), (Fin.castAdd 2 x₂, β₂)]
      else
        [(Fin.castAdd 2 x₂, β₂), (Fin.natAdd D.arrows 0, true), (Fin.natAdd D.arrows 1, true)] := by
  rw [addPairWord, if_neg (fun h => h12 (congrArg Prod.fst h).symm), if_pos rfl]

variable {β₁ β₂} in
/-- Away from the two chosen ends, `addPairWord` only renames the end. -/
theorem addPairWord_of_ne {u : Fin D.arrows × Bool} (h₁ : u ≠ (x₁, β₁)) (h₂ : u ≠ (x₂, β₂)) :
    D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u = [(Fin.castAdd 2 u.1, u.2)] := by
  rw [addPairWord, if_neg h₁, if_neg h₂]

/-- The members of the word `addPairWord … u`: the renamed end `u`, and the two new tails
(respectively heads) when `u` is the first (respectively second) chosen end. -/
theorem mem_addPairWord (h12 : x₁ ≠ x₂) {e : Fin (D.arrows + 2) × Bool}
    {u : Fin D.arrows × Bool} :
    e ∈ D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u ↔
      e = (Fin.castAdd 2 u.1, u.2) ∨
        (u = (x₁, β₁) ∧
          (e = (Fin.natAdd D.arrows 0, false) ∨ e = (Fin.natAdd D.arrows 1, false))) ∨
        (u = (x₂, β₂) ∧
          (e = (Fin.natAdd D.arrows 0, true) ∨ e = (Fin.natAdd D.arrows 1, true))) := by
  by_cases h₁ : u = (x₁, β₁)
  · subst h₁
    have hne : ((x₁, β₁) : Fin D.arrows × Bool) ≠ (x₂, β₂) := fun h => h12 (congrArg Prod.fst h)
    rw [addPairWord_left]
    split_ifs <;> simp [hne]
    all_goals tauto
  · by_cases h₂ : u = (x₂, β₂)
    · subst h₂
      rw [addPairWord_right D β₁ β₂ d₁ d₂ h12]
      split_ifs <;> simp [h₁]
      all_goals tauto
    · rw [addPairWord_of_ne D d₁ d₂ h₁ h₂]
      simp [h₁, h₂]

/-- No word `addPairWord … u` has a repetition. -/
theorem nodup_addPairWord (h12 : x₁ ≠ x₂) (u : Fin D.arrows × Bool) :
    (D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u).Nodup := by
  have h0 := castAdd_two_ne_natAdd (m := D.arrows)
  have h1 := natAdd_zero_ne_natAdd_one (m := D.arrows)
  by_cases h₁ : u = (x₁, β₁)
  · subst h₁
    rw [addPairWord_left]
    split_ifs <;> simp [h0, h1, h1.symm, (h0 _ _).symm]
  · by_cases h₂ : u = (x₂, β₂)
    · subst h₂
      rw [addPairWord_right D β₁ β₂ d₁ d₂ h12]
      split_ifs <;> simp [h0, h1, h1.symm, (h0 _ _).symm]
    · rw [addPairWord_of_ne D d₁ d₂ h₁ h₂]
      simp

/-- Every end of the `D.arrows + 2` arrows lies in some word `addPairWord … u`. -/
theorem exists_mem_addPairWord (h12 : x₁ ≠ x₂) (e : Fin (D.arrows + 2) × Bool) :
    ∃ u, e ∈ D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u := by
  obtain ⟨y, b⟩ := e
  induction y using Fin.addCases with
  | left x => exact ⟨(x, b), (D.mem_addPairWord β₁ β₂ d₁ d₂ h12).2 (Or.inl rfl)⟩
  | right j =>
    cases b
    · refine ⟨(x₁, β₁), (D.mem_addPairWord β₁ β₂ d₁ d₂ h12).2 (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ⟨(x₂, β₂), (D.mem_addPairWord β₁ β₂ d₁ d₂ h12).2 (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The words `addPairWord … u` of distinct ends `u` are disjoint. -/
theorem eq_of_mem_addPairWord (h12 : x₁ ≠ x₂) (u u' : Fin D.arrows × Bool)
    (e : Fin (D.arrows + 2) × Bool) (h : e ∈ D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u)
    (h' : e ∈ D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u') : u = u' := by
  have h0 := castAdd_two_ne_natAdd (m := D.arrows)
  rw [mem_addPairWord D β₁ β₂ d₁ d₂ h12] at h h'
  rcases h with rfl | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases h' with h' | ⟨rfl, h' | h'⟩ | ⟨rfl, h' | h'⟩ <;>
    first
      | rfl
      | (exfalso; simp [Prod.ext_iff, h0, (h0 _ _).symm] at h'; done)
      | (simp only [Prod.mk.injEq] at h'
         exact Prod.ext (Fin.castAdd_injective _ _ h'.1) h'.2)

end AddPair

/-! ### The diagram with the two new arrows -/

section AddPairDiagram

variable (D : GaussDiagramB n) (z : Fin D.arrows) {x₁ x₂ : Fin D.arrows} (β₁ β₂ : Bool)
  (d₁ d₂ : ℤˣ) (h12 : x₁ ≠ x₂)

/-- The signs of the arrows when two arrows are added: the first new arrow gets the sign opposite
to that of `z`, the second one the sign of `z`. -/
def addPairSign : Fin (D.arrows + 2) → ℤˣ :=
  Fin.addCases D.sign fun j => if j = 0 then -D.sign z else D.sign z

/-- `addPairSign` keeps the signs of the old arrows. -/
theorem addPairSign_castAdd (x : Fin D.arrows) : D.addPairSign z (Fin.castAdd 2 x) = D.sign x :=
  Fin.addCases_left x

/-- The first new arrow has the sign opposite to that of `z`. -/
theorem addPairSign_zero : D.addPairSign z (Fin.natAdd D.arrows 0) = -D.sign z := by
  rw [addPairSign, Fin.addCases_right, if_pos rfl]

/-- The second new arrow has the sign of `z`. -/
theorem addPairSign_one : D.addPairSign z (Fin.natAdd D.arrows 1) = D.sign z := by
  rw [addPairSign, Fin.addCases_right, if_neg (by decide)]

/-- The Gauss diagram `D` with two more arrows `w = natAdd _ 0` and `w' = natAdd _ 1`, of the sign
opposite to that of `z` and of the sign of `z`, whose tails stand next to the end `(x₁, β₁)` and
whose heads stand next to the end `(x₂, β₂)`, on the sides given by `d₁` and `d₂`. -/
def addPair : GaussDiagramB n :=
  D.substEnds (D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂) (D.addPairSign z)
    (D.nodup_addPairWord β₁ β₂ d₁ d₂ h12) (D.exists_mem_addPairWord β₁ β₂ d₁ d₂ h12)
    (D.eq_of_mem_addPairWord β₁ β₂ d₁ d₂ h12)

/-- The two new arrows are neighbours at their tails. -/
theorem addPair_adjacent_tail :
    (D.addPair z β₁ β₂ d₁ d₂ h12).Adjacent (Fin.natAdd D.arrows 0, false)
      (Fin.natAdd D.arrows 1, false) := by
  by_cases hd : d₁ = 1
  · refine Or.inr (D.substEnds_next_of_eq _ _ _ _ _ (u := (x₁, β₁)) (l₁ := [])
      (l₂ := [(Fin.castAdd 2 x₁, β₁)]) ?_)
    rw [addPairWord_left, if_pos hd]
    rfl
  · refine Or.inl (D.substEnds_next_of_eq _ _ _ _ _ (u := (x₁, β₁))
      (l₁ := [(Fin.castAdd 2 x₁, β₁)]) (l₂ := []) ?_)
    rw [addPairWord_left, if_neg hd]
    rfl

/-- The two new arrows are neighbours at their heads. -/
theorem addPair_adjacent_head :
    (D.addPair z β₁ β₂ d₁ d₂ h12).Adjacent (Fin.natAdd D.arrows 0, true)
      (Fin.natAdd D.arrows 1, true) := by
  by_cases hd : d₂ = 1
  · refine Or.inr (D.substEnds_next_of_eq _ _ _ _ _ (u := (x₂, β₂)) (l₁ := [])
      (l₂ := [(Fin.castAdd 2 x₂, β₂)]) ?_)
    rw [addPairWord_right D β₁ β₂ d₁ d₂ h12, if_pos hd]
    rfl
  · refine Or.inl (D.substEnds_next_of_eq _ _ _ _ _ (u := (x₂, β₂))
      (l₁ := [(Fin.castAdd 2 x₂, β₂)]) (l₂ := []) ?_)
    rw [addPairWord_right D β₁ β₂ d₁ d₂ h12, if_neg hd]
    rfl

/-- The tail of the first new arrow stands next to `(x₁, β₁)`, on the side given by `d₁`. -/
theorem addPair_follows_left :
    (D.addPair z β₁ β₂ d₁ d₂ h12).Follows (-d₁) (Fin.castAdd 2 x₁, β₁)
      (Fin.natAdd D.arrows 0, false) := by
  by_cases hd : d₁ = 1
  · refine Or.inr ⟨by rw [hd], D.substEnds_next_of_eq _ _ _ _ _ (u := (x₁, β₁))
      (l₁ := [(Fin.natAdd D.arrows 1, false)]) (l₂ := []) ?_⟩
    rw [addPairWord_left, if_pos hd]
    rfl
  · have hd' : d₁ = -1 := (Int.units_eq_one_or d₁).resolve_left hd
    refine Or.inl ⟨by rw [hd', neg_neg], D.substEnds_next_of_eq _ _ _ _ _ (u := (x₁, β₁))
      (l₁ := []) (l₂ := [(Fin.natAdd D.arrows 1, false)]) ?_⟩
    rw [addPairWord_left, if_neg hd]
    rfl

/-- The head of the first new arrow stands next to `(x₂, β₂)`, on the side given by `d₂`. -/
theorem addPair_follows_right :
    (D.addPair z β₁ β₂ d₁ d₂ h12).Follows (-d₂) (Fin.castAdd 2 x₂, β₂)
      (Fin.natAdd D.arrows 0, true) := by
  by_cases hd : d₂ = 1
  · refine Or.inr ⟨by rw [hd], D.substEnds_next_of_eq _ _ _ _ _ (u := (x₂, β₂))
      (l₁ := [(Fin.natAdd D.arrows 1, true)]) (l₂ := []) ?_⟩
    rw [addPairWord_right D β₁ β₂ d₁ d₂ h12, if_pos hd]
    rfl
  · have hd' : d₂ = -1 := (Int.units_eq_one_or d₂).resolve_left hd
    refine Or.inl ⟨by rw [hd', neg_neg], D.substEnds_next_of_eq _ _ _ _ _ (u := (x₂, β₂))
      (l₁ := []) (l₂ := [(Fin.natAdd D.arrows 1, true)]) ?_⟩
    rw [addPairWord_right D β₁ β₂ d₁ d₂ h12, if_neg hd]
    rfl

variable {β₁ β₂} in
/-- Two ends of `D` that are consecutive and different from `(x₁, β₁)` and `(x₂, β₂)` stay
consecutive when the two arrows are added. -/
theorem addPair_follows_of_follows {u v : Fin D.arrows × Bool} {d : ℤˣ} (huv : u ≠ v)
    (hu₁ : u ≠ (x₁, β₁)) (hu₂ : u ≠ (x₂, β₂)) (hv₁ : v ≠ (x₁, β₁)) (hv₂ : v ≠ (x₂, β₂))
    (h : D.Follows d u v) :
    (D.addPair z β₁ β₂ d₁ d₂ h12).Follows d (Fin.castAdd 2 u.1, u.2) (Fin.castAdd 2 v.1, v.2) := by
  rcases h with ⟨hd, h⟩ | ⟨hd, h⟩
  · refine Or.inl ⟨hd, D.substEnds_next_of_next _ _ _ _ _ h huv (l₁ := []) (l₂ := []) ?_ ?_⟩
    · rw [addPairWord_of_ne D d₁ d₂ hu₁ hu₂]
      rfl
    · rw [addPairWord_of_ne D d₁ d₂ hv₁ hv₂]
      rfl
  · refine Or.inr ⟨hd, D.substEnds_next_of_next _ _ _ _ _ h huv.symm (l₁ := []) (l₂ := []) ?_ ?_⟩
    · rw [addPairWord_of_ne D d₁ d₂ hv₁ hv₂]
      rfl
    · rw [addPairWord_of_ne D d₁ d₂ hu₁ hu₂]
      rfl

/-- `D` is the diagram that `D.addPair` induces on the old arrows. -/
theorem isSubdiagram_addPair :
    IsSubdiagram D (D.addPair z β₁ β₂ d₁ d₂ h12) (Fin.castAdd 2) := by
  have h0 := castAdd_two_ne_natAdd (m := D.arrows)
  have hp : ∀ (x : Fin D.arrows) (b : Bool),
      decide (∃ y : Fin D.arrows, Fin.castAdd 2 y =
        ((Fin.castAdd 2 x, b) : Fin (D.arrows + 2) × Bool).1) = true :=
    fun x b => decide_eq_true ⟨x, rfl⟩
  have hq : ∀ (j : Fin 2) (b : Bool),
      decide (∃ y : Fin D.arrows, Fin.castAdd 2 y =
        ((Fin.natAdd D.arrows j, b) : Fin (D.arrows + 2) × Bool).1) = false :=
    fun j b => decide_eq_false (by rintro ⟨y, hy⟩; exact h0 y j hy)
  refine ⟨Fin.castAdd_injective _ _, fun i => ?_, fun b => (D.addPairSign_castAdd z b).symm⟩
  show (D.circle i).map (Prod.map (Fin.castAdd 2) id) =
    filterCycle (fun e : Fin (D.arrows + 2) × Bool =>
        decide (∃ b : Fin D.arrows, Fin.castAdd 2 b = e.1))
      (substCycle (D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂) (D.circle i))
  rw [filterCycle_substCycle, map_eq_substCycle]
  refine substCycle_congr fun u _ => ?_
  by_cases h₁ : u = (x₁, β₁)
  · subst h₁
    rw [addPairWord_left]
    split_ifs <;> simp only [List.filter_cons, hp, hq, if_true, List.filter_nil] <;> rfl
  · by_cases h₂ : u = (x₂, β₂)
    · subst h₂
      rw [addPairWord_right D β₁ β₂ d₁ d₂ h12]
      split_ifs <;> simp only [List.filter_cons, hp, hq, if_true, List.filter_nil] <;> rfl
    · rw [addPairWord_of_ne D d₁ d₂ h₁ h₂]
      simp only [List.filter_cons, hp, if_true, List.filter_nil]
      rfl

/-- Adding the two arrows is a second Reidemeister move. -/
theorem isOmega2Move_addPair : VirtualEquiv.IsOmega2Move D (D.addPair z β₁ β₂ d₁ d₂ h12) := by
  refine ⟨Fin.natAdd D.arrows 0, Fin.natAdd D.arrows 1, Fin.castAdd 2, natAdd_zero_ne_natAdd_one,
    fun x => ?_, ?_, D.addPair_adjacent_tail z β₁ β₂ d₁ d₂ h12,
    D.addPair_adjacent_head z β₁ β₂ d₁ d₂ h12, D.isSubdiagram_addPair z β₁ β₂ d₁ d₂ h12⟩
  · constructor
    · rintro ⟨y, rfl⟩
      exact ⟨castAdd_two_ne_natAdd y 0, castAdd_two_ne_natAdd y 1⟩
    · rintro ⟨h0, h1⟩
      induction x using Fin.addCases with
      | left y => exact ⟨y, rfl⟩
      | right j =>
        fin_cases j
        · exact absurd rfl h0
        · exact absurd rfl h1
  · show D.addPairSign z (Fin.natAdd D.arrows 0) * D.addPairSign z (Fin.natAdd D.arrows 1) = -1
    rw [addPairSign_zero, addPairSign_one, neg_mul, ← sq, Int.units_sq]

end AddPairDiagram

/-! ### Exchanging three pairs of ends -/

/-- The permutation `π` exchanges `p₁` with `q₁`, `p₂` with `q₂` and `p₃` with `q₃`, and fixes
everything else. -/
structure IsTripleSwap {α : Type*} (π : Equiv.Perm α) (p₁ q₁ p₂ q₂ p₃ q₃ : α) : Prop where
  apply_p₁ : π p₁ = q₁
  apply_q₁ : π q₁ = p₁
  apply_p₂ : π p₂ = q₂
  apply_q₂ : π q₂ = p₂
  apply_p₃ : π p₃ = q₃
  apply_q₃ : π q₃ = p₃
  apply_of_ne : ∀ e, e ≠ p₁ → e ≠ q₁ → e ≠ p₂ → e ≠ q₂ → e ≠ p₃ → e ≠ q₃ → π e = e

section SwapEnds

variable (D : GaussDiagramB n)

/-- The Gauss diagram `D` with its arrow ends permuted by `π`. -/
def swapEnds (π : Equiv.Perm (Fin D.arrows × Bool)) : GaussDiagramB n :=
  D.substEnds (fun u => [π u]) D.sign (fun _ => List.nodup_singleton _)
    (fun e => ⟨π.symm e, by simp⟩)
    (fun u u' e h h' => π.injective ((List.mem_singleton.1 h).symm.trans (List.mem_singleton.1 h')))

variable (z : Fin D.arrows) {x₁ x₂ : Fin D.arrows} (β₁ β₂ : Bool) (d₁ d₂ : ℤˣ) (h12 : x₁ ≠ x₂)

/-- The Gauss diagram `D.addPair` with its arrow ends permuted by `π`. -/
def addPairSwap (π : Equiv.Perm (Fin (D.arrows + 2) × Bool)) : GaussDiagramB n :=
  D.substEnds (fun u => (D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u).map π) (D.addPairSign z)
    (fun u => (D.nodup_addPairWord β₁ β₂ d₁ d₂ h12 u).map π.injective)
    (fun e => by
      obtain ⟨u, hu⟩ := D.exists_mem_addPairWord β₁ β₂ d₁ d₂ h12 (π.symm e)
      exact ⟨u, List.mem_map.2 ⟨_, hu, π.apply_symm_apply e⟩⟩)
    (fun u u' e h h' => by
      obtain ⟨e₁, h₁, rfl⟩ := List.mem_map.1 h
      obtain ⟨e₂, h₂, he⟩ := List.mem_map.1 h'
      rw [π.injective he] at h₂
      exact D.eq_of_mem_addPairWord β₁ β₂ d₁ d₂ h12 u u' e₁ h₁ h₂)

/-- The circles of `addPairSwap` are those of `addPair` with the ends renamed by `π`. -/
theorem addPairSwap_circle (π : Equiv.Perm (Fin (D.arrows + 2) × Bool)) (i : Fin n) :
    (D.addPairSwap z β₁ β₂ d₁ d₂ h12 π).circle i =
      ((D.addPair z β₁ β₂ d₁ d₂ h12).circle i).map π :=
  (map_substCycle _ _ _).symm

end SwapEnds

/-! ### Removing the first new arrow together with an old one -/

section Flip

variable (D : GaussDiagramB n) (z : Fin D.arrows) {x₁ x₂ : Fin D.arrows} {β₁ β₂ : Bool}
  (d₁ d₂ : ℤˣ) (h12 : x₁ ≠ x₂)

/-- The arrows of `D` among the arrows of the diagram with two more arrows, the arrow `z` being
sent to the second new arrow. -/
def flipEmb (y : Fin D.arrows) : Fin (D.arrows + 2) :=
  if y = z then Fin.natAdd D.arrows 1 else Fin.castAdd 2 y

/-- `flipEmb z` sends `z` to the second new arrow. -/
theorem flipEmb_self : D.flipEmb z z = Fin.natAdd D.arrows 1 :=
  if_pos rfl

variable {z} in
/-- `flipEmb z` keeps every arrow other than `z`. -/
theorem flipEmb_of_ne {y : Fin D.arrows} (h : y ≠ z) : D.flipEmb z y = Fin.castAdd 2 y :=
  if_neg h

/-- `flipEmb z` is injective. -/
theorem flipEmb_injective : Function.Injective (D.flipEmb z) := by
  intro y y' h
  by_cases hy : y = z <;> by_cases hy' : y' = z
  · rw [hy, hy']
  · rw [hy, flipEmb_self, D.flipEmb_of_ne hy'] at h
    exact absurd h.symm (castAdd_two_ne_natAdd _ _)
  · rw [hy', flipEmb_self, D.flipEmb_of_ne hy] at h
    exact absurd h (castAdd_two_ne_natAdd _ _)
  · rw [D.flipEmb_of_ne hy, D.flipEmb_of_ne hy'] at h
    exact Fin.castAdd_injective _ _ h

/-- The range of `flipEmb z` misses exactly the first new arrow and the old arrow `z`. -/
theorem exists_flipEmb_eq_iff (x : Fin (D.arrows + 2)) :
    (∃ y, D.flipEmb z y = x) ↔ x ≠ Fin.natAdd D.arrows 0 ∧ x ≠ Fin.castAdd 2 z := by
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y = z
    · rw [hy, flipEmb_self]
      exact ⟨natAdd_zero_ne_natAdd_one.symm, (castAdd_two_ne_natAdd _ _).symm⟩
    · rw [D.flipEmb_of_ne hy]
      exact ⟨castAdd_two_ne_natAdd _ _, fun h => hy (Fin.castAdd_injective _ _ h)⟩
  · rintro ⟨h0, hz⟩
    induction x using Fin.addCases with
    | left y =>
      have hy : y ≠ z := fun h => hz (by rw [h])
      exact ⟨y, D.flipEmb_of_ne hy⟩
    | right j =>
      fin_cases j
      · exact absurd rfl h0
      · exact ⟨z, D.flipEmb_self z⟩

variable {π₁ : Equiv.Perm (Fin (D.arrows + 2) × Bool)}

section

variable {D}

/-- A triple swap of the ends of the first new arrow and of `x₁`, `x₂` fixes both ends of the
second new arrow. -/
theorem IsTripleSwap.apply_natAdd_one
    (hπ₁ : IsTripleSwap π₁ (Fin.castAdd 2 x₁, β₁) (Fin.natAdd D.arrows 0, false)
      (Fin.castAdd 2 x₂, β₂) (Fin.natAdd D.arrows 0, true) (Fin.castAdd 2 x₁, !β₁)
      (Fin.castAdd 2 x₂, !β₂)) (b : Bool) :
    π₁ (Fin.natAdd D.arrows 1, b) = (Fin.natAdd D.arrows 1, b) := by
  have h0 := castAdd_two_ne_natAdd (m := D.arrows)
  have h1 := natAdd_zero_ne_natAdd_one (m := D.arrows)
  refine hπ₁.apply_of_ne _ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
    first
      | exact h0 _ _ (congrArg Prod.fst h).symm
      | exact h1 (congrArg Prod.fst h).symm

/-- A triple swap of the ends of the first new arrow and of `x₁`, `x₂` fixes both ends of
every other old arrow. -/
theorem IsTripleSwap.apply_castAdd_of_ne
    (hπ₁ : IsTripleSwap π₁ (Fin.castAdd 2 x₁, β₁) (Fin.natAdd D.arrows 0, false)
      (Fin.castAdd 2 x₂, β₂) (Fin.natAdd D.arrows 0, true) (Fin.castAdd 2 x₁, !β₁)
      (Fin.castAdd 2 x₂, !β₂)) {y : Fin D.arrows} (h₁ : y ≠ x₁) (h₂ : y ≠ x₂) (b : Bool) :
    π₁ (Fin.castAdd 2 y, b) = (Fin.castAdd 2 y, b) := by
  have h0 := castAdd_two_ne_natAdd (m := D.arrows)
  refine hπ₁.apply_of_ne _ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
    first
      | exact h0 _ _ (congrArg Prod.fst h)
      | exact h₁ (Fin.castAdd_injective _ _ (congrArg Prod.fst h))
      | exact h₂ (Fin.castAdd_injective _ _ (congrArg Prod.fst h))

end

variable (hz₁ : z ≠ x₁) (hz₂ : z ≠ x₂)
  (hπ₁ : IsTripleSwap π₁ (Fin.castAdd 2 x₁, β₁) (Fin.natAdd D.arrows 0, false)
    (Fin.castAdd 2 x₂, β₂) (Fin.natAdd D.arrows 0, true) (Fin.castAdd 2 x₁, !β₁)
    (Fin.castAdd 2 x₂, !β₂))

include hz₁ hz₂ hπ₁

/-- After the exchange, the tail of the first new arrow stands next to the tail of `z`. -/
theorem addPairSwap_adjacent_tail (h₁ : D.Follows d₁ (x₁, β₁) (z, false)) :
    (D.addPairSwap z β₁ β₂ d₁ d₂ h12 π₁).Adjacent (Fin.natAdd D.arrows 0, false)
      (Fin.castAdd 2 z, false) := by
  have hz : ((z, false) : Fin D.arrows × Bool) ≠ (x₁, β₁) := fun h => hz₁ (congrArg Prod.fst h)
  have hz' : ((z, false) : Fin D.arrows × Bool) ≠ (x₂, β₂) := fun h => hz₂ (congrArg Prod.fst h)
  have hFz : (D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ (z, false)).map π₁ = [(Fin.castAdd 2 z, false)] := by
    rw [addPairWord_of_ne D d₁ d₂ hz hz', List.map_cons, List.map_nil,
      hπ₁.apply_castAdd_of_ne hz₁ hz₂]
  rcases h₁ with ⟨hd, h⟩ | ⟨hd, h⟩
  · refine Or.inl (D.substEnds_next_of_next _ _ _ _ _ h (Ne.symm hz)
      (l₁ := [(Fin.natAdd D.arrows 1, false), (Fin.castAdd 2 x₁, β₁)]) (l₂ := []) ?_ hFz)
    rw [addPairWord_left, if_pos hd, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      hπ₁.apply_natAdd_one, hπ₁.apply_q₁, hπ₁.apply_p₁]
    rfl
  · have hd' : ¬ d₁ = 1 := by rw [hd]; decide
    refine Or.inr (D.substEnds_next_of_next _ _ _ _ _ h hz (l₁ := [])
      (l₂ := [(Fin.castAdd 2 x₁, β₁), (Fin.natAdd D.arrows 1, false)]) hFz ?_)
    rw [addPairWord_left, if_neg hd', List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      hπ₁.apply_natAdd_one, hπ₁.apply_q₁, hπ₁.apply_p₁]
    rfl

/-- After the exchange, the head of the first new arrow stands next to the head of `z`. -/
theorem addPairSwap_adjacent_head (h₂ : D.Follows d₂ (x₂, β₂) (z, true)) :
    (D.addPairSwap z β₁ β₂ d₁ d₂ h12 π₁).Adjacent (Fin.natAdd D.arrows 0, true)
      (Fin.castAdd 2 z, true) := by
  have hz : ((z, true) : Fin D.arrows × Bool) ≠ (x₁, β₁) := fun h => hz₁ (congrArg Prod.fst h)
  have hz' : ((z, true) : Fin D.arrows × Bool) ≠ (x₂, β₂) := fun h => hz₂ (congrArg Prod.fst h)
  have hFz : (D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ (z, true)).map π₁ = [(Fin.castAdd 2 z, true)] := by
    rw [addPairWord_of_ne D d₁ d₂ hz hz', List.map_cons, List.map_nil,
      hπ₁.apply_castAdd_of_ne hz₁ hz₂]
  rcases h₂ with ⟨hd, h⟩ | ⟨hd, h⟩
  · refine Or.inl (D.substEnds_next_of_next _ _ _ _ _ h (Ne.symm hz')
      (l₁ := [(Fin.natAdd D.arrows 1, true), (Fin.castAdd 2 x₂, β₂)]) (l₂ := []) ?_ hFz)
    rw [addPairWord_right D β₁ β₂ d₁ d₂ h12, if_pos hd, List.map_cons, List.map_cons,
      List.map_cons, List.map_nil, hπ₁.apply_natAdd_one, hπ₁.apply_q₂, hπ₁.apply_p₂]
    rfl
  · have hd' : ¬ d₂ = 1 := by rw [hd]; decide
    refine Or.inr (D.substEnds_next_of_next _ _ _ _ _ h hz' (l₁ := [])
      (l₂ := [(Fin.castAdd 2 x₂, β₂), (Fin.natAdd D.arrows 1, true)]) hFz ?_)
    rw [addPairWord_right D β₁ β₂ d₁ d₂ h12, if_neg hd', List.map_cons, List.map_cons,
      List.map_cons, List.map_nil, hπ₁.apply_natAdd_one, hπ₁.apply_q₂, hπ₁.apply_p₂]
    rfl

end Flip

section FlipSub

variable (D : GaussDiagramB n) (z : Fin D.arrows) {x₁ x₂ : Fin D.arrows} {β₁ β₂ : Bool}
  (d₁ d₂ : ℤˣ) (h12 : x₁ ≠ x₂) {π₁ : Equiv.Perm (Fin (D.arrows + 2) × Bool)}
  {π : Equiv.Perm (Fin D.arrows × Bool)} (hz₁ : z ≠ x₁) (hz₂ : z ≠ x₂)
  (hπ₁ : IsTripleSwap π₁ (Fin.castAdd 2 x₁, β₁) (Fin.natAdd D.arrows 0, false)
    (Fin.castAdd 2 x₂, β₂) (Fin.natAdd D.arrows 0, true) (Fin.castAdd 2 x₁, !β₁)
    (Fin.castAdd 2 x₂, !β₂))
  (hπ : IsTripleSwap π (x₁, β₁) (z, false) (x₂, β₂) (z, true) (x₁, !β₁) (x₂, !β₂))
  (h₁ : D.Follows d₁ (x₁, β₁) (z, false)) (h₂ : D.Follows d₂ (x₂, β₂) (z, true))

include hz₁ hz₂ hπ₁ hπ h₁ h₂

/-- The diagram `D` with its ends exchanged by `π` is the diagram that the diagram with two more
arrows, its ends exchanged by `π₁`, induces on the arrows other than the first new arrow and `z`;
the second new arrow takes the place of `z`. -/
theorem isSubdiagram_swapEnds_addPairSwap :
    IsSubdiagram (D.swapEnds π) (D.addPairSwap z β₁ β₂ d₁ d₂ h12 π₁) (D.flipEmb z) := by
  have h0 := castAdd_two_ne_natAdd (m := D.arrows)
  have h01 := natAdd_zero_ne_natAdd_one (m := D.arrows)
  -- the ends that stay
  have hp_old : ∀ (y : Fin D.arrows) (b : Bool), y ≠ z →
      decide (∃ c : Fin D.arrows, D.flipEmb z c =
        ((Fin.castAdd 2 y, b) : Fin (D.arrows + 2) × Bool).1) = true :=
    fun y b hy => decide_eq_true ⟨y, D.flipEmb_of_ne hy⟩
  have hp_one : ∀ b : Bool,
      decide (∃ c : Fin D.arrows, D.flipEmb z c =
        ((Fin.natAdd D.arrows 1, b) : Fin (D.arrows + 2) × Bool).1) = true :=
    fun b => decide_eq_true ⟨z, D.flipEmb_self z⟩
  have hp_zero : ∀ b : Bool,
      decide (∃ c : Fin D.arrows, D.flipEmb z c =
        ((Fin.natAdd D.arrows 0, b) : Fin (D.arrows + 2) × Bool).1) = false :=
    fun b => decide_eq_false fun h => ((D.exists_flipEmb_eq_iff z _).1 h).1 rfl
  have hp_z : ∀ b : Bool,
      decide (∃ c : Fin D.arrows, D.flipEmb z c =
        ((Fin.castAdd 2 z, b) : Fin (D.arrows + 2) × Bool).1) = false :=
    fun b => decide_eq_false fun h => ((D.exists_flipEmb_eq_iff z _).1 h).2 rfl
  refine ⟨D.flipEmb_injective z, fun i => ?_, fun b => ?_⟩
  · show (substCycle (fun u => [π u]) (D.circle i)).map (Prod.map (D.flipEmb z) id) =
      filterCycle (fun e : Fin (D.arrows + 2) × Bool =>
          decide (∃ c : Fin D.arrows, D.flipEmb z c = e.1))
        (substCycle (fun u => (D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u).map π₁) (D.circle i))
    rw [filterCycle_substCycle, map_substCycle]
    -- the two substitutions, and a third one between them
    set A : Fin D.arrows × Bool → List (Fin (D.arrows + 2) × Bool) :=
      fun u => [π u].map (Prod.map (D.flipEmb z) id) with hA
    set B : Fin D.arrows × Bool → List (Fin (D.arrows + 2) × Bool) :=
      fun u => ((D.addPairWord x₁ x₂ β₁ β₂ d₁ d₂ u).map π₁).filter fun e =>
        decide (∃ c : Fin D.arrows, D.flipEmb z c = e.1) with hB
    have hzf₁ : ((z, false) : Fin D.arrows × Bool) ≠ (x₁, β₁) := fun h => hz₁ (congrArg Prod.fst h)
    have hzf₂ : ((z, false) : Fin D.arrows × Bool) ≠ (x₂, β₂) := fun h => hz₂ (congrArg Prod.fst h)
    have hzt₁ : ((z, true) : Fin D.arrows × Bool) ≠ (x₁, β₁) := fun h => hz₁ (congrArg Prod.fst h)
    have hzt₂ : ((z, true) : Fin D.arrows × Bool) ≠ (x₂, β₂) := fun h => hz₂ (congrArg Prod.fst h)
    have h21 : ((x₂, β₂) : Fin D.arrows × Bool) ≠ (x₁, β₁) :=
      fun h => h12 (congrArg Prod.fst h).symm
    have hzft : ((z, true) : Fin D.arrows × Bool) ≠ (z, false) := fun h => by simp at h
    -- values of `A`
    have hA₁ : A (x₁, β₁) = [(Fin.natAdd D.arrows 1, false)] := by
      simp only [hA, List.map_cons, List.map_nil, hπ.apply_p₁, Prod.map_apply, id, flipEmb_self]
    have hAz : A (z, false) = [(Fin.castAdd 2 x₁, β₁)] := by
      simp only [hA, List.map_cons, List.map_nil, hπ.apply_q₁, Prod.map_apply, id,
        D.flipEmb_of_ne (Ne.symm hz₁)]
    have hA₂ : A (x₂, β₂) = [(Fin.natAdd D.arrows 1, true)] := by
      simp only [hA, List.map_cons, List.map_nil, hπ.apply_p₂, Prod.map_apply, id, flipEmb_self]
    have hAz' : A (z, true) = [(Fin.castAdd 2 x₂, β₂)] := by
      simp only [hA, List.map_cons, List.map_nil, hπ.apply_q₂, Prod.map_apply, id,
        D.flipEmb_of_ne (Ne.symm hz₂)]
    -- values of `B`
    have hB₁ : B (x₁, β₁) = if d₁ = 1 then
        [(Fin.natAdd D.arrows 1, false), (Fin.castAdd 2 x₁, β₁)]
        else [(Fin.castAdd 2 x₁, β₁), (Fin.natAdd D.arrows 1, false)] := by
      simp only [hB, addPairWord_left]
      split_ifs <;>
        simp only [List.map_cons, List.map_nil, hπ₁.apply_natAdd_one, hπ₁.apply_q₁, hπ₁.apply_p₁,
          List.filter_cons, List.filter_nil, hp_one, hp_zero, hp_old _ _ (Ne.symm hz₁), if_true,
          Bool.false_eq_true, if_false]
    have hBz : B (z, false) = [] := by
      simp only [hB, addPairWord_of_ne D d₁ d₂ hzf₁ hzf₂, List.map_cons, List.map_nil,
        hπ₁.apply_castAdd_of_ne hz₁ hz₂, List.filter_cons, List.filter_nil, hp_z,
        Bool.false_eq_true, if_false]
    have hB₂ : B (x₂, β₂) = if d₂ = 1 then
        [(Fin.natAdd D.arrows 1, true), (Fin.castAdd 2 x₂, β₂)]
        else [(Fin.castAdd 2 x₂, β₂), (Fin.natAdd D.arrows 1, true)] := by
      simp only [hB, addPairWord_right D β₁ β₂ d₁ d₂ h12]
      split_ifs <;>
        simp only [List.map_cons, List.map_nil, hπ₁.apply_natAdd_one, hπ₁.apply_q₂, hπ₁.apply_p₂,
          List.filter_cons, List.filter_nil, hp_one, hp_zero, hp_old _ _ (Ne.symm hz₂), if_true,
          Bool.false_eq_true, if_false]
    have hBz' : B (z, true) = [] := by
      simp only [hB, addPairWord_of_ne D d₁ d₂ hzt₁ hzt₂, List.map_cons, List.map_nil,
        hπ₁.apply_castAdd_of_ne hz₁ hz₂, List.filter_cons, List.filter_nil, hp_z,
        Bool.false_eq_true, if_false]
    -- away from the four ends the two substitutions agree
    have hAB : ∀ e : Fin D.arrows × Bool, e ≠ (x₁, β₁) → e ≠ (z, false) → e ≠ (x₂, β₂) →
        e ≠ (z, true) → A e = B e := by
      intro e he₁ hez he₂ hez'
      by_cases he₃ : e = (x₁, !β₁)
      · subst he₃
        have hne₂ : ((x₁, !β₁) : Fin D.arrows × Bool) ≠ (x₂, β₂) :=
          fun h => h12 (congrArg Prod.fst h)
        simp only [hA, hB, addPairWord_of_ne D d₁ d₂ he₁ hne₂, List.map_cons, List.map_nil,
          hπ.apply_p₃, hπ₁.apply_p₃, Prod.map_apply, id, D.flipEmb_of_ne (Ne.symm hz₂),
          List.filter_cons, List.filter_nil, hp_old _ _ (Ne.symm hz₂), if_true]
      · by_cases he₄ : e = (x₂, !β₂)
        · subst he₄
          have hne₁ : ((x₂, !β₂) : Fin D.arrows × Bool) ≠ (x₁, β₁) :=
            fun h => h12 (congrArg Prod.fst h).symm
          simp only [hA, hB, addPairWord_of_ne D d₁ d₂ hne₁ he₂, List.map_cons, List.map_nil,
            hπ.apply_q₃, hπ₁.apply_q₃, Prod.map_apply, id, D.flipEmb_of_ne (Ne.symm hz₁),
            List.filter_cons, List.filter_nil, hp_old _ _ (Ne.symm hz₁), if_true]
        · obtain ⟨y, b⟩ := e
          have hyz : y ≠ z := by
            rintro rfl
            cases b
            · exact hez rfl
            · exact hez' rfl
          have hy₁ : y ≠ x₁ := by
            rintro rfl
            rcases Bool.eq_or_eq_not b β₁ with rfl | rfl
            · exact he₁ rfl
            · exact he₃ rfl
          have hy₂ : y ≠ x₂ := by
            rintro rfl
            rcases Bool.eq_or_eq_not b β₂ with rfl | rfl
            · exact he₂ rfl
            · exact he₄ rfl
          simp only [hA, hB, addPairWord_of_ne D d₁ d₂ he₁ he₂, List.map_cons, List.map_nil,
            hπ.apply_of_ne _ he₁ hez he₂ hez' he₃ he₄, hπ₁.apply_castAdd_of_ne hy₁ hy₂,
            Prod.map_apply, id, D.flipEmb_of_ne hyz, List.filter_cons, List.filter_nil,
            hp_old _ _ hyz, if_true]
    set C : Fin D.arrows × Bool → List (Fin (D.arrows + 2) × Bool) :=
      fun u => if u = (x₁, β₁) ∨ u = (z, false) then B u else A u with hC
    have hC₁ : C (x₁, β₁) = B (x₁, β₁) := if_pos (Or.inl rfl)
    have hCz : C (z, false) = B (z, false) := if_pos (Or.inr rfl)
    have hC₂ : C (x₂, β₂) = A (x₂, β₂) := if_neg (by rintro (h | h); exacts [h21 h, hzf₂ h.symm])
    have hCz' : C (z, true) = A (z, true) := if_neg (by rintro (h | h); exacts [hzt₁ h, hzft h])
    have hAC : substCycle A (D.circle i) = substCycle C (D.circle i) := by
      have hoff : ∀ e, e ≠ (x₁, β₁) → e ≠ (z, false) → A e = C e := fun e h h' =>
        (if_neg (by rintro (h'' | h''); exacts [h h'', h' h''])).symm
      rcases h₁ with ⟨hd, h⟩ | ⟨hd, h⟩
      · refine D.substCycle_circle_eq_of_next i h (Ne.symm hzf₁) ?_ hoff
        rw [hC₁, hCz, hA₁, hAz, hB₁, hBz, if_pos hd]
        rfl
      · have hd' : ¬ d₁ = 1 := by rw [hd]; decide
        refine D.substCycle_circle_eq_of_next i h hzf₁ ?_ fun e h h' => hoff e h' h
        rw [hC₁, hCz, hA₁, hAz, hB₁, hBz, if_neg hd']
        rfl
    have hCB : substCycle C (D.circle i) = substCycle B (D.circle i) := by
      have hoff : ∀ e, e ≠ (x₂, β₂) → e ≠ (z, true) → C e = B e := by
        intro e h h'
        by_cases he : e = (x₁, β₁) ∨ e = (z, false)
        · exact if_pos he
        · rw [show C e = A e from if_neg he]
          exact hAB e (fun h'' => he (Or.inl h'')) (fun h'' => he (Or.inr h'')) h h'
      rcases h₂ with ⟨hd, h⟩ | ⟨hd, h⟩
      · refine D.substCycle_circle_eq_of_next i h (Ne.symm hzt₂) ?_ hoff
        rw [hC₂, hCz', hA₂, hAz', hB₂, hBz', if_pos hd]
        rfl
      · have hd' : ¬ d₂ = 1 := by rw [hd]; decide
        refine D.substCycle_circle_eq_of_next i h hzt₂ ?_ fun e h h' => hoff e h' h
        rw [hC₂, hCz', hA₂, hAz', hB₂, hBz', if_neg hd']
        rfl
    exact hAC.trans hCB
  · have hsign : ∀ c : Fin D.arrows, D.sign c = D.addPairSign z (D.flipEmb z c) := by
      intro c
      by_cases hc : c = z
      · rw [hc, flipEmb_self, addPairSign_one]
      · rw [D.flipEmb_of_ne hc, addPairSign_castAdd]
    exact hsign b

/-- Removing the first new arrow together with `z` is a second Reidemeister move, read
backwards: it leads to `D` with its ends exchanged by `π`. -/
theorem isOmega2Move_swapEnds_addPairSwap :
    VirtualEquiv.IsOmega2Move (D.swapEnds π) (D.addPairSwap z β₁ β₂ d₁ d₂ h12 π₁) := by
  refine ⟨Fin.natAdd D.arrows 0, Fin.castAdd 2 z, D.flipEmb z, (castAdd_two_ne_natAdd _ _).symm,
    D.exists_flipEmb_eq_iff z, ?_, D.addPairSwap_adjacent_tail z d₁ d₂ h12 hz₁ hz₂ hπ₁ h₁,
    D.addPairSwap_adjacent_head z d₁ d₂ h12 hz₁ hz₂ hπ₁ h₂,
    D.isSubdiagram_swapEnds_addPairSwap z d₁ d₂ h12 hz₁ hz₂ hπ₁ hπ h₁ h₂⟩
  show D.addPairSign z (Fin.natAdd D.arrows 0) * D.addPairSign z (Fin.castAdd 2 z) = -1
  rw [addPairSign_zero, addPairSign_castAdd, neg_mul, ← sq, Int.units_sq]

end FlipSub

/-! ### The triangle exchange -/

namespace IsTripleSwap

variable {α : Type*} {π : Equiv.Perm α} {p₁ q₁ p₂ q₂ p₃ q₃ : α}

/-- The first swapped pair of a triple swap may be written in either order. -/
theorem swap₁ (h : IsTripleSwap π p₁ q₁ p₂ q₂ p₃ q₃) : IsTripleSwap π q₁ p₁ p₂ q₂ p₃ q₃ :=
  ⟨h.apply_q₁, h.apply_p₁, h.apply_p₂, h.apply_q₂, h.apply_p₃, h.apply_q₃,
    fun e h1 h2 h3 h4 h5 h6 => h.apply_of_ne e h2 h1 h3 h4 h5 h6⟩

/-- The second swapped pair of a triple swap may be written in either order. -/
theorem swap₂ (h : IsTripleSwap π p₁ q₁ p₂ q₂ p₃ q₃) : IsTripleSwap π p₁ q₁ q₂ p₂ p₃ q₃ :=
  ⟨h.apply_p₁, h.apply_q₁, h.apply_q₂, h.apply_p₂, h.apply_p₃, h.apply_q₃,
    fun e h1 h2 h3 h4 h5 h6 => h.apply_of_ne e h1 h2 h4 h3 h5 h6⟩

/-- The three swapped pairs of a triple swap may be rotated. -/
theorem rotate (h : IsTripleSwap π p₁ q₁ p₂ q₂ p₃ q₃) : IsTripleSwap π p₂ q₂ p₃ q₃ p₁ q₁ :=
  ⟨h.apply_p₂, h.apply_q₂, h.apply_p₃, h.apply_q₃, h.apply_p₁, h.apply_q₁,
    fun e h1 h2 h3 h4 h5 h6 => h.apply_of_ne e h5 h6 h1 h2 h3 h4⟩

/-- The last two swapped pairs of a triple swap may be exchanged. -/
theorem swap₂₃ (h : IsTripleSwap π p₁ q₁ p₂ q₂ p₃ q₃) : IsTripleSwap π p₁ q₁ p₃ q₃ p₂ q₂ :=
  ⟨h.apply_p₁, h.apply_q₁, h.apply_p₃, h.apply_q₃, h.apply_p₂, h.apply_q₂,
    fun e h1 h2 h3 h4 h5 h6 => h.apply_of_ne e h1 h2 h5 h6 h3 h4⟩

end IsTripleSwap

/-- The exchange of ends in a triangle move exchanges the two ends on each of the three
strands. -/
theorem isTripleSwap_triangleSwap {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    IsTripleSwap (triangleSwap a b c) (tail a) (tail b) (head a) (tail c) (head b) (head c) := by
  have hth : ∀ x y : Fin m, tail x ≠ head y := fun x y h => by simp [tail, head] at h
  have hht : ∀ x y : Fin m, head x ≠ tail y := fun x y h => by simp [tail, head] at h
  have htt : ∀ {x y : Fin m}, x ≠ y → tail x ≠ tail y := fun hxy h => hxy (congrArg Prod.fst h)
  have hhh : ∀ {x y : Fin m}, x ≠ y → head x ≠ head y := fun hxy h => hxy (congrArg Prod.fst h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [triangleSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hth _ _) (hth _ _),
      Equiv.swap_apply_of_ne_of_ne (hth _ _) (htt hac), Equiv.swap_apply_left]
  · simp only [triangleSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hth _ _) (hth _ _),
      Equiv.swap_apply_of_ne_of_ne (hth _ _) (htt hbc), Equiv.swap_apply_right]
  · simp only [triangleSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hhh hab) (hhh hac), Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (htt (Ne.symm hac)) (htt (Ne.symm hbc))]
  · simp only [triangleSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hth _ _) (hth _ _), Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (hht _ _) (hht _ _)]
  · simp only [triangleSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hhh (Ne.symm hac)) (hht _ _),
      Equiv.swap_apply_of_ne_of_ne (hht _ _) (hht _ _)]
  · simp only [triangleSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hhh (Ne.symm hab)) (hht _ _),
      Equiv.swap_apply_of_ne_of_ne (hht _ _) (hht _ _)]
  · intro e h1 h2 h3 h4 h5 h6
    simp only [triangleSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h5 h6, Equiv.swap_apply_of_ne_of_ne h3 h4,
      Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Read in the other direction, two consecutive ends follow each other the other way. -/
theorem Follows.neg_symm {D : GaussDiagramB n} {d : ℤˣ} {x y : Fin D.arrows × Bool}
    (h : D.Follows d x y) : D.Follows (-d) y x := by
  rcases h with ⟨hd, h⟩ | ⟨hd, h⟩
  · exact Or.inr ⟨by rw [hd], h⟩
  · exact Or.inl ⟨by rw [hd, neg_neg], h⟩

/-- A diagram whose circles are those of `D` with the ends exchanged by `π` and the arrows
renumbered is a renumbering of `D.swapEnds π`. -/
theorem iso_swapEnds {D D' : GaussDiagramB n} (π : Equiv.Perm (Fin D.arrows × Bool))
    (σ : Fin D.arrows ≃ Fin D'.arrows)
    (hc : ∀ i, D'.circle i = (D.circle i).map (Prod.map σ id ∘ π))
    (hs : ∀ x, D'.sign (σ x) = D.sign x) : (D.swapEnds π).Iso D' := by
  refine ⟨1, σ, fun i => ?_, fun a => (hs a).symm⟩
  show (substCycle (fun u => [π u]) (D.circle i)).map (Prod.map σ id) = D'.circle i
  rw [hc i, map_substCycle, map_eq_substCycle]
  rfl

/-! ### The chain of moves that changes the version of a third move -/

/-- Let `D'` be `D` with its ends exchanged as in a third move.  Adding two arrows next to the
triangle, exchanging the ends of the triangle of the first new arrow and two of the old arrows,
and removing the first new arrow together with the third old arrow `z` leads from `D` to `D'`.
So `D` and `D'` are joined by a chain for any relation `R` that contains the renumberings, the
second moves and the exchange on the diagram with the two new arrows. -/
theorem eqvGen_of_addPair {R : GaussDiagramB n → GaussDiagramB n → Prop}
    (hiso : ∀ A B : GaussDiagramB n, A.Iso B → R A B)
    (hmove : ∀ A B : GaussDiagramB n, VirtualEquiv.IsOmega2Move A B → R A B)
    {D D' : GaussDiagramB n} (z : Fin D.arrows) {x₁ x₂ : Fin D.arrows} {β₁ β₂ : Bool}
    (d₁ d₂ : ℤˣ) (h12 : x₁ ≠ x₂) {π₁ : Equiv.Perm (Fin (D.arrows + 2) × Bool)}
    {π : Equiv.Perm (Fin D.arrows × Bool)} (hz₁ : z ≠ x₁) (hz₂ : z ≠ x₂)
    (hπ₁ : IsTripleSwap π₁ (Fin.castAdd 2 x₁, β₁) (Fin.natAdd D.arrows 0, false)
      (Fin.castAdd 2 x₂, β₂) (Fin.natAdd D.arrows 0, true) (Fin.castAdd 2 x₁, !β₁)
      (Fin.castAdd 2 x₂, !β₂))
    (hπ : IsTripleSwap π (x₁, β₁) (z, false) (x₂, β₂) (z, true) (x₁, !β₁) (x₂, !β₂))
    (h₁ : D.Follows d₁ (x₁, β₁) (z, false)) (h₂ : D.Follows d₂ (x₂, β₂) (z, true))
    (h3 : R (D.addPair z β₁ β₂ d₁ d₂ h12) (D.addPairSwap z β₁ β₂ d₁ d₂ h12 π₁))
    (hD' : (D.swapEnds π).Iso D') : Relation.EqvGen R D D' := by
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
    (hmove _ _ (D.isOmega2Move_addPair z β₁ β₂ d₁ d₂ h12))) ?_
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h3) ?_
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    (hmove _ _ (D.isOmega2Move_swapEnds_addPairSwap z d₁ d₂ h12 hz₁ hz₂ hπ₁ hπ h₁ h₂)))) ?_
  exact Relation.EqvGen.rel _ _ (hiso _ _ hD')

end GaussDiagramB
