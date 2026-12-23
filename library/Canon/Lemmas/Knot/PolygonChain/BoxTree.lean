/-
Pairs of items compared through a tree of boxes.
-/
import Mathlib.Data.List.Pairwise

/-!
# Pairs of items compared through a tree of boxes

A check of all pairs of items in space mostly finds that their boxes are apart.  The items are put
at the leaves of a binary tree in which every branch has a box that holds those of its items, so
two branches with boxes apart need no look at their items.  The definitions are built from
recursors, which the kernel evaluates fastest.

## Main definitions and results

* `Knot.PolygonChain.BoxTree`: trees of items with boxes.
* `Knot.PolygonChain.boxPairsB`, `Knot.PolygonChain.pairwise_of_boxPairsB`: every two entries of a
  list have boxes apart or pass a test.
-/

noncomputable section

namespace Knot.PolygonChain

/-- A box in space, by its least and its largest coordinates. -/
structure Box where
  /-- The least first coordinate. -/
  x₁ : ℕ
  /-- The largest first coordinate. -/
  x₂ : ℕ
  /-- The least second coordinate. -/
  y₁ : ℕ
  /-- The largest second coordinate. -/
  y₂ : ℕ
  /-- The least third coordinate. -/
  z₁ : ℕ
  /-- The largest third coordinate. -/
  z₂ : ℕ

/-- The eliminator of `Bool` with an early `false` is the conjunction. -/
theorem rec_false_eq_and (b r : Bool) : (Bool.rec false r b : Bool) = (b && r) := by
  cases b <;> rfl

namespace Box

/-- A coordinate separates the boxes. -/
def Apart (b c : Box) : Prop :=
  b.x₂ < c.x₁ ∨ c.x₂ < b.x₁ ∨ b.y₂ < c.y₁ ∨ c.y₂ < b.y₁ ∨ b.z₂ < c.z₁ ∨ c.z₂ < b.z₁

/-- The first box holds the second. -/
def Holds (b c : Box) : Prop :=
  b.x₁ ≤ c.x₁ ∧ c.x₂ ≤ b.x₂ ∧ b.y₁ ≤ c.y₁ ∧ c.y₂ ≤ b.y₂ ∧ b.z₁ ≤ c.z₁ ∧ c.z₂ ≤ b.z₂

/-- The value `true` if a coordinate separates the boxes, else the given one. -/
def orB (b c : Box) (v : Bool) : Bool :=
  Bool.rec true (Bool.rec true (Bool.rec true (Bool.rec true (Bool.rec true (Bool.rec true v
    (Nat.ble b.y₁ c.y₂)) (Nat.ble c.y₁ b.y₂)) (Nat.ble b.x₁ c.x₂)) (Nat.ble c.x₁ b.x₂))
    (Nat.ble b.z₁ c.z₂)) (Nat.ble c.z₁ b.z₂)

/-- The smaller of two numbers. -/
def least (a b : ℕ) : ℕ := Bool.rec b a (Nat.ble a b)

/-- The larger of two numbers. -/
def largest (a b : ℕ) : ℕ := Bool.rec a b (Nat.ble a b)

/-- The least box that holds both. -/
def join (b c : Box) : Box :=
  ⟨least b.x₁ c.x₁, largest b.x₂ c.x₂, least b.y₁ c.y₁, largest b.y₂ c.y₂,
    least b.z₁ c.z₁, largest b.z₂ c.z₂⟩

theorem orB_eq_true_iff {b c : Box} {v : Bool} : b.orB c v = true ↔ b.Apart c ∨ v = true := by
  have hrec : ∀ x v : Bool, (Bool.rec true v x : Bool) = (!x || v) := fun x v => by cases x <;> rfl
  simp only [orB, hrec, Apart, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq,
    Nat.not_le]
  grind

theorem least_eq_min (a b : ℕ) : least a b = min a b := by
  cases h : Nat.ble a b
  · rw [least, h]
    rw [← Bool.not_eq_true, Nat.ble_eq] at h
    exact (Nat.min_eq_right (Nat.le_of_not_le h)).symm
  · rw [least, h, Nat.min_eq_left (Nat.le_of_ble_eq_true h)]

theorem largest_eq_max (a b : ℕ) : largest a b = max a b := by
  cases h : Nat.ble a b
  · rw [largest, h]
    rw [← Bool.not_eq_true, Nat.ble_eq] at h
    exact (Nat.max_eq_left (Nat.le_of_not_le h)).symm
  · rw [largest, h, Nat.max_eq_right (Nat.le_of_ble_eq_true h)]

theorem Holds.refl (b : Box) : b.Holds b := by simp [Holds]

theorem Holds.join_left {b d : Box} (c : Box) (h : b.Holds d) : (b.join c).Holds d := by
  simp only [Holds, join, least_eq_min, largest_eq_max] at h ⊢
  omega

theorem Holds.join_right {c d : Box} (b : Box) (h : c.Holds d) : (b.join c).Holds d := by
  simp only [Holds, join, least_eq_min, largest_eq_max] at h ⊢
  omega

theorem Apart.of_holds {b c b' c' : Box} (h : b.Apart c) (hb : b.Holds b') (hc : c.Holds c') :
    b'.Apart c' := by
  simp only [Apart, Holds] at h hb hc ⊢
  omega

end Box

/-- A tree of items with their boxes, every branch with a box of its own. -/
inductive BoxTree (α : Type)
  /-- An item. -/
  | leaf (b : Box) (a : α)
  /-- Two trees under a common box. -/
  | node (b : Box) (s t : BoxTree α)

namespace BoxTree

variable {α : Type}

/-- The box of the tree. -/
def box (s : BoxTree α) : Box := rec (fun b _ => b) (fun b _ _ _ _ => b) s

/-- The items of the tree with their boxes. -/
def items (s : BoxTree α) : List (Box × α) := rec (fun b a => [(b, a)]) (fun _ _ _ l m => l ++ m) s

/-- Two trees under their common box. -/
def join (s t : BoxTree α) : BoxTree α := node (s.box.join t.box) s t

/-- The boxes of the branches hold those of the items. -/
def Fits (s : BoxTree α) : Prop :=
  rec (fun _ _ => True) (fun b s t p q => p ∧ q ∧ ∀ x ∈ s.items ++ t.items, b.Holds x.1) s

/-- Every item of the first tree passes the test with every item of the second tree, unless their
boxes are apart. -/
def crossB (test : α → α → Bool) (s : BoxTree α) : BoxTree α → Bool :=
  rec (motive := fun _ => BoxTree α → Bool)
    (fun b a => rec (fun c d => b.orB c (test a d))
      fun c _ _ f g => b.orB c (Bool.rec false g f))
    (fun b _ _ f g t => rec (motive := fun _ => Bool)
      (fun c _ => b.orB c (Bool.rec false (g t) (f t)))
      (fun c u v _ _ => b.orB c
        (Bool.rec false (Bool.rec false (Bool.rec false (g v) (g u)) (f v)) (f u))) t) s

/-- Every two items of the tree pass the test, the earlier one first, unless their boxes are
apart. -/
def pairsB (test : α → α → Bool) (s : BoxTree α) : Bool :=
  rec (fun _ _ => true)
    (fun _ s t f g => Bool.rec false (Bool.rec false (crossB test s t) g) f) s

/-- Neighbours in a list of trees are joined. -/
def joinNext (l : List (BoxTree α)) : List (BoxTree α) :=
  List.rec (motive := fun _ => Option (BoxTree α) → List (BoxTree α))
    (fun o => Option.rec [] (fun s => [s]) o)
    (fun t _ f o => Option.rec (f (some t)) (fun s => s.join t :: f none) o) l none

/-- The trees after `n` rounds in which neighbours are joined. -/
def joinRounds (n : ℕ) (l : List (BoxTree α)) : List (BoxTree α) :=
  Nat.rec (motive := fun _ => List (BoxTree α) → List (BoxTree α)) (fun l => l)
    (fun _ f l => f (joinNext l)) n l

theorem items_join (s t : BoxTree α) : (s.join t).items = s.items ++ t.items := rfl

theorem holds_of_fits {s : BoxTree α} (hs : s.Fits) {x : Box × α} (hx : x ∈ s.items) :
    s.box.Holds x.1 := by
  cases s with
  | leaf b a =>
    obtain rfl : x = (b, a) := by simpa [items] using hx
    exact Box.Holds.refl b
  | node b s t => exact hs.2.2 x hx

theorem fits_join {s t : BoxTree α} (hs : s.Fits) (ht : t.Fits) : (s.join t).Fits :=
  ⟨hs, ht, fun _ hx => (List.mem_append.1 hx).elim
    (fun hx => (holds_of_fits hs hx).join_left _) fun hx => (holds_of_fits ht hx).join_right _⟩

/-- Two items whose boxes are apart or that pass the test. -/
def Passes (test : α → α → Bool) (x y : Box × α) : Prop := x.1.Apart y.1 ∨ test x.2 y.2 = true

theorem of_crossB {test : α → α → Bool} {s : BoxTree α} (hs : s.Fits) :
    ∀ {t : BoxTree α}, t.Fits → crossB test s t = true →
      ∀ x ∈ s.items, ∀ y ∈ t.items, Passes test x y := by
  induction s with
  | leaf b a =>
    intro t ht h x hx y hy
    obtain rfl : x = (b, a) := by simpa [items] using hx
    induction t with
    | leaf c d =>
      obtain rfl : y = (c, d) := by simpa [items] using hy
      exact Box.orB_eq_true_iff.1 h
    | node c u v hu hv =>
      replace h : b.orB c (crossB test (leaf b a) u && crossB test (leaf b a) v) = true := by
        rw [← rec_false_eq_and]; exact h
      rcases Box.orB_eq_true_iff.1 h with h | h
      · exact Or.inl (h.of_holds (Box.Holds.refl b) (ht.2.2 y hy))
      · rw [Bool.and_eq_true] at h
        exact (List.mem_append.1 hy).elim (hu ht.1 h.1) (hv ht.2.1 h.2)
  | node b s s' ihs ihs' =>
    intro t ht h x hx y hy
    cases t with
    | leaf c d =>
      replace h : b.orB c (crossB test s (leaf c d) && crossB test s' (leaf c d)) = true := by
        rw [← rec_false_eq_and]; exact h
      rcases Box.orB_eq_true_iff.1 h with h | h
      · exact Or.inl (h.of_holds (hs.2.2 x hx) (holds_of_fits ht hy))
      · rw [Bool.and_eq_true] at h
        exact (List.mem_append.1 hx).elim (fun hx => ihs hs.1 ht h.1 x hx y hy)
          fun hx => ihs' hs.2.1 ht h.2 x hx y hy
    | node c u v =>
      replace h : b.orB c (crossB test s u && (crossB test s v && (crossB test s' u &&
          crossB test s' v))) = true := by
        simp only [← rec_false_eq_and]; exact h
      rcases Box.orB_eq_true_iff.1 h with h | h
      · exact Or.inl (h.of_holds (hs.2.2 x hx) (ht.2.2 y hy))
      · simp only [Bool.and_eq_true] at h
        rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
        exacts [ihs hs.1 ht.1 h.1 x hx y hy, ihs hs.1 ht.2.1 h.2.1 x hx y hy,
          ihs' hs.2.1 ht.1 h.2.2.1 x hx y hy, ihs' hs.2.1 ht.2.1 h.2.2.2 x hx y hy]

theorem pairwise_of_pairsB {test : α → α → Bool} {s : BoxTree α} (hs : s.Fits)
    (h : pairsB test s = true) : s.items.Pairwise (Passes test) := by
  induction s with
  | leaf b a => exact List.pairwise_singleton _ _
  | node b s t hs' ht' =>
    replace h : (pairsB test s && (pairsB test t && crossB test s t)) = true := by
      simp only [← rec_false_eq_and]; exact h
    simp only [Bool.and_eq_true] at h
    exact List.pairwise_append.2 ⟨hs' hs.1 h.1, ht' hs.2.1 h.2.1, of_crossB hs.1 hs.2.1 h.2.2⟩

theorem joinNext_spec {l : List (BoxTree α)} (hl : ∀ s ∈ l, s.Fits) :
    (∀ s ∈ joinNext l, s.Fits) ∧ (joinNext l).flatMap items = l.flatMap items := by
  suffices h : ∀ o : Option (BoxTree α), (∀ s ∈ o, s.Fits) →
      (∀ s ∈ (List.rec (motive := fun _ => Option (BoxTree α) → List (BoxTree α))
        (fun o => Option.rec [] (fun s => [s]) o)
        (fun t _ f o => Option.rec (f (some t)) (fun s => s.join t :: f none) o) l o :
          List (BoxTree α)), s.Fits) ∧
      (List.rec (motive := fun _ => Option (BoxTree α) → List (BoxTree α))
        (fun o => Option.rec [] (fun s => [s]) o)
        (fun t _ f o => Option.rec (f (some t)) (fun s => s.join t :: f none) o) l o :
          List (BoxTree α)).flatMap items = o.toList.flatMap items ++ l.flatMap items from
    h none (by simp)
  induction l with
  | nil => intro o ho; cases o <;> simp_all
  | cons t l ih =>
    rw [List.forall_mem_cons] at hl
    intro o ho
    cases o with
    | none => simpa using ih hl.2 (some t) (by simpa using hl.1)
    | some s =>
      obtain ⟨h₁, h₂⟩ := ih hl.2 none (by simp)
      refine ⟨List.forall_mem_cons.2 ⟨fits_join (by simpa using ho) hl.1, h₁⟩, ?_⟩
      refine (congrArg ((s.join t).items ++ ·) h₂).trans ?_
      simp [items_join]

theorem joinRounds_spec : ∀ (n : ℕ) {l : List (BoxTree α)}, (∀ s ∈ l, s.Fits) →
    (∀ s ∈ joinRounds n l, s.Fits) ∧ (joinRounds n l).flatMap items = l.flatMap items
  | 0, _, hl => ⟨hl, rfl⟩
  | n + 1, _, hl => by
    obtain ⟨h₁, h₂⟩ := joinNext_spec hl
    obtain ⟨h₃, h₄⟩ := joinRounds_spec n h₁
    exact ⟨h₃, h₄.trans h₂⟩

theorem foldl_join_spec : ∀ {l : List (BoxTree α)} {s : BoxTree α}, s.Fits → (∀ t ∈ l, t.Fits) →
    (l.foldl join s).Fits ∧ (l.foldl join s).items = s.items ++ l.flatMap items
  | [], _, hs, _ => ⟨hs, by simp⟩
  | t :: l, s, hs, hl => by
    rw [List.forall_mem_cons] at hl
    obtain ⟨h₁, h₂⟩ := foldl_join_spec (fits_join hs hl.1) hl.2
    exact ⟨h₁, by rw [List.foldl_cons, h₂, items_join, List.flatMap_cons, List.append_assoc]⟩

end BoxTree

variable {α : Type}

/-- Every two entries of the list pass the test, the earlier one first, unless their boxes are
apart.  After nine rounds up to 512 entries are in one tree. -/
def boxPairsB (test : α → α → Bool) (box : α → Box) (l : List α) : Bool :=
  List.rec true (fun s m _ => BoxTree.pairsB test (m.foldl BoxTree.join s))
    (BoxTree.joinRounds 9 (l.map fun a => BoxTree.leaf (box a) a))

/-- Two entries of a list that passes the check have boxes apart or pass the test. -/
theorem pairwise_of_boxPairsB {test : α → α → Bool} {box : α → Box} {l : List α}
    (h : boxPairsB test box l = true) :
    l.Pairwise fun a b => (box a).Apart (box b) ∨ test a b = true := by
  obtain ⟨h₁, h₂⟩ := BoxTree.joinRounds_spec 9 (l := l.map fun a => BoxTree.leaf (box a) a)
    (by simp [BoxTree.Fits])
  rw [List.flatMap_map] at h₂
  rw [boxPairsB] at h
  generalize BoxTree.joinRounds 9 _ = m at h h₁ h₂
  have key : (l.map fun a => (box a, a)).Pairwise (BoxTree.Passes test) := by
    rw [List.map_eq_flatMap]
    refine h₂ ▸ ?_
    cases m with
    | nil => exact List.Pairwise.nil
    | cons s m =>
      rw [List.forall_mem_cons] at h₁
      obtain ⟨h₃, h₄⟩ := BoxTree.foldl_join_spec h₁.1 h₁.2
      rw [List.flatMap_cons, ← h₄]
      exact BoxTree.pairwise_of_pairsB h₃ h
  exact List.pairwise_map.1 key

end Knot.PolygonChain

end
