/-
Sums of products sorted and checked by their rows.
-/
import Canon.Lemmas.Khovanov.ColourScan.Evaluate

/-!
# Products by rows

Products tagged with rows are sorted into a binary tree on the bits of the rows, those outside a
mask of rows being left aside, and the sum of each row is checked to vanish.  A row whose bits
have run out is not assumed to be alone: each leaf is checked to lie on the path of its number.

* `KhovanovB.ColourScan.vanishesByRow`: the check.
* `KhovanovB.ColourScan.sum_atRow_eq_zero`: its soundness.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle

/-- A binary tree on the bits of numbers, with the entries of one number at a leaf. -/
inductive RowTree (β : Type) where
  /-- Nothing. -/
  | nil
  /-- The entries of one number. -/
  | leaf (r : ℕ) (l : List β)
  /-- The entries of the numbers with the bit of this depth off and on. -/
  | fork (off on : RowTree β)

variable {β : Type}

/-- All entries with their numbers. -/
def RowTree.flatten : RowTree β → List (ℕ × β)
  | .nil => []
  | .leaf r l => l.map fun x => (r, x)
  | .fork a b => a.flatten ++ b.flatten

/-- Two numbers put apart at their first different bit from a given one on, within some bits. -/
def RowTree.apart (r : ℕ) (x : β) (k : ℕ) (l : List β) : ℕ → ℕ → RowTree β :=
  Nat.rec (motive := fun _ => ℕ → RowTree β) (fun _ => .fork (.leaf r [x]) (.leaf k l))
    fun _ ih m => Bool.rec
      (Bool.rec (.fork (.leaf k l) (.leaf r [x])) (.fork (.leaf r [x]) (.leaf k l))
        (Nat.beq (Nat.land r m) 0))
      (Bool.rec (.fork .nil (ih (Nat.add m m))) (.fork (ih (Nat.add m m)) .nil)
        (Nat.beq (Nat.land r m) 0))
      (Nat.beq (Nat.land r m) (Nat.land k m))

/-- An entry of a number added below the bit of a given weight. -/
noncomputable def RowTree.insert (x : β) (t : RowTree β) : ℕ → ℕ → RowTree β :=
  RowTree.rec (motive := fun _ => ℕ → ℕ → RowTree β) (fun r _ => .leaf r [x])
    (fun k l r m => Bool.rec (RowTree.apart r x k l 32 m) (.leaf k (x :: l)) (Nat.beq k r))
    (fun a b iha ihb r m => force (Nat.add m m) fun m' =>
      Bool.rec (.fork a (ihb r m')) (.fork (iha r m') b) (Nat.beq (Nat.land r m) 0))
    t

/-- The check of every leaf, which is also checked to have the bits of its path. -/
noncomputable def RowTree.all (f : ℕ → List β → Bool) (t : RowTree β) : ℕ → ℕ → Bool :=
  RowTree.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun r l m v => Bool.rec false (f r l) (Nat.beq (Nat.mod r m) v))
    (fun _ _ off on m v =>
      Bool.rec false (on (Nat.add m m) (Nat.add v m)) (off (Nat.add m m) v)) t

/-- The entries whose number is in a mask, sorted. -/
noncomputable def RowTree.ofMask (rows : ℕ) (l : List (ℕ × β)) : RowTree β :=
  List.rec (motive := fun _ => RowTree β) .nil
    (fun p _ ih => force p.1 fun r => Bool.rec ih (RowTree.insert p.2 ih r 1) (bit rows r)) l

/-- The check of the products row by row, for the rows in a mask that need one. -/
noncomputable def vanishesByRow (rows : ℕ) (need : ℕ → Bool) (pairs : ℕ → List (ℕ × ℕ))
    (l : List (ℕ × Summand)) : Bool :=
  (RowTree.ofMask rows l).all
    (fun r t => Bool.rec true (productsVanish (pairs r) t) (need r)) 1 0

/-- The products at one row of a list with rows. -/
def atRow (r : ℕ) (l : List (ℕ × β)) : List β :=
  (l.filter fun p => Nat.beq p.1 r).map Prod.snd

/-- The products at one row of two lists. -/
theorem atRow_append (r : ℕ) (a b : List (ℕ × β)) :
    atRow r (a ++ b) = atRow r a ++ atRow r b := by
  simp [atRow]

/-- Putting apart keeps the entries. -/
theorem RowTree.flatten_apart (r : ℕ) (x : β) (k : ℕ) (l : List β) : ∀ n m : ℕ,
    (RowTree.apart r x k l n m).flatten.Perm ((r, x) :: l.map fun y => (k, y)) := by
  intro n
  induction n with
  | zero => exact fun m => List.Perm.refl _
  | succ n ih =>
    intro m
    show (Bool.rec (motive := fun _ => RowTree β) _ _ (Nat.beq _ _)).flatten.Perm _
    cases Nat.beq (Nat.land r m) (Nat.land k m)
    · cases Nat.beq (Nat.land r m) 0
      · exact (List.perm_append_comm : List.Perm _ ([(r, x)] ++ l.map fun y => (k, y)))
      · exact List.Perm.refl _
    · cases Nat.beq (Nat.land r m) 0
      · exact ih _
      · show ((RowTree.apart r x k l n _).flatten ++ []).Perm _
        rw [List.append_nil]
        exact ih _

/-- Inserting adds the entry. -/
theorem RowTree.flatten_insert (x : β) : ∀ (t : RowTree β) (r m : ℕ),
    (RowTree.insert x t r m).flatten.Perm ((r, x) :: t.flatten) := by
  intro t
  induction t with
  | nil => exact fun r m => List.Perm.refl _
  | leaf k l =>
    intro r m
    show (Bool.rec (motive := fun _ => RowTree β) _ _ (Nat.beq k r)).flatten.Perm _
    cases hk : Nat.beq k r
    · exact RowTree.flatten_apart r x k l 32 m
    · rw [Nat.eq_of_beq_eq_true hk]
      exact List.Perm.refl _
  | fork a b iha ihb =>
    intro r m
    have e : RowTree.insert x (.fork a b) r m = Bool.rec (motive := fun _ => RowTree β)
        (.fork a (RowTree.insert x b r (Nat.add m m)))
            (.fork (RowTree.insert x a r (Nat.add m m)) b)
        (Nat.beq (Nat.land r m) 0) := by
      show (force (Nat.add m m) fun m' => Bool.rec (motive := fun _ => RowTree β)
        (.fork a (RowTree.insert x b r m')) (.fork (RowTree.insert x a r m') b)
        (Nat.beq (Nat.land r m) 0)) = _
      rw [force_eq]
    rw [e]
    cases Nat.beq (Nat.land r m) 0
    · exact ((ihb r _).append_left a.flatten).trans List.perm_middle
    · exact (iha r _).append_right b.flatten

/-- The entries in the mask are all there. -/
theorem RowTree.atRow_ofMask {rows r : ℕ} (hr : bit rows r = true) : ∀ l : List (ℕ × β),
    (atRow r (RowTree.ofMask rows l).flatten).Perm (atRow r l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons p l ih =>
    rw [show RowTree.ofMask rows (p :: l) = force p.1 (fun q => Bool.rec
      (RowTree.ofMask rows l) (RowTree.insert p.2 (RowTree.ofMask rows l) q 1) (bit rows q))
      from rfl, force_eq]
    cases hp : bit rows p.1
    · have hne : p.1 ≠ r := fun e => by
        rw [e, hr] at hp
        cases hp
      refine ih.trans (List.Perm.of_eq ?_)
      simp [atRow, hne]
    · refine (((RowTree.flatten_insert p.2 _ p.1 1).filter _).map _).trans ?_
      show (atRow r ([p] ++ (RowTree.ofMask rows l).flatten)).Perm (atRow r ([p] ++ l))
      rw [atRow_append, atRow_append]
      exact ih.append_left _

/-- The leaves of a checked tree have the bits of their paths. -/
theorem RowTree.mod_eq_of_all {f : ℕ → List β → Bool} : ∀ (t : RowTree β) (m v : ℕ),
    v < m → t.all f m v = true → ∀ q ∈ t.flatten, q.1 % m = v := by
  intro t
  induction t with
  | nil => intro m v _ _ q hq; simp [RowTree.flatten] at hq
  | leaf k l =>
    intro m v _ h q hq
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
    change (Bool.rec false (f k l) (Nat.beq (Nat.mod k m) v) : Bool) = true at h
    cases hb : Nat.beq (Nat.mod k m) v
    · rw [hb] at h
      cases h
    · exact Nat.eq_of_beq_eq_true hb
  | fork a b iha ihb =>
    intro m v hv h q hq
    change (Bool.rec false (b.all f (m + m) (v + m)) (a.all f (m + m) v) : Bool) = true at h
    cases ha : a.all f (m + m) v
    · rw [ha] at h
      cases h
    rw [ha] at h
    rcases List.mem_append.1 hq with hq | hq
    · have := iha (m + m) v (by omega) ha q hq
      rw [← Nat.mod_mod_of_dvd q.1 (⟨2, by omega⟩ : m ∣ m + m), this, Nat.mod_eq_of_lt hv]
    · have := ihb (m + m) (v + m) (by omega) h q hq
      rw [← Nat.mod_mod_of_dvd q.1 (⟨2, by omega⟩ : m ∣ m + m), this,
        Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-- A checked tree has passed the check at every number that it holds. -/
theorem RowTree.eq_nil_or_check {f : ℕ → List β → Bool} (r : ℕ) :
    ∀ (t : RowTree β) (m v : ℕ), v < m → t.all f m v = true →
      atRow r t.flatten = [] ∨ f r (atRow r t.flatten) = true := by
  intro t
  induction t with
  | nil => exact fun m v _ _ => Or.inl rfl
  | leaf k l =>
    intro m v _ h
    by_cases hk : k = r
    · subst hk
      right
      have e : atRow k (RowTree.leaf k l).flatten = l := by
        simp [atRow, RowTree.flatten, List.filter_eq_self.2, Function.comp_def]
      rw [e]
      change (Bool.rec false (f k l) (Nat.beq (Nat.mod k m) v) : Bool) = true at h
      cases hb : Nat.beq (Nat.mod k m) v
      · rw [hb] at h
        cases h
      · rwa [hb] at h
    · left
      simp [atRow, RowTree.flatten, hk]
  | fork a b iha ihb =>
    intro m v hv h
    change (Bool.rec false (b.all f (m + m) (v + m)) (a.all f (m + m) v) : Bool) = true at h
    cases ha : a.all f (m + m) v
    · rw [ha] at h
      cases h
    rw [ha] at h
    show atRow r (a.flatten ++ b.flatten) = [] ∨ _
    rw [show (RowTree.fork a b).flatten = a.flatten ++ b.flatten from rfl, atRow_append]
    rcases iha (m + m) v (by omega) ha with h1 | h1 <;>
      rcases ihb (m + m) (v + m) (by omega) h with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · by_cases hA : atRow r a.flatten = []
      · simp [hA, h2]
      by_cases hB : atRow r b.flatten = []
      · simp [hB, h1]
      have key : ∀ (t : RowTree β) (w : ℕ), atRow r t.flatten ≠ [] →
          (∀ q ∈ t.flatten, q.1 % (m + m) = w) → r % (m + m) = w := by
        intro t w hne hall
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨q, hq, -⟩ := List.mem_map.1 hx
        rw [List.mem_filter] at hq
        rw [← Nat.eq_of_beq_eq_true hq.2]
        exact hall q hq.1
      have e1 := key a v hA (RowTree.mod_eq_of_all a (m + m) v (by omega) ha)
      have e2 := key b (v + m) hB (RowTree.mod_eq_of_all b (m + m) (v + m) (by omega) h)
      omega

/-- **Soundness of the check row by row.** -/
theorem sum_atRow_eq_zero {rows : ℕ} {need : ℕ → Bool} {pairs : ℕ → List (ℕ × ℕ)}
    {l : List (ℕ × Summand)} (h : vanishesByRow rows need pairs l = true) {r : ℕ}
    (hrow : bit rows r = true) (hr : need r = true) {k : ℕ → Bool}
    (hk : ∀ q ∈ pairs r, k q.1 = k q.2) : ((atRow r l).map (summandValue k)).sum = 0 := by
  rw [← ((RowTree.atRow_ofMask hrow l).map _).sum_eq]
  rcases RowTree.eq_nil_or_check r _ 1 0 Nat.one_pos h with h' | h'
  · rw [h']
    rfl
  · rw [hr] at h'
    exact sum_value_eq_zero_of_productsVanish h' hk

end ColourScan

end KhovanovB
