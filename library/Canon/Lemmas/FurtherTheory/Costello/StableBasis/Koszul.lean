/-
Functions on lists of items with the signs of changes of representative.
-/
import Canon.Lemmas.ChainFactorization.Cellular.StableRepresentatives

/-!
# Functions with the signs of changes of representative

A cell of `G(α, β)` is a list of items up to order, rotation of its discs and reversal of its
edges, and such a change acts by a sign.  `IsKoszul d n f` says that the function `f` changes by
these signs on the lists of `n` items.  Taking out one kind of item, with the sign of moving it to
the front, makes such a function on lists of `n + 1` items from one on lists of `n` items.

## Main definitions

* `FurtherTheory.Costello.IsKoszul`: functions with the signs of changes of representative.
* `FurtherTheory.Costello.takeOut`: taking out the items that a function singles out.
-/

universe u

namespace FurtherTheory.Costello

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u} {α β : OpenClosedBoundary L} {Q : Type*} [AddCommGroup Q] {d : ℤ} {n : ℕ}

/-- The items of the cells from `α` to `β`. -/
abbrev Item (α β : OpenClosedBoundary L) : Type u :=
  CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)

/-- On lists of `n` items the function changes by the sign of every change of representative. -/
structure IsKoszul (d : ℤ) (n : ℕ) (f : CellList α β → Q) : Prop where
  exchange : ∀ (pre post : CellList α β) (x y), pre.length + post.length + 2 = n →
    f (pre ++ x :: y :: post) = (x.degree d * y.degree d).negOnePow • f (pre ++ y :: x :: post)
  rotate : ∀ (pre post : CellList α β) (h t), pre.length + post.length + 1 = n →
    f (pre ++ disc (h :: t) :: post) =
      ((t.length + 1 - 3 : ℕ) : ℤ).negOnePow • f (pre ++ disc (t ++ [h]) :: post)
  reverse : ∀ (pre post : CellList α β) (a b), pre.length + post.length + 1 = n →
    f (pre ++ edge a b :: post) = d.negOnePow • f (pre ++ edge b a :: post)

/-- Fixing the first item. -/
theorem IsKoszul.cons {f : CellList α β → Q} (hf : IsKoszul d (n + 1) f) (x : Item α β) :
    IsKoszul d n fun l => f (x :: l) where
  exchange pre post y z h := by simpa using hf.exchange (x :: pre) post y z (by simp; omega)
  rotate pre post q t h := by simpa using hf.rotate (x :: pre) post q t (by simp; omega)
  reverse pre post a b h := by simpa using hf.reverse (x :: pre) post a b (by simp; omega)

/-- Renaming slots first keeps the signs. -/
theorem IsKoszul.rename {f : CellList α β → Q} (hf : IsKoszul d n f) (σ : Equiv.Perm ℕ) :
    IsKoszul d n fun l => f (l.map (mapSlots σ)) where
  exchange pre post x y h := by
    simp only [map_append, map_cons]
    rw [hf.exchange _ _ _ _ (by simpa using h), degree_mapSlots, degree_mapSlots]
  rotate pre post q t h := by
    simp only [map_append, map_cons, mapSlots, map_nil]
    rw [hf.rotate _ _ _ _ (by simpa using h), length_map]
  reverse pre post a b h := by
    simp only [map_append, map_cons, mapSlots]
    exact hf.reverse _ _ _ _ (by simpa using h)

/-- Take out the items where `φ` does not vanish, one at a time, with the sign of moving an item
of degree `d` to the front. -/
def takeOut (d : ℤ) (φ : Item α β → ℤ) : (CellList α β → Q) → CellList α β → Q
  | _, [] => 0
  | f, x :: l => φ x • f l + (d * x.degree d).negOnePow • takeOut d φ (fun l' => f (x :: l')) l

/-- Taking out items commutes with signs. -/
theorem takeOut_smul (φ : Item α β → ℤ) (u : ℤˣ) (l : CellList α β) :
    ∀ f : CellList α β → Q, takeOut d φ (fun l' => u • f l') l = u • takeOut d φ f l := by
  induction l with
  | nil => intro f; simp [takeOut]
  | cons x l ih =>
    intro f
    simp only [takeOut, ih, smul_add]
    rw [smul_comm (φ x) u, smul_comm _ u]

/-- Only the values on lists with one item less matter. -/
theorem takeOut_congr {φ : Item α β → ℤ} {l : CellList α β} :
    ∀ {f g : CellList α β → Q}, (∀ l', l'.length + 1 = l.length → f l' = g l') →
      takeOut d φ f l = takeOut d φ g l := by
  induction l with
  | nil => intro f g _; rfl
  | cons x l ih =>
    intro f g h
    simp only [takeOut]
    rw [h l (by simp), ih fun l' h' => h _ (by simpa using h')]

/-- Nothing to take out gives zero. -/
theorem takeOut_eq_zero {φ : Item α β → ℤ} {l : CellList α β} :
    ∀ {f : CellList α β → Q}, (∀ x ∈ l, φ x = 0) → takeOut d φ f l = 0 := by
  induction l with
  | nil => intro f _; rfl
  | cons x l ih =>
    intro f h
    simp [takeOut, h x (by simp), ih fun y hy => h y (by simp [hy])]

/-- Only the parity of a factor matters for the sign. -/
theorem negOnePow_mul_of_even {a b c : ℤ} (h : Even (a - c)) :
    (a * b).negOnePow = (c * b).negOnePow := by
  rw [Int.negOnePow_eq_iff, ← sub_mul]
  exact h.mul_right b

/-- Taking out items of odd or even degree `d` keeps the signs. -/
theorem IsKoszul.takeOut {φ : Item α β → ℤ} (hφ : ∀ x, φ x ≠ 0 → Even (x.degree d - d))
    (hrot : ∀ h t, φ (disc (h :: t)) =
      (((t.length + 1 - 3 : ℕ) : ℤ).negOnePow : ℤ) * φ (disc (t ++ [h])))
    (hrev : ∀ a b, φ (edge a b) = (d.negOnePow : ℤ) * φ (edge b a))
    {f : CellList α β → Q} (hf : IsKoszul d n f) : IsKoszul d (n + 1) (takeOut d φ f) where
  exchange pre := by
    induction pre generalizing f n with
    | nil =>
      intro post x y h
      obtain rfl : post.length + 1 = n := by simpa using h
      have hxy : Costello.takeOut d φ (fun l' => f (x :: y :: l')) post =
          (x.degree d * y.degree d).negOnePow •
            Costello.takeOut d φ (fun l' => f (y :: x :: l')) post := by
        rw [← takeOut_smul]
        exact takeOut_congr fun l' h' => hf.exchange [] l' x y (by simp; omega)
      have e₁ : φ x • f (y :: post) = (x.degree d * y.degree d).negOnePow •
          (d * y.degree d).negOnePow • φ x • f (y :: post) := by
        by_cases h0 : φ x = 0
        · simp [h0]
        rw [negOnePow_mul_of_even (hφ x h0), smul_smul, Int.units_mul_self, one_smul]
      have e₂ : (d * x.degree d).negOnePow • φ y • f (x :: post) =
          (x.degree d * y.degree d).negOnePow • φ y • f (x :: post) := by
        by_cases h0 : φ y = 0
        · simp [h0]
        rw [mul_comm (x.degree d), negOnePow_mul_of_even (hφ y h0)]
      simp only [nil_append, Costello.takeOut, hxy, smul_add, ← e₁, ← e₂]
      rw [smul_comm (d * y.degree d).negOnePow, smul_comm (d * y.degree d).negOnePow,
        smul_comm (x.degree d * y.degree d).negOnePow (d * x.degree d).negOnePow]
      abel
    | cons z pre ih =>
      intro post x y h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨pre.length + post.length + 1, by simp at h; omega⟩
      simp only [cons_append, Costello.takeOut]
      rw [hf.exchange pre post x y (by simp at h; omega),
        ih (hf.cons z) post x y (by simp at h; omega),
        smul_add, smul_comm (φ z), smul_comm (d * z.degree d).negOnePow]
  rotate pre := by
    induction pre generalizing f n with
    | nil =>
      intro post q t h
      obtain rfl : post.length = n := by simpa using h
      have hxy : Costello.takeOut d φ (fun l' => f (disc (q :: t) :: l')) post =
          ((t.length + 1 - 3 : ℕ) : ℤ).negOnePow •
            Costello.takeOut d φ (fun l' => f (disc (t ++ [q]) :: l')) post := by
        rw [← takeOut_smul]
        exact takeOut_congr fun l' h' => hf.rotate [] l' q t (by simp; omega)
      have e : degree d (disc (q :: t) : Item α β) = degree d (disc (t ++ [q]) : Item α β) := by
        simp [degree, cellDim, detCount]
      simp only [nil_append, Costello.takeOut, hxy, smul_add, hrot q t, e, mul_smul, Units.smul_def]
      rw [smul_comm ((d * degree d (disc (t ++ [q]) : Item α β)).negOnePow : ℤ)]
    | cons z pre ih =>
      intro post q t h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨pre.length + post.length, by simp at h; omega⟩
      simp only [cons_append, Costello.takeOut]
      rw [hf.rotate pre post q t (by simp at h; omega),
        ih (hf.cons z) post q t (by simp at h; omega),
        smul_add, smul_comm (φ z), smul_comm (d * z.degree d).negOnePow]
  reverse pre := by
    induction pre generalizing f n with
    | nil =>
      intro post a b h
      obtain rfl : post.length = n := by simpa using h
      have hxy : Costello.takeOut d φ (fun l' => f (edge a b :: l')) post =
          d.negOnePow • Costello.takeOut d φ (fun l' => f (edge b a :: l')) post := by
        rw [← takeOut_smul]
        exact takeOut_congr fun l' h' => hf.reverse [] l' a b (by simp; omega)
      have e : degree d (edge a b : Item α β) = degree d (edge b a : Item α β) := rfl
      simp only [nil_append, Costello.takeOut, hxy, smul_add, hrev a b, e, mul_smul, Units.smul_def]
      rw [smul_comm ((d * degree d (edge b a : Item α β)).negOnePow : ℤ)]
    | cons z pre ih =>
      intro post a b h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨pre.length + post.length, by simp at h; omega⟩
      simp only [cons_append, Costello.takeOut]
      rw [hf.reverse pre post a b (by simp at h; omega),
        ih (hf.cons z) post a b (by simp at h; omega),
        smul_add, smul_comm (φ z), smul_comm (d * z.degree d).negOnePow]

/-- Two items of opposite degree may be moved past any item. -/
theorem IsKoszul.pair {F : CellList α β → Q} {R : CellList α β} (hF : IsKoszul d (R.length + 3) F)
    {x e : Item α β} (z : Item α β) (h : x.degree d + e.degree d = 0) :
    F (x :: e :: z :: R) = F (z :: x :: e :: R) := by
  have h₁ := hF.exchange [x] R e z (by simp; omega)
  have h₂ := hF.exchange [] (e :: R) x z (by simp)
  simp only [nil_append, singleton_append] at h₁ h₂
  rw [h₁, h₂, smul_smul, ← Int.negOnePow_add, ← add_mul, add_comm (e.degree d), h]
  simp

/-- Two items of opposite degree may be moved to the front. -/
theorem IsKoszul.pair_front {x e : Item α β} (h : x.degree d + e.degree d = 0)
    (post : CellList α β) : ∀ (pre : CellList α β) {n : ℕ} {F : CellList α β → Q},
      IsKoszul d n F → pre.length + post.length + 2 = n →
        F (pre ++ x :: e :: post) = F (x :: e :: (pre ++ post))
  | [], _, _, _, _ => rfl
  | z :: pre, n, F, hF, hn => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨pre.length + post.length + 2, by simp at hn; omega⟩
    have h₁ := pair_front h post pre (hF.cons z) (by simp at hn; omega)
    have h₂ := IsKoszul.pair (R := pre ++ post) (F := F)
      (by convert hF using 1; simp at hn ⊢; omega) z h
    exact h₁.trans h₂.symm

end FurtherTheory.Costello
