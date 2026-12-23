import Canon.Lemmas.Hecke.Seminormal.QInt
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Standard fillings of convex sets of cells

A cell is a pair `(row, column)` of natural numbers, ordered componentwise; its content is the
column minus the row. For a finite set `D` of cells, a filling of `D` with `m` entries is a
bijection `t` from the positions `Fin m` onto `D`: `t i` is the cell that carries the entry `i`.
It is standard (`HeckeAlgebraB.Seminormal.IsStd`) when a cell lying below and to the right of
another one comes later, and column standard (`IsColStd`) when this holds for cells of the same
column. For a Young diagram these are the standard Young tableaux; a set `D` that is convex for
the order of the cells is a skew diagram.

The lemmas of this file describe two consecutive entries of a standard filling of a convex set:
either their cells are neighbours in a row or in a column, or they are incomparable and the
filling with the two entries exchanged is standard. In every case the two contents differ, and so
do the contents of the entries `i` and `i + 2`.
-/

namespace HeckeAlgebraB

namespace Seminormal

/-- The content of a cell: its column minus its row. -/
def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - (c.1 : ℤ)

/-- The content of the right neighbour of a cell. -/
theorem content_right (c : ℕ × ℕ) : content (c.1, c.2 + 1) = content c + 1 := by
  simp only [content]
  push_cast
  ring

/-- The content of the lower neighbour of a cell. -/
theorem content_below (c : ℕ × ℕ) : content (c.1 + 1, c.2) = content c - 1 := by
  simp only [content]
  push_cast
  ring

/-- Two cells of the same content are comparable. -/
theorem le_total_of_content_eq {a b : ℕ × ℕ} (hc : content a = content b) : a ≤ b ∨ b ≤ a := by
  simp only [content] at hc
  rcases le_total a.1 b.1 with h | h
  · left
    exact Prod.le_def.2 ⟨h, by omega⟩
  · right
    exact Prod.le_def.2 ⟨h, by omega⟩

/-- A filling of the finite set `D` of cells with `m` entries: a bijection from the positions
onto `D`. -/
structure IsFilling (D : Finset (ℕ × ℕ)) {m : ℕ} (t : Fin m → ℕ × ℕ) : Prop where
  /-- Distinct positions carry distinct cells. -/
  injective : Function.Injective t
  /-- The cells of `D` are those that occur. -/
  mem_iff : ∀ c, c ∈ D ↔ ∃ i, t i = c

/-- A standard filling of `D`: a filling in which a cell that is weakly below and weakly to the
right of another cell comes later. -/
structure IsStd (D : Finset (ℕ × ℕ)) {m : ℕ} (t : Fin m → ℕ × ℕ) : Prop
    extends IsFilling D t where
  /-- The positions increase with the cells. -/
  mono : ∀ i j, t i ≤ t j → i ≤ j

/-- A column standard filling of `D`: a filling in which, within each column, a lower cell comes
later. -/
structure IsColStd (D : Finset (ℕ × ℕ)) {m : ℕ} (t : Fin m → ℕ × ℕ) : Prop
    extends IsFilling D t where
  /-- The positions increase down each column. -/
  mono : ∀ i j, t i ≤ t j → (t i).2 = (t j).2 → i ≤ j

/-- A standard filling is column standard. -/
theorem IsStd.isColStd {D : Finset (ℕ × ℕ)} {m : ℕ} {t : Fin m → ℕ × ℕ} (h : IsStd D t) :
    IsColStd D t :=
  ⟨h.toIsFilling, fun i j hij _ => h.mono i j hij⟩

/-- Every cell of a filling belongs to the filled set. -/
theorem IsFilling.mem {D : Finset (ℕ × ℕ)} {m : ℕ} {t : Fin m → ℕ × ℕ} (h : IsFilling D t)
    (i : Fin m) : t i ∈ D :=
  (h.mem_iff _).2 ⟨i, rfl⟩

/-- Exchanging two entries of a filling gives a filling. -/
theorem IsFilling.comp_swap {D : Finset (ℕ × ℕ)} {m : ℕ} {t : Fin m → ℕ × ℕ} (h : IsFilling D t)
    (i j : Fin m) : IsFilling D (t ∘ Equiv.swap i j) := by
  refine ⟨h.injective.comp (Equiv.swap i j).injective, fun c => ?_⟩
  rw [h.mem_iff]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨Equiv.swap i j l, by simp⟩
  · rintro ⟨l, rfl⟩
    exact ⟨Equiv.swap i j l, rfl⟩

/-- The transposition of two neighbouring positions reverses the order of these two positions
only. -/
theorem eq_of_swap_le_swap {m : ℕ} {i j : Fin m} (hij : j.val = i.val + 1) {a b : Fin m}
    (hba : b < a) (h : Equiv.swap i j a ≤ Equiv.swap i j b) : a = j ∧ b = i := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h
  rw [Fin.lt_def] at hba
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;>
    simp only [Fin.le_def, Fin.ext_iff] at * <;> omega

section Geometry

variable {D : Finset (ℕ × ℕ)} {m : ℕ} {t : Fin m → ℕ × ℕ}

/-- In a standard filling of a convex set, a cell between the cells of two positions sits at a
position between them. -/
theorem IsStd.exists_between (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStd D t) {i j : Fin m}
    {c : ℕ × ℕ} (h₁ : t i ≤ c) (h₂ : c ≤ t j) : ∃ l, t l = c ∧ i ≤ l ∧ l ≤ j := by
  have hc : c ∈ D := hD.out (ht.mem i) (ht.mem j) ⟨h₁, h₂⟩
  obtain ⟨l, rfl⟩ := (ht.mem_iff c).1 hc
  exact ⟨l, rfl, ht.mono _ _ h₁, ht.mono _ _ h₂⟩

/-- In a standard filling of a convex set, if the cell of an entry is below or to the right of
the cell of the preceding entry, then it is its right neighbour or its lower neighbour. -/
theorem IsStd.adjacent_of_le (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStd D t) {i j : Fin m}
    (hij : j.val = i.val + 1) (hle : t i ≤ t j) :
    t j = ((t i).1, (t i).2 + 1) ∨ t j = ((t i).1 + 1, (t i).2) := by
  obtain ⟨h1, h2⟩ := Prod.le_def.1 hle
  have hne : t i ≠ t j := fun h => by
    have := ht.injective h
    rw [Fin.ext_iff] at this
    omega
  by_contra hcon
  rw [not_or] at hcon
  rcases Nat.lt_or_ge (t i).1 (t j).1 with hlt | hge
  · obtain ⟨l, hl, hil, hlj⟩ := ht.exists_between hD (i := i) (j := j) (c := ((t i).1 + 1, (t i).2))
      (Prod.le_def.2 ⟨Nat.le_succ _, le_refl _⟩) (Prod.le_def.2 ⟨hlt, h2⟩)
    have hli : l ≠ i := fun h => by
      rw [h] at hl
      have := congrArg Prod.fst hl
      simp at this
    have hlj' : l ≠ j := fun h => by
      rw [h] at hl
      exact hcon.2 hl
    rw [Fin.le_def] at hil hlj
    rw [Ne, Fin.ext_iff] at hli hlj'
    omega
  · have h1' : (t i).1 = (t j).1 := le_antisymm h1 hge
    have h2' : (t i).2 < (t j).2 := by
      rcases Nat.lt_or_ge (t i).2 (t j).2 with h | h
      · exact h
      · exact absurd (Prod.ext h1' (le_antisymm h2 h)) hne
    obtain ⟨l, hl, hil, hlj⟩ := ht.exists_between hD (i := i) (j := j) (c := ((t i).1, (t i).2 + 1))
      (Prod.le_def.2 ⟨le_refl _, Nat.le_succ _⟩) (Prod.le_def.2 ⟨h1, h2'⟩)
    have hli : l ≠ i := fun h => by
      rw [h] at hl
      have := congrArg Prod.snd hl
      simp at this
    have hlj' : l ≠ j := fun h => by
      rw [h] at hl
      exact hcon.1 hl
    rw [Fin.le_def] at hil hlj
    rw [Ne, Fin.ext_iff] at hli hlj'
    omega

/-- In a standard filling, the cell of an entry is never above or to the left of the cell of the
preceding entry. -/
theorem IsStd.not_le (ht : IsStd D t) {i j : Fin m} (hij : j.val = i.val + 1) : ¬ t j ≤ t i := by
  intro h
  have := ht.mono _ _ h
  rw [Fin.le_def] at this
  omega

/-- Two consecutive entries of a standard filling of a convex set have different contents. -/
theorem IsStd.content_ne (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStd D t) {i j : Fin m}
    (hij : j.val = i.val + 1) : content (t i) ≠ content (t j) := by
  intro hc
  rcases le_total_of_content_eq hc with h | h
  · rcases ht.adjacent_of_le hD hij h with h' | h'
    · rw [h', content_right] at hc
      omega
    · rw [h', content_below] at hc
      omega
  · exact ht.not_le hij h

/-- The contents of two consecutive entries of a standard filling of a convex set whose cells
are comparable differ by one. -/
theorem IsStd.content_of_le (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStd D t) {i j : Fin m}
    (hij : j.val = i.val + 1) (hle : t i ≤ t j) :
    content (t j) = content (t i) + 1 ∨ content (t j) = content (t i) - 1 := by
  rcases ht.adjacent_of_le hD hij hle with h | h
  · left
    rw [h, content_right]
  · right
    rw [h, content_below]

/-- The entries `i` and `i + 2` of a standard filling of a convex set have different contents. -/
theorem IsStd.content_ne_two (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStd D t)
    {i l : Fin m} (hil : l.val = i.val + 2) : content (t i) ≠ content (t l) := by
  intro hc
  rcases le_total_of_content_eq hc with h | h
  · have hne : t i ≠ t l := fun h' => by
      have := ht.injective h'
      rw [Fin.ext_iff] at this
      omega
    obtain ⟨h1, h2⟩ := Prod.le_def.1 h
    have hc' := hc
    simp only [content] at hc'
    have hlt : (t i).1 < (t l).1 := by
      by_contra hcon
      exact hne (Prod.ext (by omega) (by omega))
    obtain ⟨a, ha, hia, hal⟩ := ht.exists_between hD (i := i) (j := l)
      (c := ((t i).1 + 1, (t i).2)) (Prod.le_def.2 ⟨Nat.le_succ _, le_refl _⟩)
      (Prod.le_def.2 ⟨hlt, h2⟩)
    obtain ⟨b, hb, hib, hbl⟩ := ht.exists_between hD (i := i) (j := l)
      (c := ((t i).1, (t i).2 + 1)) (Prod.le_def.2 ⟨le_refl _, Nat.le_succ _⟩)
      (Prod.le_def.2 ⟨h1, by omega⟩)
    have hai : a ≠ i := fun h' => by
      rw [h'] at ha
      have := congrArg Prod.fst ha
      simp at this
    have hal' : a ≠ l := fun h' => by
      rw [h'] at ha
      have h3 := congrArg Prod.fst ha
      have h4 := congrArg Prod.snd ha
      simp only at h3 h4
      omega
    have hbi : b ≠ i := fun h' => by
      rw [h'] at hb
      have := congrArg Prod.snd hb
      simp at this
    have hbl' : b ≠ l := fun h' => by
      rw [h'] at hb
      have h3 := congrArg Prod.fst hb
      have h4 := congrArg Prod.snd hb
      simp only at h3 h4
      omega
    have hab : a = b := by
      rw [Fin.le_def] at hia hal hib hbl
      rw [Ne, Fin.ext_iff] at hai hal' hbi hbl'
      rw [Fin.ext_iff]
      omega
    rw [hab, hb] at ha
    have := congrArg Prod.fst ha
    simp at this
  · have := ht.mono _ _ h
    rw [Fin.le_def] at this
    omega

/-- Exchanging two consecutive entries of a standard filling whose cells are incomparable gives a
standard filling. -/
theorem IsStd.comp_swap (ht : IsStd D t) {i j : Fin m} (hij : j.val = i.val + 1)
    (h : ¬ t i ≤ t j) : IsStd D (t ∘ Equiv.swap i j) := by
  refine ⟨ht.toIsFilling.comp_swap i j, fun a b hab => ?_⟩
  by_contra hcon
  rw [_root_.not_le] at hcon
  obtain ⟨rfl, rfl⟩ := eq_of_swap_le_swap hij hcon (ht.mono _ _ hab)
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hab
  exact h hab

/-- If exchanging two consecutive entries of a standard filling gives a standard filling, then
the two cells are incomparable. -/
theorem IsStd.not_le_of_comp_swap {i j : Fin m} (ht : IsStd D (t ∘ Equiv.swap i j))
    (hij : j.val = i.val + 1) : ¬ t i ≤ t j := by
  intro h
  have := ht.mono j i (by simpa using h)
  rw [Fin.le_def] at this
  omega

/-- If exchanging two consecutive entries of a column standard filling of a convex set does not
give a column standard filling, then the content of the first cell is one more than the content
of the second. -/
theorem IsColStd.content_of_not_comp_swap (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (ht : IsColStd D t) {i j : Fin m} (hij : j.val = i.val + 1)
    (h : ¬ IsColStd D (t ∘ Equiv.swap i j)) : content (t i) = content (t j) + 1 := by
  have h' : ¬ ∀ a b, (t ∘ Equiv.swap i j) a ≤ (t ∘ Equiv.swap i j) b →
      ((t ∘ Equiv.swap i j) a).2 = ((t ∘ Equiv.swap i j) b).2 → a ≤ b :=
    fun hm => h ⟨ht.toIsFilling.comp_swap i j, hm⟩
  push Not at h'
  obtain ⟨a, b, hab, hcol, hba⟩ := h'
  obtain ⟨rfl, rfl⟩ := eq_of_swap_le_swap hij hba (ht.mono _ _ hab hcol)
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hab hcol
  obtain ⟨h1, h2⟩ := Prod.le_def.1 hab
  have hne : t b ≠ t a := fun h' => by
    have := ht.injective h'
    rw [Fin.ext_iff] at this
    omega
  have hlt : (t b).1 < (t a).1 := by
    by_contra hcon
    exact hne (Prod.ext (by omega) hcol)
  have hadj : (t a).1 = (t b).1 + 1 := by
    by_contra hcon
    have hc : ((t b).1 + 1, (t b).2) ∈ D :=
      hD.out (ht.mem b) (ht.mem a) ⟨Prod.le_def.2 ⟨Nat.le_succ _, le_refl _⟩,
        Prod.le_def.2 ⟨hlt, h2⟩⟩
    obtain ⟨l, hl⟩ := (ht.mem_iff _).1 hc
    have hbl := ht.mono b l (by rw [hl]; exact Prod.le_def.2 ⟨Nat.le_succ _, le_refl _⟩)
      (by rw [hl])
    have hla := ht.mono l a (by rw [hl]; exact Prod.le_def.2 ⟨hlt, h2⟩) (by rw [hl]; exact hcol)
    have hlb : l ≠ b := fun h' => by
      rw [h'] at hl
      have := congrArg Prod.fst hl
      simp at this
    have hla' : l ≠ a := fun h' => by
      rw [h'] at hl
      have := congrArg Prod.fst hl
      simp only at this
      omega
    rw [Fin.le_def] at hbl hla
    rw [Ne, Fin.ext_iff] at hlb hla'
    omega
  simp only [content]
  omega

/-- If a column standard filling of a convex set is not standard, but becomes standard when two
consecutive entries are exchanged, then the content of the first of the two cells is one more
than the content of the second. -/
theorem IsColStd.content_of_isStd_comp_swap (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (ht : IsColStd D t) {i j : Fin m} (hij : j.val = i.val + 1) (hns : ¬ IsStd D t)
    (hs : IsStd D (t ∘ Equiv.swap i j)) : content (t i) = content (t j) + 1 := by
  have h' : ¬ ∀ a b, t a ≤ t b → a ≤ b := fun hm => hns ⟨ht.toIsFilling, hm⟩
  push Not at h'
  obtain ⟨a, b, hab, hba⟩ := h'
  have hab' : (t ∘ Equiv.swap i j) (Equiv.swap i j a) ≤ (t ∘ Equiv.swap i j) (Equiv.swap i j b) := by
    simpa using hab
  have hsw := hs.mono _ _ hab'
  obtain ⟨rfl, rfl⟩ := eq_of_swap_le_swap hij hba hsw
  have hle : (t ∘ Equiv.swap b a) b ≤ (t ∘ Equiv.swap b a) a := by simpa using hab
  rcases hs.adjacent_of_le hD hij hle with h | h
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    rw [h, content_right]
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    exfalso
    have := ht.mono a b hab (by rw [h])
    rw [Fin.le_def] at this
    omega

end Geometry

end Seminormal

end HeckeAlgebraB
