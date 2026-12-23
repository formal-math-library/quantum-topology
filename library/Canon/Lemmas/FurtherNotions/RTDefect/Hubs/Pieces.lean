/-
Pieces of walls with one more mark.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.PieceUnique

/-!
# Pieces of walls with one more mark

A mark on a wall next to another mark divides a piece of the wall into an edge and the rest.

## Main definitions

* `FurtherNotions.RTDefect.AreEnds S M x y`: the edges `x` and `y` are the ends of a piece of wall.

## Main results

* `FurtherNotions.RTDefect.exists_piece_insert`, `FurtherNotions.RTDefect.areEnds_insert`: the pieces with
  one more mark.
-/

open CategoryTheory Finset DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex
  FurtherTheory.RTDefect

universe v

namespace FurtherNotions.RTDefect

/-- The edges from `x.1` to `x.2` and from `y.1` to `y.2` are the two ends of a piece of wall
between the marks `M`. -/
def AreEnds {L : Fin 4 → Type*} (S : StratifiedComplex L 1) (M : Set ℕ) (x y : ℕ × ℕ) : Prop :=
  ∃ l, IsPiece S M l ∧ [x.1, x.2] <+: l ∧ [y.1, y.2] <+: l.reverse

section Combinatorics

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {M : Set ℕ} {v a b : ℕ}

/-- The pieces away from `v` stay the same. -/
theorem isPiece_insert_iff {l : List ℕ} (hvl : v ∉ l) :
    IsPiece S (insert v M) l ↔ IsPiece S M l := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [Set.mem_insert_iff, or_iff_right (ne_of_mem_of_not_mem (List.getElem_mem hi) hvl)]

/-- An edge in a wall between marks is a piece. -/
theorem isPiece_pair (h : IsWallEdge S a b) (ha : a ∈ M) (hb : b ∈ M) : IsPiece S M [a, b] := by
  refine ⟨by simpa using h, fun u w h => by simpa using h.length_le, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => simp [ha]
  | 1, _ => simp [hb]

/-- The rest of a piece behind its first edge. -/
private theorem isPiece_insert_of_cons {t : List ℕ} (hl : IsPiece S M (a :: v :: t)) (hv : v ∉ t) :
    IsPiece S (insert v M) (v :: t) := by
  refine ⟨hl.1.tail, fun u w h => hl.2.1 u w (h.trans (List.suffix_cons a _).isInfix),
    fun i hi => ?_⟩
  rcases i with _ | i
  · simp
  · have h := hl.2.2 (i + 2) (by simpa using hi)
    have h' := ne_of_mem_of_not_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hv
    simpa [h'] using h

/-- A mark on a piece of wall is one of its ends. -/
theorem eq_end_of_isPiece {l : List ℕ} (hl : IsPiece S M l) (hvl : v ∈ l) (hv : v ∈ M) :
    l.head? = some v ∨ l.getLast? = some v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvl
  rcases (hl.2.2 i hi).1 hv with rfl | h
  · exact .inl (List.head?_eq_getElem? ▸ List.getElem?_eq_getElem hi)
  · exact .inr (by rw [List.getLast?_eq_getElem?, ← h]; exact List.getElem?_eq_getElem hi)

/-- A piece of wall ends at the next mark. -/
theorem eq_nil_of_isPiece {s t : List ℕ} (hl : IsPiece S M (s ++ a :: t)) (hs : s ≠ [])
    (ha : a ∈ M) : t = [] := by
  have h := hl.2.2 s.length (by simp)
  simpa [ha, hs] using h

/-- An edge of a piece from a mark is the first one. -/
private theorem eq_nil_of_isPiece_cons (ha : a ∈ M) {s t : List ℕ}
    (hl : IsPiece S M (s ++ a :: v :: t)) : s = [] := by
  by_contra hs
  simpa using eq_nil_of_isPiece hl hs ha

/-- Around `v` a piece of wall has the two edges of the wall. -/
private theorem exists_of_mem_piece (hv : v ∉ M) (h : ∀ u, IsWallEdge S v u ↔ u = a ∨ u = b)
    {s t : List ℕ} (hl : IsPiece S M (s ++ v :: t)) :
    ∃ s' t', s = s' ++ [a] ∧ t = b :: t' ∨ s = s' ++ [b] ∧ t = a :: t' := by
  have h₀ := hl.2.2 s.length (by simp)
  rcases s.eq_nil_or_concat' with rfl | ⟨s, x, rfl⟩
  · simp [hv] at h₀
  rcases t with _ | ⟨y, t⟩
  · simp [hv] at h₀
  have hx := List.isChain_pair.1 (hl.1.infix (l₁ := [x, v]) ⟨s, y :: t, by simp⟩)
  have hy := (h y).1 (List.isChain_pair.1 (hl.1.infix (l₁ := [v, y]) ⟨s ++ [x], t, by simp⟩))
  have hxy : x ≠ y := fun e => hl.2.1 x v ⟨s, t, by simp [e]⟩
  rcases (h x).1 ⟨hx.1.symm, pair_comm x v ▸ hx.2⟩ with rfl | rfl
  · exact ⟨s, t, .inl ⟨rfl, by rw [hy.resolve_left hxy.symm]⟩⟩
  · exact ⟨s, t, .inr ⟨rfl, by rw [hy.resolve_right hxy.symm]⟩⟩

/-- A piece of wall through `v` begins or ends with the edge from `a` to `v`. -/
private theorem eq_of_mem_piece (hv : v ∉ M) (ha : a ∈ M)
    (h : ∀ u, IsWallEdge S v u ↔ u = a ∨ u = b) {l : List ℕ} (hl : IsPiece S M l) (hvl : v ∈ l) :
    ∃ t, l = a :: v :: b :: t ∨ l.reverse = a :: v :: b :: t := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hvl
  obtain ⟨s, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_of_mem_piece hv h hl
  · obtain rfl := eq_nil_of_isPiece_cons ha (t := b :: t) (by simpa using hl)
    exact ⟨t, .inl rfl⟩
  · have h₁ := eq_nil_of_isPiece_cons ha (s := t.reverse) (t := b :: s.reverse)
      (by simpa using isPiece_reverse hl)
    exact ⟨s.reverse, .inr (by simp [h₁])⟩

end Combinatorics

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}
  (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {M : Set ℕ}
  (hM : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ M)
  (hp : ∀ u w, IsWallEdge S u w → ∃ l, IsPiece S M l ∧ [u, w] <:+: l)
  {v a b : ℕ} (hv : v ∉ M) (ha : a ∈ M) (h : ∀ u, IsWallEdge S v u ↔ u = a ∨ u = b)
include hS hM hv ha h

/-- A piece of wall passes `v` once. -/
private theorem notMem_of_isPiece_cons {t : List ℕ} (hl : IsPiece S M (a :: v :: t)) : v ∉ t := by
  intro hvt
  obtain ⟨s, r, rfl⟩ := List.append_of_mem hvt
  obtain ⟨s', t', ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩⟩ :=
    exists_of_mem_piece hv h (s := a :: v :: s) (t := r) (by simpa using hl)
  · have h₂ : a :: v :: (s ++ v :: b :: t') = s' ++ a :: v :: b :: t' := by
      have := congrArg (· ++ v :: b :: t') h₁
      simpa using this
    obtain rfl := eq_nil_of_isPiece_cons ha (h₂ ▸ hl)
    simp at h₁
  · have h₂ := eq_nil_of_isPiece_cons ha (s := t'.reverse) (t := (a :: v :: s).reverse)
      (by simpa using isPiece_reverse hl)
    obtain rfl := List.reverse_eq_nil_iff.1 h₂
    exact iff_not_self (isInward_of_isChain hS _ hl.2.1 hl.1
      (fun u hu x hx => notMem_of_isPiece hl hu (hM u x hx)) ⟨a :: v :: s, by simp⟩)

include hp

/-- The walls still consist of pieces. -/
theorem exists_piece_insert (u w : ℕ) (hw : IsWallEdge S u w) :
    ∃ l, IsPiece S (insert v M) l ∧ [u, w] <:+: l := by
  have hva : IsPiece S (insert v M) [v, a] := isPiece_pair ((h a).2 (.inl rfl)) (.inl rfl) (.inr ha)
  have key {u w : ℕ} {t : List ℕ} (hl : IsPiece S M (a :: v :: b :: t))
      (h' : [u, w] <:+: a :: v :: b :: t) : ∃ l, IsPiece S (insert v M) l ∧ [u, w] <:+: l := by
    rcases List.infix_cons_iff.1 h' with h' | h'
    · obtain ⟨rfl, rfl⟩ : a = u ∧ v = w := by simpa [eq_comm] using h'
      exact ⟨_, isPiece_reverse hva, List.infix_refl _⟩
    · exact ⟨_, isPiece_insert_of_cons hl (notMem_of_isPiece_cons hS hM hv ha h hl), h'⟩
  obtain ⟨l, hl, h'⟩ := hp u w hw
  by_cases hvl : v ∈ l
  · obtain ⟨t, ht | ht⟩ := eq_of_mem_piece hv ha h hl hvl
    · exact key (ht ▸ hl) (ht ▸ h')
    · obtain ⟨l', hl', h''⟩ := key (ht ▸ isPiece_reverse hl) (ht ▸ List.reverse_infix.2 h')
      exact ⟨_, isPiece_reverse hl', List.reverse_infix.2 h''⟩
  · exact ⟨l, (isPiece_insert_iff hvl).2 hl, h'⟩

/-- The ends of the pieces with the further mark `v` next to the mark `a`. -/
theorem areEnds_insert :
    (∀ x y, x.1 ∈ M → y.1 ∈ M → x ≠ (a, v) → y ≠ (a, v) →
      (AreEnds S (insert v M) x y ↔ AreEnds S M x y)) ∧
    (∀ y, y.1 ∈ M → y ≠ (a, v) → (AreEnds S (insert v M) (v, b) y ↔ AreEnds S M (a, v) y)) ∧
    ∀ y, (AreEnds S (insert v M) (v, a) y ↔ y = (a, v)) ∧
      (AreEnds S (insert v M) (a, v) y ↔ y = (v, a)) := by
  have hva : IsPiece S (insert v M) [v, a] := isPiece_pair ((h a).2 (.inl rfl)) (.inl rfl) (.inr ha)
  have hM' (u x) (hu : S.label {u} = some ⟨1, x⟩) : u ∈ insert v M := .inr (hM u x hu)
  obtain ⟨t₀, h₀⟩ : ∃ t, IsPiece S M (a :: v :: b :: t) := by
    obtain ⟨l, hl, h'⟩ := hp v a ((h a).2 (.inl rfl))
    obtain ⟨t, ht | ht⟩ := eq_of_mem_piece hv ha h hl (h'.subset (by simp))
    · exact ⟨t, ht ▸ hl⟩
    · exact ⟨t, ht ▸ isPiece_reverse hl⟩
  have h₀' := isPiece_insert_of_cons h₀ (notMem_of_isPiece_cons hS hM hv ha h h₀)
  have hr : (a :: v :: b :: t₀).reverse = (v :: b :: t₀).reverse ++ [a] := by simp
  refine ⟨fun x y hx hy hx' hy' => ?_, fun y hy hy' => ⟨?_, ?_⟩, fun y => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · refine exists_congr fun l => and_congr_left fun h' => ?_
    by_cases hvl : v ∈ l
    · obtain ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ := h'
      refine iff_of_false (fun hl => ?_) fun hl => ?_
      · rcases eq_end_of_isPiece hl hvl (.inl rfl) with h' | h'
        · rw [← hs] at h'
          exact hv (Option.some.inj h' ▸ hx)
        · rw [← List.head?_reverse, ← hr] at h'
          exact hv (Option.some.inj h' ▸ hy)
      · obtain ⟨t, ht | ht⟩ := eq_of_mem_piece hv ha h hl hvl
        · obtain ⟨h₁, h₂⟩ := List.cons.inj (hs.trans ht)
          exact hx' (Prod.ext h₁ (List.cons.inj h₂).1)
        · obtain ⟨h₁, h₂⟩ := List.cons.inj (hr.trans ht)
          exact hy' (Prod.ext h₁ (List.cons.inj h₂).1)
    · exact isPiece_insert_iff hvl
  · rintro ⟨l, hl, h₁, h₂⟩
    obtain rfl := eq_of_isPiece hS hM' hl h₀' h₁.isInfix ⟨[], t₀, rfl⟩
    exact ⟨_, h₀, ⟨b :: t₀, rfl⟩, hr ▸ h₂.trans (List.prefix_append _ _)⟩
  · rintro ⟨l, hl, h₁, h₂⟩
    obtain rfl := eq_of_isPiece hS hM hl h₀ h₁.isInfix ⟨[], b :: t₀, rfl⟩
    exact ⟨_, h₀', ⟨t₀, rfl⟩, List.prefix_of_prefix_length_le h₂ (hr ▸ List.prefix_append _ _)
      (by simp)⟩
  · rintro ⟨l, hl, h₁, h₂⟩
    obtain rfl := eq_of_isPiece hS hM' hl hva h₁.isInfix (List.infix_refl _)
    exact Prod.ext_iff.2 (by simpa using h₂)
  · rintro rfl
    exact ⟨_, hva, List.prefix_rfl, List.prefix_rfl⟩
  · rintro ⟨l, hl, h₁, h₂⟩
    obtain rfl := eq_of_isPiece hS hM' hl (isPiece_reverse hva) h₁.isInfix (List.infix_refl _)
    exact Prod.ext_iff.2 (by simpa using h₂)
  · rintro rfl
    exact ⟨_, isPiece_reverse hva, List.prefix_rfl, List.prefix_rfl⟩

end FurtherNotions.RTDefect
