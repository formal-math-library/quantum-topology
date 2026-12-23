/-
The triangulation of a polygon given by a binary tree.
-/
import Canon.Lemmas.Links2.PolygonFlip
import Canon.Published2.PolygonFlip.BinaryTree

/-!
# Binary trees and triangulations of a polygon

The binary trees with `n + 1` nodes correspond to the triangulations of a polygon with `n + 3`
vertices, and rotations correspond to flips.
-/

namespace Published2.PolygonFlip

open BinaryTree

/-- The edges of the triangulation given by a binary tree. -/
def Edge : BinaryTree Unit → ℕ → ℕ → ℕ → Prop
  | nil, i, x, y => x = i ∧ y = i + 1
  | node _ l r, i, x, y => x = i ∧ y = i + l.numNodes + r.numNodes + 2 ∨ Edge l i x y ∨
      Edge r (i + l.numNodes + 1) x y

variable {t t' : BinaryTree Unit} {i x y u v : ℕ}

theorem Edge.bounds (h : Edge t i x y) : i ≤ x ∧ x < y ∧ y ≤ i + t.numNodes + 1 := by
  induction t generalizing i with
  | nil => simp only [Edge, numNodes] at h ⊢; omega
  | node _ l r ihl ihr =>
    simp only [numNodes]
    obtain h | h | h := h
    · omega
    · have := ihl h
      omega
    · have := ihr h
      omega

theorem edge_top (t : BinaryTree Unit) (i : ℕ) : Edge t i i (i + t.numNodes + 1) := by
  cases t with
  | nil => exact ⟨rfl, rfl⟩
  | node _ l r => exact .inl ⟨rfl, by simp only [numNodes]; omega⟩

theorem edge_side (h : i ≤ x) (h' : x ≤ i + t.numNodes) : Edge t i x (x + 1) := by
  induction t generalizing i with
  | nil => simp only [Edge, numNodes] at h' ⊢; omega
  | node _ l r ihl ihr =>
    simp only [numNodes] at h'
    obtain hx | hx := le_or_gt x (i + l.numNodes)
    exacts [.inr (.inl (ihl h hx)), .inr (.inr (ihr (by omega) (by omega)))]

theorem Edge.noncrossing (h : Edge t i x y) (h' : Edge t i u v) (hxu : x < u) (huy : u < y)
    (hyv : y < v) : False := by
  induction t generalizing i with
  | nil => simp only [Edge] at h h'; omega
  | node _ l r ihl ihr =>
    have k := h.bounds
    have k' := h'.bounds
    simp only [numNodes] at k k'
    obtain h | h | h := h
    · omega
    · have := h.bounds
      obtain h' | h' | h' := h'
      · omega
      · exact ihl h h'
      · have := h'.bounds
        omega
    · have := h.bounds
      obtain h' | h' | h' := h'
      · omega
      · have := h'.bounds
        omega
      · exact ihr h h'

theorem edge_of_noncrossing (h₁ : i ≤ x) (h₂ : x < y) (h₃ : y ≤ i + t.numNodes + 1)
    (h : ∀ u v, Edge t i u v → ¬Cross x y u v) : Edge t i x y := by
  induction t generalizing i with
  | nil => simp only [Edge, numNodes] at h₃ ⊢; omega
  | node _ l r ihl ihr =>
    simp only [numNodes] at h₃
    have k₁ := h _ _ (.inr (.inl (edge_top l i)))
    have k₂ := h _ _ (.inr (.inr (edge_top r _)))
    obtain hy | hy := le_or_gt y (i + l.numNodes + 1)
    · exact .inr (.inl (ihl h₁ hy fun u v h' => h u v (.inr (.inl h'))))
    obtain hx | hx := le_or_gt (i + l.numNodes + 1) x
    · exact .inr (.inr (ihr hx (by omega) fun u v h' => h u v (.inr (.inr h'))))
    · exact .inl (by omega)

/-- The triangles of a binary tree are those whose three sides are edges. -/
theorem mem_treeTriangles {s : Finset ℕ} : s ∈ treeTriangles t i ↔
    ∃ x y z, s = {x, y, z} ∧ Edge t i x y ∧ Edge t i y z ∧ Edge t i x z := by
  induction t generalizing i with
  | nil =>
    simp only [treeTriangles, Finset.notMem_empty, Edge, false_iff, not_exists, not_and]
    omega
  | node _ l r ihl ihr =>
    simp only [treeTriangles, Finset.mem_union, Finset.mem_singleton, ihl, ihr]
    constructor
    · rintro (rfl | ⟨x, y, z, rfl, h₁, h₂, h₃⟩ | ⟨x, y, z, rfl, h₁, h₂, h₃⟩)
      · refine ⟨_, _, _, rfl, .inr (.inl (edge_top l i)), .inr (.inr ?_), .inl ⟨rfl, rfl⟩⟩
        have := edge_top r (i + l.numNodes + 1)
        rwa [show i + l.numNodes + 1 + r.numNodes + 1 = i + l.numNodes + r.numNodes + 2 by omega]
          at this
      · exact ⟨x, y, z, rfl, .inr (.inl h₁), .inr (.inl h₂), .inr (.inl h₃)⟩
      · exact ⟨x, y, z, rfl, .inr (.inr h₁), .inr (.inr h₂), .inr (.inr h₃)⟩
    · rintro ⟨x, y, z, rfl, h₁, h₂, h₃⟩
      have k₁ := h₁.bounds
      have k₂ := h₂.bounds
      have hl {u v} (h : Edge (node () l r) i u v) (hv : v ≤ i + l.numNodes + 1) : Edge l i u v := by
        obtain h' | h' | h' := h
        · omega
        · exact h'
        · have := h'.bounds
          omega
      have hr {u v} (h : Edge (node () l r) i u v) (hv : i + l.numNodes + 1 ≤ u) :
          Edge r (i + l.numNodes + 1) u v := by
        obtain h' | h' | h' := h
        · omega
        · have := h'.bounds
          omega
        · exact h'
      obtain ⟨rfl, rfl⟩ | h | h := h₃
      · left
        suffices y = x + l.numNodes + 1 by rw [this]
        obtain h | h | h := h₁
        · omega
        · have := h.bounds
          obtain h | h | h := h₂
          · omega
          all_goals
            have := h.bounds
            omega
        · have := h.bounds
          omega
      · have := h.bounds
        exact .inr (.inl ⟨x, y, z, rfl, hl h₁ (by omega), hl h₂ (by omega), h⟩)
      · have := h.bounds
        exact .inr (.inr ⟨x, y, z, rfl, hr h₁ (by omega), hr h₂ (by omega), h⟩)

open Classical in
/-- The triangulation of a polygon given by a binary tree. -/
noncomputable def ofTree {n : ℕ} (t : BinaryTree Unit) (ht : t.numNodes = n + 1) :
    PolygonTriangulation n where
  diagonals := {d | Edge t 0 d.1.1 d.1.2}
  noncrossing d hd e he h := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd he
    obtain ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ := h
    exacts [hd.noncrossing he h₁ h₂ h₃, he.noncrossing hd h₁ h₂ h₃]
  maximal d h := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    have h₁ := d.2.1
    have h₂ := d.1.2.isLt
    refine edge_of_noncrossing (Nat.zero_le _) (by omega) (by omega) fun u v h' hc => ?_
    have k := h'.bounds
    refine h ⟨(⟨u, by omega⟩, ⟨v, by omega⟩), ?_, ?_⟩ h' hc <;> dsimp only <;> omega

variable {n : ℕ} {T T' : PolygonTriangulation n} {d : PolygonDiagonal n} {ht : t.numNodes = n + 1}
  {ht' : t'.numNodes = n + 1}

theorem mem_ofTree : d ∈ (ofTree t ht).diagonals ↔ Edge t 0 d.1.1 d.1.2 := by
  simp [ofTree]

theorem joined_ofTree : Joined (ofTree t ht) x y ↔ Edge t 0 x y := by
  constructor
  · rintro ⟨h, h', rfl | ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩⟩
    · exact edge_side (Nat.zero_le _) (by omega)
    · have := edge_top t 0
      rwa [show 0 + t.numNodes + 1 = n + 2 by omega] at this
    · exact mem_ofTree.1 he
  · intro h
    have k := h.bounds
    refine ⟨k.2.1, by omega, ?_⟩
    by_cases h₁ : y = x + 1
    · exact .inl h₁
    by_cases h₂ : x = 0 ∧ y = n + 2
    · exact .inr (.inl h₂)
    · exact .inr (.inr ⟨⟨(⟨x, by omega⟩, ⟨y, by omega⟩), by dsimp only; omega, by dsimp only; omega⟩,
        mem_ofTree.2 h, rfl, rfl⟩)

theorem triangles_ofTree (ht : t.numNodes = n + 1) :
    (triangles (ofTree t ht)).image (fun s => s.image Fin.val) = treeTriangles t 0 := by
  ext s
  rw [mem_treeTriangles, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_lt_lt (Finset.mem_filter.1 hs).2.1
    obtain ⟨h₁, h₂, h₃⟩ := (mem_triangles hab hbc).1 hs
    exact ⟨a, b, c, by simp, joined_ofTree.1 h₁, joined_ofTree.1 h₂, joined_ofTree.1 h₃⟩
  · rintro ⟨x, y, z, rfl, h₁, h₂, h₃⟩
    have k₁ := h₁.bounds
    have k₂ := h₂.bounds
    exact ⟨{⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩}, (mem_triangles k₁.2.1 k₂.2.1).2
      ⟨joined_ofTree.2 h₁, joined_ofTree.2 h₂, joined_ofTree.2 h₃⟩, by simp⟩

/-- Every triangulation is given by a binary tree. -/
theorem exists_ofTree (T : PolygonTriangulation n) : ∃ t ht, ofTree t ht = T := by
  have key (m a c : ℕ) (hm : a + m + 1 = c) (h : Joined T a c) :
      ∃ t : BinaryTree Unit, t.numNodes = m ∧ ∀ x y, Edge t a x y → Joined T x y := by
    induction m using Nat.strong_induction_on generalizing a c with
    | _ m ih =>
      obtain rfl | hm' := Nat.eq_zero_or_pos m
      · refine ⟨nil, rfl, ?_⟩
        rintro x y ⟨rfl, rfl⟩
        rwa [← hm] at h
      · obtain ⟨b, hab, hbc, h₁, h₂⟩ := h.exists_between (by omega)
        obtain ⟨l, hl, kl⟩ := ih (b - a - 1) (by omega) a b (by omega) h₁
        obtain ⟨r, hr, kr⟩ := ih (c - b - 1) (by omega) b c (by omega) h₂
        refine ⟨node () l r, by simp only [numNodes]; omega, ?_⟩
        rintro x y (⟨rfl, rfl⟩ | h' | h')
        · rwa [show x + l.numNodes + r.numNodes + 2 = c by omega]
        · exact kl x y h'
        · exact kr x y (by rwa [show a + l.numNodes + 1 = b by omega] at h')
  obtain ⟨t, ht, h⟩ := key (n + 1) 0 (n + 2) (by omega) ⟨by omega, by omega, .inr (.inl ⟨rfl, rfl⟩)⟩
  refine ⟨t, ht, eq_of_subset fun d hd => ?_⟩
  have hd' := d.2
  obtain ⟨-, -, h | h | ⟨e, he, h₁, h₂⟩⟩ := h _ _ (mem_ofTree.1 hd)
  · omega
  · omega
  · exact diag_ext h₁ h₂ ▸ he

/-- Different binary trees have different edges. -/
theorem eq_of_edge (hn : t.numNodes = t'.numNodes) (h : ∀ x y, Edge t i x y → Edge t' i x y) :
    t = t' := by
  induction t generalizing t' i with
  | nil =>
    cases t' with
    | nil => rfl
    | node _ l' r' => simp at hn
  | node _ l r ihl ihr =>
    cases t' with
    | nil => simp at hn
    | node _ l' r' =>
      simp only [numNodes] at hn
      have k₁ := h _ _ (.inr (.inl (edge_top l i)))
      have k₂ := h _ _ (.inr (.inr (edge_top r _)))
      have k₃ : Edge (node () l' r') i _ _ := .inr (.inl (edge_top l' i))
      have k₄ : Edge (node () l' r') i _ _ := .inr (.inr (edge_top r' _))
      have hl : l.numNodes = l'.numNodes := by
        obtain hlt | heq | hlt := lt_trichotomy l.numNodes l'.numNodes
        · exact (k₃.noncrossing k₂ (by omega) (by omega) (by omega)).elim
        · exact heq
        · exact (k₁.noncrossing k₄ (by omega) (by omega) (by omega)).elim
      have h₁ : l = l' := ihl (i := i) hl fun x y h' => by
        have := h'.bounds
        obtain h | h | h := h x y (.inr (.inl h'))
        · omega
        · exact h
        · have := h.bounds
          omega
      have h₂ : r = r' := ihr (i := i + l.numNodes + 1) (by omega) fun x y h' => by
        have := h'.bounds
        obtain h | h | h := h x y (.inr (.inr h'))
        · omega
        · have := h.bounds
          omega
        · rwa [← hl] at h
      rw [h₁, h₂]

/-- All edges of `t` but `xy` are edges of `t'`. -/
def Exchange (t t' : BinaryTree Unit) (i x y : ℕ) : Prop :=
  t.numNodes = t'.numNodes ∧ ¬Edge t' i x y ∧
    ∀ u v, Edge t i u v → ¬(u = x ∧ v = y) → Edge t' i u v

theorem Exchange.left {l l' r : BinaryTree Unit} (h : Exchange l l' i x y) (hl : Edge l i x y) :
    Exchange (node () l r) (node () l' r) i x y := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have := hl.bounds
  refine ⟨by simp only [numNodes, h₁], ?_, ?_⟩
  · rintro (h | h | h)
    · omega
    · exact h₂ h
    · have := h.bounds
      omega
  · rintro u v (h | h | h) hne
    · exact .inl (by omega)
    · exact .inr (.inl (h₃ u v h hne))
    · exact .inr (.inr (by rwa [← h₁]))

theorem Exchange.right {l r r' : BinaryTree Unit} (h : Exchange r r' (i + l.numNodes + 1) x y)
    (hr : Edge r (i + l.numNodes + 1) x y) : Exchange (node () l r) (node () l r') i x y := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have := hr.bounds
  refine ⟨by simp only [numNodes, h₁], ?_, ?_⟩
  · rintro (h | h | h)
    · omega
    · have := h.bounds
      omega
    · exact h₂ h
  · rintro u v (h | h | h) hne
    · exact .inl (by omega)
    · exact .inr (.inl h)
    · exact .inr (.inr (h₃ u v h hne))

theorem exchange_root (a b c : BinaryTree Unit) (i : ℕ) :
    Exchange (node () (node () a b) c) (node () a (node () b c)) i i
      (i + (a.numNodes + b.numNodes + 1) + 1) := by
  refine ⟨by simp only [numNodes]; omega, ?_, ?_⟩
  · rintro (h | h | h)
    · simp only [numNodes] at h
      omega
    · have := h.bounds
      omega
    · have := h.bounds
      omega
  · rintro u v (h | (h | h | h) | h) hne
    · simp only [numNodes] at h
      exact .inl (by simp only [numNodes]; omega)
    · omega
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inl h)))
    · refine .inr (.inr (.inr (.inr ?_)))
      simp only [numNodes] at h
      rwa [show i + a.numNodes + 1 + b.numNodes + 1 = i + (a.numNodes + b.numNodes + 1) + 1 by omega]

theorem exchange_root' (a b c : BinaryTree Unit) (i : ℕ) :
    Exchange (node () a (node () b c)) (node () (node () a b) c) i (i + a.numNodes + 1)
      (i + a.numNodes + b.numNodes + c.numNodes + 3) := by
  refine ⟨by simp only [numNodes]; omega, ?_, ?_⟩
  · rintro (h | h | h)
    · omega
    · have := h.bounds
      simp only [numNodes] at this
      omega
    · have := h.bounds
      simp only [numNodes] at this
      omega
  · rintro u v (h | h | h | h | h) hne
    · simp only [numNodes] at h
      exact .inl (by simp only [numNodes]; omega)
    · exact .inr (.inl (.inr (.inl h)))
    · omega
    · exact .inr (.inl (.inr (.inr h)))
    · refine .inr (.inr ?_)
      simp only [numNodes]
      rwa [show i + a.numNodes + 1 + b.numNodes + 1 = i + (a.numNodes + b.numNodes + 1) + 1 by omega]
        at h

theorem IsRightRotation.exchange (h : IsRightRotation t t') (i : ℕ) :
    ∃ x y, Edge t i x y ∧ Exchange t t' i x y := by
  induction h generalizing i with
  | root _ _ a b c => exact ⟨_, _, .inr (.inl (edge_top (node () a b) i)), exchange_root a b c i⟩
  | left _ _ _ ih =>
    obtain ⟨x, y, h, h'⟩ := ih i
    exact ⟨x, y, .inr (.inl h), h'.left h⟩
  | right _ l _ ih =>
    obtain ⟨x, y, h, h'⟩ := ih (i + l.numNodes + 1)
    exact ⟨x, y, .inr (.inr h), h'.right h⟩

theorem IsRotation.left {l l' : BinaryTree Unit} (h : IsRotation l l') (r : BinaryTree Unit) :
    IsRotation (node () l r) (node () l' r) :=
  h.imp (.left () r) (.left () r)

theorem IsRotation.right {r r' : BinaryTree Unit} (l : BinaryTree Unit) (h : IsRotation r r') :
    IsRotation (node () l r) (node () l r') :=
  h.imp (.right () l) (.right () l)

/-- Every diagonal can be removed by a rotation. -/
theorem exists_isRotation (h : Edge t i x y) (hxy : x + 1 < y) (hne : ¬(x = i ∧ y = i + t.numNodes + 1)) :
    ∃ t', IsRotation t t' ∧ Exchange t t' i x y := by
  induction t generalizing i with
  | nil => simp only [Edge] at h; omega
  | node _ l r ihl ihr =>
    simp only [numNodes] at hne
    obtain h | h | h := h
    · omega
    · by_cases hl : x = i ∧ y = i + l.numNodes + 1
      · cases l with
        | nil => simp only [numNodes] at hl; omega
        | node _ a b =>
          obtain ⟨rfl, rfl⟩ := hl
          exact ⟨_, .inl (.root () () a b r), exchange_root a b r x⟩
      · obtain ⟨l', hl', h'⟩ := ihl h hl
        exact ⟨_, hl'.left r, h'.left h⟩
    · by_cases hr : x = i + l.numNodes + 1 ∧ y = i + l.numNodes + 1 + r.numNodes + 1
      · cases r with
        | nil => simp only [numNodes] at hr; omega
        | node _ b c =>
          refine ⟨_, .inr (.root () () l b c), ?_⟩
          have := exchange_root' l b c i
          simp only [numNodes] at hr
          rwa [← hr.1, show i + l.numNodes + b.numNodes + c.numNodes + 3 = y by omega] at this
      · obtain ⟨r', hr', h'⟩ := ihr h hr
        exact ⟨_, hr'.right l, h'.right h⟩

/-- The triangulation of a tree in which one diagonal has been exchanged is a flip. -/
theorem Exchange.ofTree_eq (h : Exchange t t' 0 d.1.1 d.1.2) :
    ofTree t' ht' = flip (ofTree t ht) d := by
  refine eq_flip (fun e he => ?_) fun hd => h.2.1 (mem_ofTree.1 hd)
  rw [Finset.mem_erase, mem_ofTree] at he
  exact mem_ofTree.2 (h.2.2 _ _ he.2 fun h => he.1 (diag_ext h.1 h.2))

theorem IsRightRotation.isFlip (h : IsRightRotation t t') : IsFlip (ofTree t ht) (ofTree t' ht') := by
  obtain ⟨x, y, hxy, h⟩ := h.exchange 0
  have k := hxy.bounds
  have h₁ : y ≠ x + 1 := by
    rintro rfl
    exact h.2.1 (edge_side k.1 (by omega))
  have h₂ : x = 0 → y < n + 2 := by
    rintro rfl
    refine lt_of_le_of_ne (by omega) fun hy => h.2.1 ?_
    have := edge_top t' 0
    rwa [show 0 + t'.numNodes + 1 = y by omega] at this
  exact ⟨⟨(⟨x, by omega⟩, ⟨y, by omega⟩), by dsimp only; omega, h₂⟩, mem_ofTree.2 hxy, (h.ofTree_eq).symm⟩

/-- Rotations of binary trees are flips of triangulations. -/
theorem isRotation_iff : IsRotation t t' ↔ IsFlip (ofTree t ht) (ofTree t' ht') := by
  constructor
  · rintro (h | h)
    exacts [h.isFlip, h.isFlip.symm]
  · rintro ⟨d, hd, h⟩
    have hd' := d.2
    obtain ⟨t'', h', h''⟩ := exists_isRotation (mem_ofTree.1 hd) (by omega) (by omega)
    have := h''.ofTree_eq (ht := ht) (ht' := h''.1 ▸ ht)
    suffices t'' = t' by rwa [← this]
    refine eq_of_edge (i := 0) (by rw [← h''.1, ht, ht']) fun x y hxy => ?_
    rw [← joined_ofTree (ht := ht'), ← h, ← this]
    exact joined_ofTree.2 hxy

end Published2.PolygonFlip
