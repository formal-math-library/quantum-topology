/-
Elementary moves of polygonal strands extended by vertical rays.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Triangle
import Canon.Lemmas.LinkHomotopy.Move

/-!
# Extended strands and their moves

A strand of a configuration, extended by the vertical rays below its start and above its end, is a
closed subset of space; the extended straight configuration is a family of vertical lines.
Inserting a pool vertex into a polygonal strand in general position, or deleting one, is an
elementary move of the extended strands along the triangle.

## Main definitions and results

* `LinkHomotopy.Config.extended`: the extended strands.
* `LinkHomotopy.exists_isMove_insert`, `LinkHomotopy.exists_isMove_delete`: the two moves.
-/

open Set DiscStringLink
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

/-! ### Segments between points in general position -/

/-- An edge with another pair of ends meets a given segment at most at common ends. -/
theorem segment_inter_subset {P : Finset (ℂ × ℝ)} (hP : IsGeneric P) (h4 : 4 ≤ P.card)
    {u w s t : ℂ × ℝ} (hu : u ∈ P) (hw : w ∈ P) (hs : s ∈ P) (ht : t ∈ P) (huw : u ≠ w)
    (hst : s ≠ t) (hne : ({u, w} : Finset (ℂ × ℝ)) ≠ {s, t}) :
    segment ℝ u w ∩ segment ℝ s t ⊆ ({u, w} : Set (ℂ × ℝ)) ∩ {s, t} := by
  classical
  -- two sides of a triangle meet in their common end
  have side : ∀ {c e f : ℂ × ℝ}, c ∈ P → e ∈ P → f ∈ P → c ≠ e → c ≠ f → e ≠ f →
      segment ℝ c e ∩ segment ℝ c f ⊆ {c} := by
    intro c e f hc he hf hce hcf hef
    obtain ⟨d, hd, hdn⟩ : ∃ d ∈ P, d ∉ ({c, e, f} : Finset (ℂ × ℝ)) := by
      by_contra hn
      push Not at hn
      have := (Finset.card_le_card hn).trans Finset.card_le_three
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdn
    exact (side_inter (hP c hc e he f hf d hd hce hcf (Ne.symm hdn.1) hef (Ne.symm hdn.2.1)
      (Ne.symm hdn.2.2))).1
  rintro x ⟨hx, hx'⟩
  by_cases hus : u = s
  · subst hus
    have hwt : w ≠ t := fun e => hne (by rw [e])
    obtain rfl : x = u := side hu hw ht huw hst hwt ⟨hx, hx'⟩
    simp
  by_cases hut : u = t
  · subst hut
    have hws : w ≠ s := fun e => hne (by rw [e, Finset.pair_comm])
    rw [segment_symm ℝ s u] at hx'
    obtain rfl : x = u := side hu hw hs huw hus hws ⟨hx, hx'⟩
    simp
  by_cases hws : w = s
  · subst hws
    rw [segment_symm ℝ u w] at hx
    obtain rfl : x = w := side hw hu ht huw.symm hst hut ⟨hx, hx'⟩
    simp
  by_cases hwt : w = t
  · subst hwt
    rw [segment_symm ℝ u w] at hx
    rw [segment_symm ℝ s w] at hx'
    obtain rfl : x = w := side hw hu hs huw.symm hst.symm hus ⟨hx, hx'⟩
    simp
  · exact absurd hx' (Set.disjoint_left.1
      (segment_disjoint_of_vol (hP u hu w hw s hs t ht huw hus hut hws hwt hst)) hx)

/-! ### The edges of a polygon on either side of a vertex -/

/-- The union of the edges of a polygon. -/
def polySet : ℂ × ℝ → List (ℂ × ℝ) → ℂ × ℝ → Set (ℂ × ℝ)
  | a, [], b => segment ℝ a b
  | a, v :: l, b => segment ℝ a v ∪ polySet v l b

/-- The image of a polygon is the union of its edges. -/
theorem range_poly : ∀ (a : ℂ × ℝ) (l : List (ℂ × ℝ)) (b : ℂ × ℝ),
    range (poly a l b) = polySet a l b
  | a, [], b => Path.range_segment a b
  | a, v :: l, b => by rw [poly, Path.trans_range, Path.range_segment, range_poly, polySet]

/-- The edges among the first vertices of a polygon. -/
def preSet : ℂ × ℝ → List (ℂ × ℝ) → Set (ℂ × ℝ)
  | _, [] => ∅
  | a, c :: l => segment ℝ a c ∪ preSet c l

/-- The edges among the last vertices of a polygon. -/
def postSet : List (ℂ × ℝ) → ℂ × ℝ → Set (ℂ × ℝ)
  | [], _ => ∅
  | c :: l, b => polySet c l b

/-- A union of edges is closed. -/
theorem isClosed_polySet : ∀ (a : ℂ × ℝ) (l : List (ℂ × ℝ)) (b : ℂ × ℝ),
    IsClosed (polySet a l b) := fun a l b => by
  rw [← range_poly]
  exact (isCompact_range (poly a l b).continuous).isClosed

/-- The edges among the first vertices form a closed set. -/
theorem isClosed_preSet : ∀ (a : ℂ × ℝ) (l : List (ℂ × ℝ)), IsClosed (preSet a l)
  | _, [] => isClosed_empty
  | a, c :: l => (isClosed_polySet a [] c).union (isClosed_preSet c l)

/-- The edges among the last vertices form a closed set. -/
theorem isClosed_postSet : ∀ (l : List (ℂ × ℝ)) (b : ℂ × ℝ), IsClosed (postSet l b)
  | [], _ => isClosed_empty
  | c :: l, b => isClosed_polySet c l b

/-- A polygon without a given vertex, split at the place of the vertex. -/
theorem polySet_split : ∀ {a : ℂ × ℝ} {l₁ l₂ : List (ℂ × ℝ)} {b x y : ℂ × ℝ},
    x = (a :: l₁).getLast (List.cons_ne_nil _ _) → y = (l₂ ++ [b]).head (by simp) →
    polySet a (l₁ ++ l₂) b = preSet a l₁ ∪ segment ℝ x y ∪ postSet l₂ b
  | a, [], [], b, x, y, hx, hy => by
    obtain rfl : x = a := hx
    obtain rfl : y = b := hy
    simp [polySet, preSet, postSet]
  | a, [], c :: l, b, x, y, hx, hy => by
    obtain rfl : x = a := hx
    obtain rfl : y = c := hy
    simp [polySet, preSet, postSet]
  | a, c :: l₁, l₂, b, x, y, hx, hy => by
    rw [List.cons_append, polySet, preSet,
      polySet_split (a := c) (x := x) (by rw [hx, List.getLast_cons_cons]) hy]
    simp only [union_assoc]

/-- A polygon with a given vertex, split at the vertex. -/
theorem polySet_split_insert : ∀ {a : ℂ × ℝ} {l₁ : List (ℂ × ℝ)} {v : ℂ × ℝ}
    {l₂ : List (ℂ × ℝ)} {b x y : ℂ × ℝ},
    x = (a :: l₁).getLast (List.cons_ne_nil _ _) → y = (l₂ ++ [b]).head (by simp) →
    polySet a (l₁ ++ v :: l₂) b =
      preSet a l₁ ∪ (segment ℝ x v ∪ segment ℝ v y) ∪ postSet l₂ b
  | a, [], v, [], b, x, y, hx, hy => by
    obtain rfl : x = a := hx
    obtain rfl : y = b := hy
    simp [polySet, preSet, postSet]
  | a, [], v, c :: l, b, x, y, hx, hy => by
    obtain rfl : x = a := hx
    obtain rfl : y = c := hy
    simp [polySet, preSet, postSet, union_assoc]
  | a, c :: l₁, v, l₂, b, x, y, hx, hy => by
    rw [List.cons_append, polySet, preSet,
      polySet_split_insert (a := c) (x := x) (by rw [hx, List.getLast_cons_cons]) hy]
    simp only [union_assoc]

/-- An edge among the first vertices joins two of them. -/
theorem exists_of_mem_preSet : ∀ {a : ℂ × ℝ} {l : List (ℂ × ℝ)} {z : ℂ × ℝ},
    (a :: l).Nodup → z ∈ preSet a l →
    ∃ u w, u ∈ a :: l ∧ w ∈ a :: l ∧ u ≠ w ∧ z ∈ segment ℝ u w
  | a, [], z, _, h => h.elim
  | a, c :: l, z, hn, h => by
    rcases h with h | h
    · exact ⟨a, c, by simp, by simp, fun e => (List.nodup_cons.1 hn).1 (by simp [e]), h⟩
    · obtain ⟨u, w, hu, hw, huw, hz⟩ := exists_of_mem_preSet (List.nodup_cons.1 hn).2 h
      exact ⟨u, w, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw, huw, hz⟩

/-- An edge of a polygon joins two of its vertices. -/
theorem exists_of_mem_polySet : ∀ {a : ℂ × ℝ} {l : List (ℂ × ℝ)} {b z : ℂ × ℝ},
    (a :: (l ++ [b])).Nodup → z ∈ polySet a l b →
    ∃ u w, u ∈ a :: (l ++ [b]) ∧ w ∈ a :: (l ++ [b]) ∧ u ≠ w ∧ z ∈ segment ℝ u w
  | a, [], b, z, hn, h => ⟨a, b, by simp, by simp, by simpa using hn, h⟩
  | a, c :: l, b, z, hn, h => by
    rcases h with h | h
    · exact ⟨a, c, by simp, by simp, fun e => (List.nodup_cons.1 hn).1 (by simp [e]), h⟩
    · obtain ⟨u, w, hu, hw, huw, hz⟩ := exists_of_mem_polySet (List.nodup_cons.1 hn).2 h
      exact ⟨u, w, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw, huw, hz⟩

/-- An edge among the last vertices joins two of them. -/
theorem exists_of_mem_postSet {l : List (ℂ × ℝ)} {b z : ℂ × ℝ} (hn : (l ++ [b]).Nodup)
    (h : z ∈ postSet l b) : ∃ u w, u ∈ l ++ [b] ∧ w ∈ l ++ [b] ∧ u ≠ w ∧ z ∈ segment ℝ u w := by
  cases l with
  | nil => exact h.elim
  | cons c l => exact exists_of_mem_polySet hn h

/-- The open cylinder with one point of the closed cylinder is convex. -/
theorem convex_insert_inner {x : ℂ × ℝ} (hx : x ∈ cylinder) :
    Convex ℝ (insert x innerCylinder) := by
  rintro u hu w hw s t hs ht hst
  rcases hu with rfl | hu <;> rcases hw with rfl | hw
  · exact Or.inl (by rw [← add_smul, hst, one_smul])
  · rcases ht.eq_or_lt with rfl | ht'
    · exact Or.inl (by rw [show s = 1 by linarith]; simp)
    · exact Or.inr (by rw [add_comm]; exact combo_mem_innerCylinder hw hx ht' hs (by linarith))
  · rcases hs.eq_or_lt with rfl | hs'
    · exact Or.inl (by rw [show t = 1 by linarith]; simp)
    · exact Or.inr (combo_mem_innerCylinder hu hx hs' ht hst)
  · exact Or.inr (convex_innerCylinder hu hw hs ht hst)

/-! ### Extended strands -/

/-- The vertical rays below `(z, 0)` and above `(z, 1)`. -/
def rays (z : ℂ) : Set (ℂ × ℝ) :=
  {x | x.1 = z ∧ (x.2 ≤ 0 ∨ 1 ≤ x.2)}

/-- The rays form a closed set. -/
theorem isClosed_rays (z : ℂ) : IsClosed (rays z) :=
  (isClosed_eq continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_snd))

/-- The rays miss the open cylinder. -/
theorem disjoint_rays_inner (z : ℂ) : Disjoint (rays z) innerCylinder :=
  Set.disjoint_left.2 fun _ ⟨_, h⟩ ⟨_, h', h''⟩ => by rcases h with h | h <;> linarith

/-- A point of the cylinder on the rays is one of their two ends. -/
theorem rays_inter_cylinder (z : ℂ) :
    rays z ∩ cylinder ⊆ {((z, 0) : ℂ × ℝ), ((z, 1) : ℂ × ℝ)} := by
  rintro x ⟨⟨h1, h⟩, -, h2, h3⟩
  rcases h with h | h
  · exact Or.inl (Prod.ext h1 (le_antisymm h h2))
  · exact Or.inr (Prod.ext h1 (le_antisymm h3 h))

variable {n : ℕ} {p : Fin n → ℂ}

/-- The strands of a configuration extended by vertical rays. -/
def Config.extended (c : Config p) (j : Fin n) : Set (ℂ × ℝ) :=
  range (c.path j) ∪ rays (p j)

/-- The extended strands are closed. -/
theorem Config.isClosed_extended (c : Config p) (j : Fin n) : IsClosed (c.extended j) :=
  (isCompact_range (c.path j).continuous).isClosed.union (isClosed_rays _)

/-- The data of a vertex move of the `i`-th strand with the other strands off the triangle. -/
structure VertexMove (c : Config p) (i : Fin n) (P : Finset (ℂ × ℝ)) (l₁ : List (ℂ × ℝ))
    (v : ℂ × ℝ) (l₂ : List (ℂ × ℝ)) (x y : ℂ × ℝ) : Prop where
  generic : IsGeneric P
  four_le : 4 ≤ P.card
  last : x = (((p i, 0) : ℂ × ℝ) :: l₁).getLast (List.cons_ne_nil _ _)
  head : y = (l₂ ++ [((p i, 1) : ℂ × ℝ)]).head (by simp)
  mem_pool : ∀ u ∈ ((p i, 0) : ℂ × ℝ) :: (l₁ ++ v :: l₂ ++ [((p i, 1) : ℂ × ℝ)]), u ∈ P
  nodup : (((p i, 0) : ℂ × ℝ) :: (l₁ ++ v :: l₂ ++ [((p i, 1) : ℂ × ℝ)])).Nodup
  inner : ∀ u ∈ l₁ ++ v :: l₂, u ∈ innerCylinder
  mem_ball : p i ∈ Metric.ball (0 : ℂ) 1
  far : ∀ j, j ≠ i → Disjoint (range (c.path j)) (convexHull ℝ {x, v, y})

namespace VertexMove

variable {c : Config p} {i : Fin n} {P : Finset (ℂ × ℝ)} {l₁ l₂ : List (ℂ × ℝ)} {v x y : ℂ × ℝ}

/-- The triangle and the rest of the strand. -/
theorem geometry (D : VertexMove c i P l₁ v l₂ x y) :
    ∃ (R : Set (ℂ × ℝ)) (d : ℂ × ℝ), IsClosed R ∧ vol x v y d ≠ 0 ∧ x ≠ y ∧
      range (poly ((p i, 0) : ℂ × ℝ) (l₁ ++ v :: l₂) (p i, 1)) ∪ rays (p i) =
        R ∪ (segment ℝ x v ∪ segment ℝ v y) ∧
      range (poly ((p i, 0) : ℂ × ℝ) (l₁ ++ l₂) (p i, 1)) ∪ rays (p i) = R ∪ segment ℝ x y ∧
      Disjoint R (openSegment ℝ x y) ∧ Disjoint R (segment ℝ x v \ {x}) ∧
      Disjoint R (segment ℝ v y \ {y}) ∧
      ∀ j, j ≠ i → Disjoint (c.extended j) (convexHull ℝ {x, v, y}) := by
  classical
  set A : ℂ × ℝ := (p i, 0)
  set B : ℂ × ℝ := (p i, 1)
  have hcylA : A ∈ cylinder := by simpa [A] using c.mem i 0
  have hcylB : B ∈ cylinder := by simpa [B] using c.mem i 1
  have hn : ((A :: l₁) ++ v :: (l₂ ++ [B])).Nodup := by
    have h := D.nodup
    rwa [show A :: (l₁ ++ v :: l₂ ++ [B]) = (A :: l₁) ++ v :: (l₂ ++ [B]) by simp] at h
  obtain ⟨hn1, hn2, hd⟩ := List.nodup_append.1 hn
  obtain ⟨hvl₂, hn2'⟩ := List.nodup_cons.1 hn2
  have hxm : x ∈ A :: l₁ := D.last ▸ List.getLast_mem _
  have hym : y ∈ l₂ ++ [B] := D.head ▸ List.head_mem _
  have hmemP : ∀ u, u ∈ A :: l₁ ∨ u = v ∨ u ∈ l₂ ++ [B] → u ∈ P := by
    intro u hu
    refine D.mem_pool u ?_
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu ⊢
    tauto
  have hxv : x ≠ v := hd x hxm v (by simp)
  have hxy : x ≠ y := hd x hxm y (List.mem_cons_of_mem _ hym)
  have hvy : v ≠ y := fun e => hvl₂ (e ▸ hym)
  have hxP := hmemP x (Or.inl hxm)
  have hvP := hmemP v (Or.inr (Or.inl rfl))
  have hyP := hmemP y (Or.inr (Or.inr hym))
  have hxyv : v ∈ innerCylinder ∧ (x ∈ innerCylinder ∨ y ∈ innerCylinder ∨ x = A ∧ y = B) ∧
      x ∈ cylinder ∧ y ∈ cylinder := by
    have hcyl : ∀ u, u ∈ A :: l₁ ∨ u ∈ l₂ ++ [B] → u ∈ cylinder := by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rintro u ((rfl | h) | (h | rfl))
      exacts [hcylA, innerCylinder_subset (D.inner u (by simp [h])),
        innerCylinder_subset (D.inner u (by simp [h])), hcylB]
    refine ⟨D.inner v (by simp), ?_, hcyl x (Or.inl hxm), hcyl y (Or.inr hym)⟩
    rcases eq_or_ne l₂ [] with rfl | h
    · rcases eq_or_ne l₁ [] with rfl | h
      · exact Or.inr (Or.inr ⟨D.last, D.head⟩)
      · refine Or.inl (D.inner x ?_)
        rw [D.last, List.getLast_cons h]
        simp [List.getLast_mem h]
    · refine Or.inr (Or.inl (D.inner y ?_))
      rw [D.head, List.head_append_of_ne_nil h]
      simp [List.head_mem h]
  obtain ⟨hvI, hxyI, hxC, hyC⟩ := hxyv
  obtain ⟨d, hdP, hdn⟩ : ∃ d ∈ P, d ∉ ({x, v, y} : Finset (ℂ × ℝ)) := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_le_three
    have := D.four_le
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdn
  -- the rest of the strand meets the three sides at most at `x` and `y`
  set R := preSet A l₁ ∪ postSet l₂ B ∪ rays (p i)
  have hmeet : ∀ {s t : ℂ × ℝ}, s ∈ P → t ∈ P → s ≠ t →
      (∀ u w, ((u ∈ A :: l₁ ∧ w ∈ A :: l₁) ∨ (u ∈ l₂ ++ [B] ∧ w ∈ l₂ ++ [B])) →
        ({u, w} : Finset (ℂ × ℝ)) ≠ {s, t}) →
      s ∈ ({x, v, y} : Set (ℂ × ℝ)) → t ∈ ({x, v, y} : Set (ℂ × ℝ)) →
      segment ℝ s t ⊆ insert x innerCylinder ∪ insert y innerCylinder →
      ∀ z ∈ R, z ∈ segment ℝ s t → z = x ∨ z = y := by
    intro s t hs ht hst hne hs' ht' hin z hz hzs
    have key : ∀ u w, ((u ∈ A :: l₁ ∧ w ∈ A :: l₁) ∨ (u ∈ l₂ ++ [B] ∧ w ∈ l₂ ++ [B])) → u ≠ w →
        z ∈ segment ℝ u w → z = x ∨ z = y := by
      intro u w hm huw hzu
      have hm' : ∀ {r}, r ∈ A :: l₁ ∨ r ∈ l₂ ++ [B] → r ∈ P := fun hr =>
        hmemP _ (hr.imp_right Or.inr)
      have huP : u ∈ P := hm' (hm.imp And.left And.left)
      have hwP : w ∈ P := hm' (hm.imp And.right And.right)
      obtain ⟨h1, h2⟩ := segment_inter_subset D.generic D.four_le huP hwP hs ht huw hst
        (hne u w hm) ⟨hzu, hzs⟩
      have hzv : z ≠ v := by
        rcases h1 with rfl | rfl <;> rcases hm with ⟨hu, hw⟩ | ⟨hu, hw⟩
        exacts [hd _ hu v (by simp), fun e => hvl₂ (e ▸ hu), hd _ hw v (by simp),
          fun e => hvl₂ (e ▸ hw)]
      have hz3 : z = x ∨ z = v ∨ z = y := by
        rcases h2 with rfl | rfl
        exacts [hs', ht']
      rcases hz3 with h | h | h
      exacts [Or.inl h, absurd h hzv, Or.inr h]
    rcases hz with (hz | hz) | hz
    · obtain ⟨u, w, hu, hw, huw, hzu⟩ := exists_of_mem_preSet hn1 hz
      exact key u w (Or.inl ⟨hu, hw⟩) huw hzu
    · obtain ⟨u, w, hu, hw, huw, hzu⟩ := exists_of_mem_postSet hn2' hz
      exact key u w (Or.inr ⟨hu, hw⟩) huw hzu
    · rcases hin hzs with (h | h) | (h | h)
      exacts [Or.inl h, absurd h (Set.disjoint_left.1 (disjoint_rays_inner _) hz), Or.inr h,
        absurd h (Set.disjoint_left.1 (disjoint_rays_inner _) hz)]
  have hpre : ∀ w ∈ A :: l₁, w ≠ v ∧ w ≠ y := fun w hw =>
    ⟨hd w hw v (by simp), hd w hw y (List.mem_cons_of_mem _ hym)⟩
  have hpost : ∀ w ∈ l₂ ++ [B], w ≠ x ∧ w ≠ v := fun w hw =>
    ⟨(hd x hxm w (List.mem_cons_of_mem _ hw)).symm, fun e => hvl₂ (e ▸ hw)⟩
  have hmemset : ∀ {u w s t : ℂ × ℝ}, ({u, w} : Finset (ℂ × ℝ)) = {s, t} →
      (s = u ∨ s = w) ∧ (t = u ∨ t = w) := by
    intro u w s t e
    constructor
    · have : s ∈ ({u, w} : Finset (ℂ × ℝ)) := e ▸ by simp
      simpa using this
    · have : t ∈ ({u, w} : Finset (ℂ × ℝ)) := e ▸ by simp
      simpa using this
  have hxi : segment ℝ x v ⊆ insert x innerCylinder :=
    (convex_insert_inner hxC).segment_subset (Or.inl rfl) (Or.inr hvI)
  have hyi : segment ℝ v y ⊆ insert y innerCylinder :=
    (convex_insert_inner hyC).segment_subset (Or.inr hvI) (Or.inl rfl)
  have hxyi : segment ℝ x y ⊆ insert x innerCylinder ∪ insert y innerCylinder := by
    rcases hxyI with h | h | ⟨rfl, rfl⟩
    · exact ((convex_insert_inner hyC).segment_subset (Or.inr h) (Or.inl rfl)).trans
        subset_union_right
    · exact ((convex_insert_inner hxC).segment_subset (Or.inl rfl) (Or.inr h)).trans
        subset_union_left
    · rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      rcases hs.eq_or_lt with rfl | hs'
      · exact Or.inr (Or.inl (by rw [show t = 1 by linarith]; simp))
      rcases ht.eq_or_lt with rfl | ht'
      · exact Or.inl (Or.inl (by rw [show s = 1 by linarith]; simp))
      refine Or.inl (Or.inr ⟨?_, by simp [A, B]; linarith, by simp [A, B]; linarith⟩)
      simpa [A, B, ← add_smul, ← add_mul, ← Complex.ofReal_add, hst] using D.mem_ball
  have hI := D.generic x hxP v hvP y hyP d hdP hxv hxy (Ne.symm hdn.1) hvy (Ne.symm hdn.2.1)
    (Ne.symm hdn.2.2)
  have hneXY : ∀ u w, ((u ∈ A :: l₁ ∧ w ∈ A :: l₁) ∨ (u ∈ l₂ ++ [B] ∧ w ∈ l₂ ++ [B])) →
      ({u, w} : Finset (ℂ × ℝ)) ≠ {x, y} := by
    intro u w hm e
    obtain ⟨e1, e2⟩ := hmemset e
    rcases hm with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rcases e2 with rfl | rfl
      exacts [(hpre _ hu).2 rfl, (hpre _ hw).2 rfl]
    · rcases e1 with rfl | rfl
      exacts [(hpost _ hu).1 rfl, (hpost _ hw).1 rfl]
  have hneXV : ∀ u w, ((u ∈ A :: l₁ ∧ w ∈ A :: l₁) ∨ (u ∈ l₂ ++ [B] ∧ w ∈ l₂ ++ [B])) →
      ({u, w} : Finset (ℂ × ℝ)) ≠ {x, v} := by
    intro u w hm e
    obtain ⟨e1, e2⟩ := hmemset e
    rcases hm with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rcases e2 with rfl | rfl
      exacts [(hpre _ hu).1 rfl, (hpre _ hw).1 rfl]
    · rcases e1 with rfl | rfl
      exacts [(hpost _ hu).1 rfl, (hpost _ hw).1 rfl]
  have hneVY : ∀ u w, ((u ∈ A :: l₁ ∧ w ∈ A :: l₁) ∨ (u ∈ l₂ ++ [B] ∧ w ∈ l₂ ++ [B])) →
      ({u, w} : Finset (ℂ × ℝ)) ≠ {v, y} := by
    intro u w hm e
    obtain ⟨e1, e2⟩ := hmemset e
    rcases hm with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · rcases e1 with rfl | rfl
      exacts [(hpre _ hu).1 rfl, (hpre _ hw).1 rfl]
    · rcases e1 with rfl | rfl
      exacts [(hpost _ hu).2 rfl, (hpost _ hw).2 rfl]
  refine ⟨R, d, ((isClosed_preSet _ _).union (isClosed_postSet _ _)).union (isClosed_rays _),
    hI, hxy, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [range_poly, polySet_split_insert D.last D.head]
    ext z
    simp only [R, mem_union]
    tauto
  · rw [range_poly, polySet_split D.last D.head]
    ext z
    simp only [R, mem_union]
    tauto
  · rw [← segment_sdiff hxy]
    exact Set.disjoint_left.2 fun z hz ⟨hzs, hn⟩ =>
      hn (hmeet hxP hyP hxy hneXY (by simp) (by simp) hxyi z hz hzs)
  · refine Set.disjoint_left.2 fun z hz ⟨hzs, hn⟩ => hn ?_
    rcases hmeet hxP hvP hxv hneXV (by simp) (by simp) (hxi.trans subset_union_left) z hz hzs with
      h | rfl
    exacts [h, (side_inter hI).1 ⟨hzs, right_mem_segment ℝ x z⟩]
  · refine Set.disjoint_left.2 fun z hz ⟨hzs, hn⟩ => hn ?_
    rcases hmeet hvP hyP hvy hneVY (by simp) (by simp) (hyi.trans subset_union_right) z hz hzs with
      rfl | h
    exacts [(side_inter hI).2 ⟨hzs, left_mem_segment ℝ z y⟩, h]
  · refine Disjoint.union_left (D.far j hj) (Set.disjoint_left.2 fun z hz hzh => ?_)
    have hh : convexHull ℝ ({x, v, y} : Set (ℂ × ℝ)) ⊆ cylinder :=
      convexHull_min (by simp [insert_subset_iff, hxC, hyC, innerCylinder_subset hvI])
        convex_cylinder
    have hzr := rays_inter_cylinder _ ⟨hz, hh hzh⟩
    have hzj : z ∈ range (c.path j) := by
      rcases hzr with rfl | rfl
      exacts [⟨0, (c.path j).source⟩, ⟨1, (c.path j).target⟩]
    exact Set.disjoint_left.1 (D.far j hj) hzj hzh

end VertexMove

/-- **Inserting a pool vertex is a move of the extended strands.** -/
theorem exists_isMove_insert {c c' : Config p} {i : Fin n} {P : Finset (ℂ × ℝ)}
    {l₁ l₂ : List (ℂ × ℝ)} {v x y : ℂ × ℝ} (D : VertexMove c i P l₁ v l₂ x y)
    (hc : c.path i = poly _ (l₁ ++ l₂) _) (hc' : c'.path i = poly _ (l₁ ++ v :: l₂) _)
    (heq : ∀ j, j ≠ i → c'.path j = c.path j) :
    ∃ S : Sweep (ℂ × ℝ), S.tile = convexHull ℝ {x, v, y} ∧
      IsMove S i c.extended c'.extended := by
  obtain ⟨R, d, hR, hvol, hxy, h1, h2, h3, -, -, hfar⟩ := D.geometry
  obtain ⟨S, htile, hrim⟩ := exists_sweep_triangle hvol
  refine ⟨S, htile, isMove_insert hrim hvol hR (fun j _ => c.isClosed_extended j) ?_ ?_
    (fun j hj => by rw [Config.extended, heq j hj]; rfl) (fun j hj => htile ▸ hfar j hj) h3 hxy⟩
  · rw [Config.extended, hc, h2]
  · rw [Config.extended, hc', h1]

/-- **Deleting a pool vertex is a move of the extended strands.** -/
theorem exists_isMove_delete {c c' : Config p} {i : Fin n} {P : Finset (ℂ × ℝ)}
    {l₁ l₂ : List (ℂ × ℝ)} {v x y : ℂ × ℝ} (D : VertexMove c i P l₁ v l₂ x y)
    (hc : c.path i = poly _ (l₁ ++ v :: l₂) _) (hc' : c'.path i = poly _ (l₁ ++ l₂) _)
    (heq : ∀ j, j ≠ i → c'.path j = c.path j) :
    ∃ S : Sweep (ℂ × ℝ), S.tile = convexHull ℝ {x, v, y} ∧
      IsMove S i c.extended c'.extended := by
  obtain ⟨R, d, hR, hvol, -, h1, h2, -, h4, h5, hfar⟩ := D.geometry
  obtain ⟨S, htile, hrim⟩ := exists_sweep_triangle hvol
  refine ⟨S, htile, isMove_delete hrim hvol hR (fun j _ => c.isClosed_extended j) ?_ ?_
    (fun j hj => by rw [Config.extended, heq j hj]; rfl) (fun j hj => htile ▸ hfar j hj) h4 h5⟩
  · rw [Config.extended, hc, h1]
  · rw [Config.extended, hc', h2]

end LinkHomotopy

end
