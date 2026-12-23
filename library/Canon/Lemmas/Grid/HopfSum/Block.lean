/-
Lemmas only: exactness for a grid with a meridian around one mark, from two of the states' types.
-/
import Canon.Lemmas.Grid.HopfSum.RowUnit
import Canon.Lemmas.Grid.Skein.SwitchRect
import Canon.Lemmas.Grid.SpinSign

/-!
# Three lines in each direction around a mark

Let `c₀, c₁, c₂` be consecutive columns and `r₀, r₁, r₂` consecutive rows, with marks on the four
corner cells of their block and on a set `O` of cells that contains the central one and misses the
rows `r₀` and `r₂`.  A state is classified by its points among the four lattice points inside the
block.  If on a set of states closed under the rectangles avoiding `O` the complex with all nine
cells marked is exact on the states through either diagonal pair of these points, then the complex
of the marks is exact on the whole set (`Grid.isExactWithin_of_block`): the other types follow
across a free row at one of the points, and the types are ordered by the rectangles between them.
-/

open Finsupp

namespace Grid

variable {N : ℕ} {k : Type*} [CommRing k]

/-- A larger set of cells keeps a closed set of states closed. -/
theorem IsClosedUnder.mono {Q Q' : Set (Fin N × Fin N)} {C : Set (Equiv.Perm (Fin N))}
    (h : IsClosedUnder Q C) (hQ : Q ⊆ Q') : IsClosedUnder Q' C :=
  fun r hr => h r fun p hp => hr p (hQ hp)

/-- The intersection of two closed sets of states is closed. -/
theorem IsClosedUnder.inter {Q : Set (Fin N × Fin N)} {C C' : Set (Equiv.Perm (Fin N))}
    (h : IsClosedUnder Q C) (h' : IsClosedUnder Q C') : IsClosedUnder Q (C ∩ C') :=
  fun r hr => and_congr (h r hr) (h' r hr)

/-- The complement of a closed set of states is closed. -/
theorem IsClosedUnder.compl {Q : Set (Fin N × Fin N)} {C : Set (Equiv.Perm (Fin N))}
    (h : IsClosedUnder Q C) : IsClosedUnder Q Cᶜ :=
  fun r hr => not_congr (h r hr)

/-- The circle before a circle, from the values. -/
theorem predCircle_eq_of_val {i₀ i : Fin N} (h : (i : ℕ) = i₀ + 1) : predCircle i = i₀ := by
  rw [predCircle, Equiv.symm_apply_eq]
  have := coe_finRotate_eq i₀
  have := i.isLt
  refine Fin.ext ?_
  split_ifs at * <;> omega

/-- With all four cells at a point marked, passing through it is a closed condition. -/
theorem isClosedUnder_through {Q : Set (Fin N × Fin N)} {i₀ i j₀ j : Fin N}
    (hi : (i : ℕ) = i₀ + 1) (hj : (j : ℕ) = j₀ + 1) (hc : crossCells i₀ i j₀ j ⊆ Q)
    (hs : straightCells i₀ i j₀ j ⊆ Q) : IsClosedUnder Q {x | x i = j} := by
  intro r hr
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra h'
  · exact (r.avoids_cross_of_leaves hi hj h h').2 fun p hp => hr p (hs hp)
  · exact (r.avoids_straight_of_arrives hi hj h' h).2 fun p hp => hr p (hc hp)

/-- A rectangle that keeps its status at a point does not see which diagonal pair is marked. -/
theorem avoids_iff_avoids_union {Q : Set (Fin N × Fin N)} {i₀ i j₀ j : Fin N}
    (hi : (i : ℕ) = i₀ + 1) (hj : (j : ℕ) = j₀ + 1)
    (hpair : straightCells i₀ i j₀ j ⊆ Q ∨ crossCells i₀ i j₀ j ⊆ Q) {r : EmptyRectB N}
    (h : r.src i = j ↔ r.tgt i = j) :
    r.rect.Avoids Q ↔
      r.rect.Avoids (Q ∪ (straightCells i₀ i j₀ j ∪ crossCells i₀ i j₀ j)) := by
  rw [RectB.avoids_union, RectB.avoids_union, r.avoids_cross_iff_straight hi hj h, and_self]
  refine ⟨fun hQ => ⟨hQ, ?_⟩, fun hQ => hQ.1⟩
  rcases hpair with hp | hp
  · exact fun p hp' => hQ p (hp hp')
  · exact (r.avoids_cross_iff_straight hi hj h).1 fun p hp' => hQ p (hp hp')

/-- Consecutive columns `c₀, c₁, c₂` and rows `r₀, r₁, r₂`, marks `O` that contain the central
cell of their block and miss the rows `r₀` and `r₂`, and the set `M` of these marks and the nine
cells of the block. -/
structure IsMarkedBlock (c₀ c₁ c₂ r₀ r₁ r₂ : Fin N) (O M : Set (Fin N × Fin N)) : Prop where
  hc₁ : (c₁ : ℕ) = c₀ + 1
  hc₂ : (c₂ : ℕ) = c₁ + 1
  hr₁ : (r₁ : ℕ) = r₀ + 1
  hr₂ : (r₂ : ℕ) = r₁ + 1
  hOrow : ∀ p ∈ O, p.2 ≠ r₀ ∧ p.2 ≠ r₂
  hM : M = O ∪ ({c₀, c₁, c₂} : Set (Fin N)) ×ˢ ({r₀, r₁, r₂} : Set (Fin N))

namespace IsMarkedBlock

variable {c₀ c₁ c₂ r₀ r₁ r₂ : Fin N} {O M : Set (Fin N × Fin N)}
  {T : SignAssignment N} {C : Set (Equiv.Perm (Fin N))}

/-- The nine cells are marked. -/
theorem mem_block (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) {a b : Fin N}
    (ha : a ∈ ({c₀, c₁, c₂} : Set (Fin N))) (hb : b ∈ ({r₀, r₁, r₂} : Set (Fin N))) :
    (a, b) ∈ M :=
  h.hM ▸ Set.mem_union_right _ ⟨ha, hb⟩

/-- The grid is wide enough. -/
theorem two_le (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) : 2 ≤ N := by
  have := h.hc₂
  have := c₂.isLt
  omega

/-- The lines of the block are distinct. -/
theorem ne (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) :
    (c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂) ∧ r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- A rectangle that stays off or on a point does not see a cell of the block at it. -/
theorem avoids_sdiff_iff (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) {i₀ i j₀ j : Fin N}
    (p : Fin N × Fin N) (hi : (i : ℕ) = i₀ + 1) (hj : (j : ℕ) = j₀ + 1)
    (a : i₀ ∈ ({c₀, c₁, c₂} : Set (Fin N))) (b : i ∈ ({c₀, c₁, c₂} : Set (Fin N)))
    (a' : j₀ ∈ ({r₀, r₁, r₂} : Set (Fin N))) (b' : j ∈ ({r₀, r₁, r₂} : Set (Fin N)))
    (hp : p ∈ straightCells i₀ i j₀ j ∨ p ∈ crossCells i₀ i j₀ j) {r : EmptyRectB N}
    (hst : r.src i = j ↔ r.tgt i = j) : r.rect.Avoids (M \ {p}) ↔ r.rect.Avoids M := by
  have hne : ∀ {q}, q ∈ straightCells i₀ i j₀ j → q ∉ crossCells i₀ i j₀ j := by
    have e1 : i₀ ≠ i := fun e => by subst e; omega
    have e2 : j₀ ≠ j := fun e => by subst e; omega
    simp [straightCells, crossCells, e1, e1.symm, e2, e2.symm]
  have hs : straightCells i₀ i j₀ j ⊆ M := by
    simp only [straightCells, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h.mem_block a a', h.mem_block b b'⟩
  have hc : crossCells i₀ i j₀ j ⊆ M := by
    simp only [crossCells, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h.mem_block a b', h.mem_block b a'⟩
  rw [avoids_iff_avoids_union hi hj ?_ hst]
  · suffices e : M \ {p} ∪ (straightCells i₀ i j₀ j ∪ crossCells i₀ i j₀ j) = M by rw [e]
    refine Set.Subset.antisymm (Set.union_subset Set.sdiff_subset (Set.union_subset hs hc)) ?_
    intro q hq
    by_cases hqp : q = p
    · exact .inr (hqp ▸ hp)
    · exact .inl ⟨hq, hqp⟩
  · rcases hp with hp | hp
    · exact .inr fun q hq => ⟨hc hq, fun e => hne hp (e ▸ hq)⟩
    · exact .inl fun q hq => ⟨hs hq, fun e => hne hq (e ▸ hp)⟩

/-- The marks outside a free row contain `O`. -/
theorem subset_off_row (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) (a : Fin N) {u : Fin N}
    (hu : u = r₀ ∨ u = r₂) : O ⊆ {q | q ∈ M \ {(a, u)} ∧ q.2 ≠ u} := by
  intro q hq
  have hne : q.2 ≠ u := by
    rcases hu with rfl | rfl
    exacts [(h.hOrow q hq).1, (h.hOrow q hq).2]
  exact ⟨⟨h.hM ▸ Set.mem_union_left _ hq, fun e => hne (by rw [Set.mem_singleton_iff.1 e])⟩, hne⟩

/-- The rows `r₀` and `r₂` only meet the block. -/
theorem mem_row (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) {i u : Fin N} (hiu : (i, u) ∈ M)
    (hu : u = r₀ ∨ u = r₂) : i = c₀ ∨ i = c₁ ∨ i = c₂ := by
  rw [h.hM] at hiu
  rcases hiu with h' | h'
  · rcases hu with rfl | rfl
    · exact absurd rfl (h.hOrow _ h').1
    · exact absurd rfl (h.hOrow _ h').2
  · simpa using h'.1

/-- Exactness through the lower left point only. -/
theorem isExactWithin_lowerLeft
    (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) (hC : IsClosedUnder O C)
    (hA : IsExactWithin (avoidingBoundary k T.sign M) {x | x ∈ C ∧ x c₁ = r₁ ∧ x c₂ = r₂}) :
    IsExactWithin (avoidingBoundary k T.sign M)
      {x | x ∈ C ∧ x c₁ = r₁ ∧ ¬ x c₂ = r₂} := by
  classical
  obtain ⟨⟨nc01, nc02, nc12⟩, nr01, nr02, nr12⟩ := h.ne
  have excl : ∀ (x : Equiv.Perm (Fin N)) {a b : Fin N}, x c₁ = a → x c₂ = b → a ≠ b :=
    fun x a b ha hb e => nc12 (x.injective (ha.trans (e.trans hb.symm)))
  have hblk := @h.mem_block
  obtain ⟨hc₁, hc₂, hr₁, hr₂, -, -⟩ := id h
  have hN := h.two_le
  have pc₁ := predCircle_eq_of_val hc₁
  have pc₂ := predCircle_eq_of_val hc₂
  have pr₁ := predCircle_eq_of_val hr₁
  have pr₂ := predCircle_eq_of_val hr₂
  set Q := M \ {(c₀, r₂)} with hQ
  have he : ∀ A : Set (Equiv.Perm (Fin N)), (∀ x ∈ A, x c₁ = r₁) → ∀ r : EmptyRectB N,
      r.src ∈ A → r.tgt ∈ A → (r.rect.Avoids Q ↔ r.rect.Avoids M) := fun A hA r hs ht =>
    h.avoids_sdiff_iff _ hc₁ hr₂ (by simp) (by simp) (by simp) (by simp)
      (.inr (by simp [crossCells]))
      (iff_of_false (fun e => nr12 ((hA _ hs).symm.trans e))
        fun e => nr12 ((hA _ ht).symm.trans e))
  have := isExactWithin_off_of_upper_row (k := k) T hN (Q := Q) (c := (c₂, r₂))
    (C := C ∩ {x | x c₁ = r₁}) (by simp [hQ, pc₂, pr₂, hblk, nc01.symm, nc02.symm, nr12])
    (fun i hi => by
      rw [pc₂]
      rcases h.mem_row hi.1 (.inr rfl) with rfl | rfl | rfl
      · exact absurd rfl hi.2
      · exact .inr rfl
      · exact .inl rfl)
    ((hC.mono (h.subset_off_row _ (.inr rfl))).inter (isClosedUnder_through hc₁ hr₁
      (by simp [Set.insert_subset_iff, crossCells, hblk, nc01.symm, nr02, nr12])
      (by simp [Set.insert_subset_iff, straightCells, hblk, nc01.symm, nr02, nr12])))
    ?_
  · refine isExactWithin_congr_cells (Q := Q) ?_ (he _ fun x hx => hx.2.1)
    simpa [and_assoc] using this
  · refine isExactWithin_congr_cells ?_ fun r hs ht => (he _ (fun x hx => hx.1.2) r hs ht).symm
    simpa [and_assoc] using hA

/-- Exactness through the upper right point only. -/
theorem isExactWithin_upperRight
    (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) (hC : IsClosedUnder O C)
    (hA : IsExactWithin (avoidingBoundary k T.sign M) {x | x ∈ C ∧ x c₁ = r₁ ∧ x c₂ = r₂}) :
    IsExactWithin (avoidingBoundary k T.sign M)
      {x | x ∈ C ∧ x c₂ = r₂ ∧ ¬ x c₁ = r₁} := by
  classical
  obtain ⟨⟨nc01, nc02, nc12⟩, nr01, nr02, nr12⟩ := h.ne
  have excl : ∀ (x : Equiv.Perm (Fin N)) {a b : Fin N}, x c₁ = a → x c₂ = b → a ≠ b :=
    fun x a b ha hb e => nc12 (x.injective (ha.trans (e.trans hb.symm)))
  have hblk := @h.mem_block
  obtain ⟨hc₁, hc₂, hr₁, hr₂, -, -⟩ := id h
  have hN := h.two_le
  have pc₁ := predCircle_eq_of_val hc₁
  have pc₂ := predCircle_eq_of_val hc₂
  have pr₁ := predCircle_eq_of_val hr₁
  have pr₂ := predCircle_eq_of_val hr₂
  set Q := M \ {(c₂, r₀)} with hQ
  have he : ∀ A : Set (Equiv.Perm (Fin N)), (∀ x ∈ A, x c₂ = r₂) → ∀ r : EmptyRectB N,
      r.src ∈ A → r.tgt ∈ A → (r.rect.Avoids Q ↔ r.rect.Avoids M) := fun A hA r hs ht =>
    h.avoids_sdiff_iff _ hc₂ hr₁ (by simp) (by simp) (by simp) (by simp)
      (.inr (by simp [crossCells]))
      (iff_of_false (fun e => nr12 (e.symm.trans (hA _ hs)))
        fun e => nr12 (e.symm.trans (hA _ ht)))
  have := isExactWithin_off_of_lower_row (k := k) T hN (Q := Q) (c := (c₁, r₁))
    (C := C ∩ {x | x c₂ = r₂}) (by simp [hQ, pc₁, pr₁, hblk, nc02, nc12, nr01.symm])
    (fun i hi => by
      rw [pc₁]
      rw [pr₁] at hi
      rcases h.mem_row hi.1 (.inl rfl) with rfl | rfl | rfl
      · exact .inr rfl
      · exact .inl rfl
      · exact absurd rfl hi.2)
    (pr₁.symm ▸ (hC.mono (h.subset_off_row _ (.inl rfl))).inter (isClosedUnder_through hc₂ hr₂
      (by simp [Set.insert_subset_iff, crossCells, hblk, nc12, nr01.symm, nr02.symm])
      (by simp [Set.insert_subset_iff, straightCells, hblk, nc12, nr01.symm, nr02.symm])))
    ?_
  · refine isExactWithin_congr_cells (Q := Q) ?_ (he _ fun x hx => hx.2.1)
    simpa [and_assoc] using this
  · refine isExactWithin_congr_cells ?_ fun r hs ht => (he _ (fun x hx => hx.1.2) r hs ht).symm
    simpa [and_assoc, and_comm (a := _ = r₂)] using hA

/-- Exactness through the upper left point only. -/
theorem isExactWithin_upperLeft
    (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) (hC : IsClosedUnder O C)
    (hB : IsExactWithin (avoidingBoundary k T.sign M) {x | x ∈ C ∧ x c₁ = r₂ ∧ x c₂ = r₁}) :
    IsExactWithin (avoidingBoundary k T.sign M)
      {x | x ∈ C ∧ x c₁ = r₂ ∧ ¬ x c₂ = r₁} := by
  classical
  obtain ⟨⟨nc01, nc02, nc12⟩, nr01, nr02, nr12⟩ := h.ne
  have excl : ∀ (x : Equiv.Perm (Fin N)) {a b : Fin N}, x c₁ = a → x c₂ = b → a ≠ b :=
    fun x a b ha hb e => nc12 (x.injective (ha.trans (e.trans hb.symm)))
  have hblk := @h.mem_block
  obtain ⟨hc₁, hc₂, hr₁, hr₂, -, -⟩ := id h
  have hN := h.two_le
  have pc₁ := predCircle_eq_of_val hc₁
  have pc₂ := predCircle_eq_of_val hc₂
  have pr₁ := predCircle_eq_of_val hr₁
  have pr₂ := predCircle_eq_of_val hr₂
  set Q := M \ {(c₀, r₀)} with hQ
  have he : ∀ A : Set (Equiv.Perm (Fin N)), (∀ x ∈ A, x c₁ = r₂) → ∀ r : EmptyRectB N,
      r.src ∈ A → r.tgt ∈ A → (r.rect.Avoids Q ↔ r.rect.Avoids M) := fun A hA r hs ht =>
    h.avoids_sdiff_iff _ hc₁ hr₁ (by simp) (by simp) (by simp) (by simp)
      (.inl (by simp [straightCells]))
      (iff_of_false (fun e => nr12 (e.symm.trans (hA _ hs)))
        fun e => nr12 (e.symm.trans (hA _ ht)))
  have := isExactWithin_off_of_lower_row (k := k) T hN (Q := Q) (c := (c₂, r₁))
    (C := C ∩ {x | x c₁ = r₂}) (by simp [hQ, pc₂, pr₁, hblk, nc01.symm, nc02.symm, nr01.symm])
    (fun i hi => by
      rw [pc₂]
      rw [pr₁] at hi
      rcases h.mem_row hi.1 (.inl rfl) with rfl | rfl | rfl
      · exact absurd rfl hi.2
      · exact .inr rfl
      · exact .inl rfl)
    (pr₁.symm ▸ (hC.mono (h.subset_off_row _ (.inl rfl))).inter (isClosedUnder_through hc₁ hr₂
      (by simp [Set.insert_subset_iff, crossCells, hblk, nc01.symm, nr01.symm, nr02.symm])
      (by simp [Set.insert_subset_iff, straightCells, hblk, nr01.symm, nr02.symm])))
    ?_
  · refine isExactWithin_congr_cells (Q := Q) ?_ (he _ fun x hx => hx.2.1)
    simpa [and_assoc] using this
  · refine isExactWithin_congr_cells ?_ fun r hs ht => (he _ (fun x hx => hx.1.2) r hs ht).symm
    simpa [and_assoc] using hB

/-- Exactness through the lower right point only. -/
theorem isExactWithin_lowerRight
    (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) (hC : IsClosedUnder O C)
    (hB : IsExactWithin (avoidingBoundary k T.sign M) {x | x ∈ C ∧ x c₁ = r₂ ∧ x c₂ = r₁}) :
    IsExactWithin (avoidingBoundary k T.sign M)
      {x | x ∈ C ∧ x c₂ = r₁ ∧ ¬ x c₁ = r₂} := by
  classical
  obtain ⟨⟨nc01, nc02, nc12⟩, nr01, nr02, nr12⟩ := h.ne
  have excl : ∀ (x : Equiv.Perm (Fin N)) {a b : Fin N}, x c₁ = a → x c₂ = b → a ≠ b :=
    fun x a b ha hb e => nc12 (x.injective (ha.trans (e.trans hb.symm)))
  have hblk := @h.mem_block
  obtain ⟨hc₁, hc₂, hr₁, hr₂, -, -⟩ := id h
  have hN := h.two_le
  have pc₁ := predCircle_eq_of_val hc₁
  have pc₂ := predCircle_eq_of_val hc₂
  have pr₁ := predCircle_eq_of_val hr₁
  have pr₂ := predCircle_eq_of_val hr₂
  set Q := M \ {(c₂, r₂)} with hQ
  have he : ∀ A : Set (Equiv.Perm (Fin N)), (∀ x ∈ A, x c₂ = r₁) → ∀ r : EmptyRectB N,
      r.src ∈ A → r.tgt ∈ A → (r.rect.Avoids Q ↔ r.rect.Avoids M) := fun A hA r hs ht =>
    h.avoids_sdiff_iff _ hc₂ hr₂ (by simp) (by simp) (by simp) (by simp)
      (.inl (by simp [straightCells]))
      (iff_of_false (fun e => nr12 ((hA _ hs).symm.trans e))
        fun e => nr12 ((hA _ ht).symm.trans e))
  have := isExactWithin_off_of_upper_row (k := k) T hN (Q := Q) (c := (c₁, r₂))
    (C := C ∩ {x | x c₂ = r₁}) (by simp [hQ, pc₁, pr₂, hblk, nc02, nc12, nr12])
    (fun i hi => by
      rw [pc₁]
      rcases h.mem_row hi.1 (.inr rfl) with rfl | rfl | rfl
      · exact .inr rfl
      · exact .inl rfl
      · exact absurd rfl hi.2)
    ((hC.mono (h.subset_off_row _ (.inr rfl))).inter (isClosedUnder_through hc₂ hr₁
      (by simp [Set.insert_subset_iff, crossCells, hblk, nc12, nr12, nr02])
      (by simp [Set.insert_subset_iff, straightCells, hblk, nr12, nr02])))
    ?_
  · refine isExactWithin_congr_cells (Q := Q) ?_ (he _ fun x hx => hx.2.1)
    simpa [and_assoc] using this
  · refine isExactWithin_congr_cells ?_ fun r hs ht => (he _ (fun x hx => hx.1.2) r hs ht).symm
    simpa [and_assoc, and_comm (a := _ = r₂)] using hB

/-- Exactness through none of the four points. -/
theorem isExactWithin_off_points
    (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M) (hC : IsClosedUnder O C)
    (hA : IsExactWithin (avoidingBoundary k T.sign M) {x | x ∈ C ∧ x c₁ = r₁ ∧ x c₂ = r₂})
    (hB : IsExactWithin (avoidingBoundary k T.sign M) {x | x ∈ C ∧ x c₁ = r₂ ∧ x c₂ = r₁})
    {M' : Set (Fin N × Fin N)} (hM'M : M' ⊆ M)
    (hrows : ∀ u, ∃ i, (i, u) ∈ M') (hcols : ∀ i, ∃ u, (i, u) ∈ M') :
    IsExactWithin (avoidingBoundary k T.sign M)
      {x | x ∈ C ∧ ¬ x c₁ = r₁ ∧ ¬ x c₁ = r₂ ∧ ¬ x c₂ = r₁ ∧ ¬ x c₂ = r₂}
 := by
  classical
  obtain ⟨⟨nc01, nc02, nc12⟩, nr01, nr02, nr12⟩ := h.ne
  have excl : ∀ (x : Equiv.Perm (Fin N)) {a b : Fin N}, x c₁ = a → x c₂ = b → a ≠ b :=
    fun x a b ha hb e => nc12 (x.injective (ha.trans (e.trans hb.symm)))
  have hblk := @h.mem_block
  obtain ⟨hc₁, hc₂, hr₁, hr₂, -, -⟩ := id h
  have hN := h.two_le
  have pc₁ := predCircle_eq_of_val hc₁
  have pc₂ := predCircle_eq_of_val hc₂
  have pr₁ := predCircle_eq_of_val hr₁
  have pr₂ := predCircle_eq_of_val hr₂
  set Q := M \ {(c₀, r₀)} with hQ
  have hCQ : IsClosedUnder Q C := hC.mono fun q hq => (h.subset_off_row _ (.inl rfl) hq).1
  have he : ∀ A : Set (Equiv.Perm (Fin N)), (∀ r : EmptyRectB N, r.src ∈ A → r.tgt ∈ A →
      (r.src c₁ = r₁ ↔ r.tgt c₁ = r₁)) → ∀ r : EmptyRectB N,
      r.src ∈ A → r.tgt ∈ A → (r.rect.Avoids Q ↔ r.rect.Avoids M) := fun A hA r hs ht =>
    h.avoids_sdiff_iff _ hc₁ hr₁ (by simp) (by simp) (by simp) (by simp)
      (.inl (by simp [straightCells]))
      (hA r hs ht)
  -- the states through the lower right point
  have hX : IsExactWithin (avoidingBoundary k T.sign M) {x | x ∈ C ∧ x c₂ = r₁} := by
    have e : {x : Equiv.Perm (Fin N) | x ∈ C ∧ x c₂ = r₁} =
        {x | x ∈ C ∧ x c₁ = r₂ ∧ x c₂ = r₁} ∪ {x | x ∈ C ∧ x c₂ = r₁ ∧ ¬ x c₁ = r₂} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto
    have hcl : IsClosedUnder M {x : Equiv.Perm (Fin N) | x c₁ = r₂} :=
      isClosedUnder_through hc₁ hr₂ (by simp [Set.insert_subset_iff, crossCells, hblk])
        (by simp [Set.insert_subset_iff, straightCells, hblk])
    rw [e]
    refine hB.union_of_orthogonal (h.isExactWithin_lowerRight hC hB)
      (Set.disjoint_left.2 fun x hx hx' => hx'.2.2 hx.2.1)
      (fun z hz x hx => ?_) fun z hz x hx => ?_
    · exact avoidingBoundary_apply_eq_zero hz fun r hs ht hr =>
        hx.2.2 (ht ▸ (hcl r hr).1 hs.2.1)
    · exact avoidingBoundary_apply_eq_zero hz fun r hs ht hr =>
        hs.2.2 ((hcl r hr).2 (ht ▸ hx.2.1))
  have hoff := isExactWithin_off_of_lower_row (k := k) T hN (Q := Q) (c := (c₂, r₁)) (C := C)
    (by simp [hQ, pc₂, pr₁, hblk, nc01.symm, nc02.symm, nr01.symm])
    (fun i hi => by
      rw [pc₂]
      rw [pr₁] at hi
      rcases h.mem_row hi.1 (.inl rfl) with rfl | rfl | rfl
      · exact absurd rfl hi.2
      · exact .inr rfl
      · exact .inl rfl)
    (pr₁.symm ▸ hC.mono (h.subset_off_row _ (.inl rfl)))
    (isExactWithin_congr_cells hX fun r hs ht => ((he _ (fun r hs ht => iff_of_false
      (fun e => excl _ e hs.2 rfl) fun e => excl _ e ht.2 rfl)) r hs ht).symm)
  -- remove the states through the two upper points
  have hcl12 : IsClosedUnder Q {x : Equiv.Perm (Fin N) | x c₁ = r₂} := isClosedUnder_through hc₁ hr₂
    (by simp [Set.insert_subset_iff, crossCells, hQ, hblk, nr01.symm, nr02.symm, nc01.symm])
    (by simp [Set.insert_subset_iff, straightCells, hQ, hblk, nr01.symm, nr02.symm, nc01.symm])
  have hcl22 : IsClosedUnder Q {x : Equiv.Perm (Fin N) | x c₂ = r₂} := isClosedUnder_through hc₂ hr₂
    (by simp [Set.insert_subset_iff, crossCells, hQ, hblk, nr01.symm, nr02.symm, nc02.symm])
    (by simp [Set.insert_subset_iff, straightCells, hQ, hblk, nr01.symm, nr02.symm, nc02.symm])
  have hW := isExactWithin_inter_of_isClosedUnder hoff (hcl12.compl.inter hcl22.compl)
  set A := {x : Equiv.Perm (Fin N) | x ∈ C ∧ x c₁ = r₁ ∧ ¬ x c₂ = r₂} with hAdef
  set B := {x : Equiv.Perm (Fin N) |
    x ∈ C ∧ ¬ x c₁ = r₁ ∧ ¬ x c₁ = r₂ ∧ ¬ x c₂ = r₁ ∧ ¬ x c₂ = r₂} with hBdef
  have e : {x | x ∈ C ∧ ¬ x c₂ = r₁} ∩
      ({x : Equiv.Perm (Fin N) | x c₁ = r₂}ᶜ ∩ {x : Equiv.Perm (Fin N) | x c₂ = r₂}ᶜ) =
      A ∪ B := by
    ext x
    have h1 : x c₁ = r₁ → ¬ x c₁ = r₂ := fun h h' => nr12 (h.symm.trans h')
    have h2 : x c₁ = r₁ → ¬ x c₂ = r₁ := fun h h' => excl x h h' rfl
    simp only [hAdef, hBdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union,
      Set.mem_compl_iff]
    tauto
  rw [e] at hW
  refine isExactWithin_congr_cells (Q := Q) ?_
    (he _ fun r hs ht => iff_of_false hs.2.1 ht.2.1)
  refine hW.subobject (isExactWithin_congr_cells (h.isExactWithin_lowerLeft hC hA) fun r hs ht =>
      ((he _ fun r hs ht => iff_of_true hs.2.1 ht.2.1) r hs ht).symm)
    (Set.disjoint_left.2 fun x hx hx' => hx'.2.1 hx.2.1)
    (avoidingBoundary_avoidingBoundary_of_lines T hN (fun u => ?_) fun i => ?_)
    (fun z hz => ?_) fun z hz x hx => ?_
  · by_cases hu : u = r₀
    · exact ⟨c₁, hu ▸ ⟨hblk (by simp) (by simp), by simp [nc01.symm]⟩⟩
    · obtain ⟨i, hi⟩ := hrows u
      exact ⟨i, hM'M hi, by simp [hu]⟩
  · by_cases hi : i = c₀
    · exact ⟨r₁, hi ▸ ⟨hblk (by simp) (by simp), by simp [nr01.symm]⟩⟩
    · obtain ⟨u, hu⟩ := hcols i
      exact ⟨u, hM'M hu, by simp [hi]⟩
  · exact avoidingBoundary_mem_supported (e ▸ ((hCQ.inter (isClosedUnder_through hc₂ hr₁
      (by simp [Set.insert_subset_iff, crossCells, hQ, hblk, nr01.symm, nc01.symm, nc02.symm])
      (by simp [Set.insert_subset_iff, straightCells, hQ, hblk, nr01.symm, nc01.symm,
        nc02.symm])).compl).inter (hcl12.compl.inter hcl22.compl))) hz
  · refine avoidingBoundary_apply_eq_zero hz fun r hs ht hr => ?_
    refine (r.avoids_straight_of_arrives hc₁ hr₁ hs.2.1 (ht ▸ hx.2.1)).2 fun p hp => hr p ?_
    revert hp
    simp only [crossCells, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl) <;> simp [hQ, hblk, nr01.symm, nc01.symm]

/-- Between states of one type the marks of the corners and all nine cells are the same. -/
theorem avoids_corners_iff (h : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M)
    (hmid : (c₁, r₁) ∈ O) {r : EmptyRectB N}
    (h₁ : r.src c₁ = r₁ ↔ r.tgt c₁ = r₁) (h₂ : r.src c₂ = r₂ ↔ r.tgt c₂ = r₂) :
    r.rect.Avoids M ↔
      r.rect.Avoids (O ∪ {(c₀, r₀), (c₂, r₀), (c₀, r₂), (c₂, r₂)}) := by
  obtain ⟨hc₁, hc₂, hr₁, hr₂, -, hM⟩ := h
  set M' := O ∪ ({(c₀, r₀), (c₂, r₀), (c₀, r₂), (c₂, r₂)} : Set (Fin N × Fin N)) with hM'
  have h00 : (c₀, r₀) ∈ M' := by simp [hM']
  have h22 : (c₂, r₂) ∈ M' := by simp [hM']
  have h11 : (c₁, r₁) ∈ M' := Set.mem_union_left _ hmid
  set M₁ := M' ∪ (straightCells c₀ c₁ r₀ r₁ ∪ crossCells c₀ c₁ r₀ r₁) with hM₁
  rw [avoids_iff_avoids_union hc₁ hr₁ (Q := M') (.inl ?_) h₁, ← hM₁,
    avoids_iff_avoids_union hc₂ hr₂ (Q := M₁) (.inl ?_) h₂]
  · suffices e : M₁ ∪ (straightCells c₁ c₂ r₁ r₂ ∪ crossCells c₁ c₂ r₁ r₂) = M by rw [e]
    rw [hM₁, hM', hM]
    ext ⟨a, b⟩
    simp only [straightCells, crossCells, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
    constructor
    · rintro ((h | h) | h)
      · rcases h with h | h
        · exact .inl h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      all_goals
        rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rintro (h | ⟨ha, hb⟩)
      · exact .inl (.inl (.inl h))
      · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp
  · exact Set.insert_subset_iff.2 ⟨.inl h11, Set.singleton_subset_iff.2 (.inl h22)⟩
  · exact Set.insert_subset_iff.2 ⟨h00, Set.singleton_subset_iff.2 h11⟩

end IsMarkedBlock

/-- A rank of the types of states at the four inner points, which no rectangle avoiding the marks
lowers. -/
def typeRank (c₁ c₂ r₁ r₂ : Fin N) (x : Equiv.Perm (Fin N)) : ℕ :=
  if x c₁ = r₂ then (if x c₂ = r₁ then 0 else 1) else if x c₂ = r₁ then 2 else
    if x c₁ = r₁ then (if x c₂ = r₂ then 6 else 4) else if x c₂ = r₂ then 5 else 3

/-- The rank is at most six. -/
theorem typeRank_le (c₁ c₂ r₁ r₂ : Fin N) (x : Equiv.Perm (Fin N)) :
    typeRank c₁ c₂ r₁ r₂ x ≤ 6 := by
  unfold typeRank
  split_ifs <;> omega

/-- Gaining straight points and losing cross points does not lower the rank. -/
theorem typeRank_mono {c₁ c₂ r₁ r₂ : Fin N} {x y : Equiv.Perm (Fin N)}
    (k₁ : x c₁ = r₁ → y c₁ = r₁) (k₂ : x c₂ = r₂ → y c₂ = r₂)
    (k₃ : y c₁ = r₂ → x c₁ = r₂) (k₄ : y c₂ = r₁ → x c₂ = r₁) :
    typeRank c₁ c₂ r₁ r₂ x ≤ typeRank c₁ c₂ r₁ r₂ y := by
  unfold typeRank
  by_cases a₁ : x c₁ = r₂ <;> by_cases a₂ : x c₂ = r₁ <;> by_cases b₁ : y c₁ = r₂ <;>
    by_cases b₂ : y c₂ = r₁ <;> simp only [a₁, a₂, b₁, b₂, if_true, if_false] <;>
    (try split_ifs) <;> omega

/-- The states of each rank. -/
theorem typeRank_eq_iff {c₁ c₂ r₁ r₂ : Fin N} (hc : c₁ ≠ c₂) (hr : r₁ ≠ r₂)
    (x : Equiv.Perm (Fin N)) :
    (typeRank c₁ c₂ r₁ r₂ x = 0 ↔ x c₁ = r₂ ∧ x c₂ = r₁) ∧
    (typeRank c₁ c₂ r₁ r₂ x = 1 ↔ x c₁ = r₂ ∧ ¬ x c₂ = r₁) ∧
    (typeRank c₁ c₂ r₁ r₂ x = 2 ↔ x c₂ = r₁ ∧ ¬ x c₁ = r₂) ∧
    (typeRank c₁ c₂ r₁ r₂ x = 3 ↔
      ¬ x c₁ = r₁ ∧ ¬ x c₁ = r₂ ∧ ¬ x c₂ = r₁ ∧ ¬ x c₂ = r₂) ∧
    (typeRank c₁ c₂ r₁ r₂ x = 4 ↔ x c₁ = r₁ ∧ ¬ x c₂ = r₂) ∧
    (typeRank c₁ c₂ r₁ r₂ x = 5 ↔ x c₂ = r₂ ∧ ¬ x c₁ = r₁) ∧
    (typeRank c₁ c₂ r₁ r₂ x = 6 ↔ x c₁ = r₁ ∧ x c₂ = r₂) := by
  have e₁ : x c₁ = r₁ → ¬ x c₁ = r₂ := fun h h' => hr (h.symm.trans h')
  have e₂ : x c₂ = r₂ → ¬ x c₂ = r₁ := fun h h' => hr (h'.symm.trans h)
  have e₃ : x c₁ = r₁ → ¬ x c₂ = r₁ := fun h h' => hc (x.injective (h.trans h'.symm))
  have e₄ : x c₂ = r₂ → ¬ x c₁ = r₂ := fun h h' => hc (x.injective (h'.trans h.symm))
  unfold typeRank
  split_ifs <;> simp_all

/-- **The block around a mark.**  Exactness on the states through a diagonal pair of inner points,
for both pairs, gives exactness of the complex of the marks. -/
theorem isExactWithin_of_block {c₀ c₁ c₂ r₀ r₁ r₂ : Fin N} (hc₁ : (c₁ : ℕ) = c₀ + 1)
    (hc₂ : (c₂ : ℕ) = c₁ + 1) (hr₁ : (r₁ : ℕ) = r₀ + 1) (hr₂ : (r₂ : ℕ) = r₁ + 1)
    {S : EmptyRectB N → ℤˣ} (hS : IsSignFunction k S) {O M M' : Set (Fin N × Fin N)}
    (hmid : (c₁, r₁) ∈ O) (hOrow : ∀ p ∈ O, p.2 ≠ r₀ ∧ p.2 ≠ r₂)
    (hM : M = O ∪ ({c₀, c₁, c₂} : Set (Fin N)) ×ˢ ({r₀, r₁, r₂} : Set (Fin N)))
    (hM' : M' = O ∪ {(c₀, r₀), (c₂, r₀), (c₀, r₂), (c₂, r₂)})
    (hrows : ∀ u, ∃ i, (i, u) ∈ M') (hcols : ∀ i, ∃ u, (i, u) ∈ M')
    {C : Set (Equiv.Perm (Fin N))} (hC : IsClosedUnder O C)
    (hA : IsExactWithin (avoidingBoundary k S M) {x | x ∈ C ∧ x c₁ = r₁ ∧ x c₂ = r₂})
    (hB : IsExactWithin (avoidingBoundary k S M) {x | x ∈ C ∧ x c₁ = r₂ ∧ x c₂ = r₁}) :
    IsExactWithin (avoidingBoundary k S M') C := by
  classical
  -- it is enough to treat one sign assignment
  obtain ⟨T⟩ := nonempty_signAssignment N
  suffices key : IsExactWithin (avoidingBoundary k T.sign M') C from
    isExactWithin_avoidingBoundary_of_isSignFunction (.inr ⟨T, rfl⟩) hS key
  have hT : IsSignFunction k T.sign := .inr ⟨T, rfl⟩
  replace hA := isExactWithin_avoidingBoundary_of_isSignFunction hS hT hA
  replace hB := isExactWithin_avoidingBoundary_of_isSignFunction hS hT hB
  have hN : 2 ≤ N := by
    have := c₂.isLt
    omega
  have nc01 : c₀ ≠ c₁ := fun e => by subst e; omega
  have nc02 : c₀ ≠ c₂ := fun e => by subst e; omega
  have nc12 : c₁ ≠ c₂ := fun e => by subst e; omega
  have nr01 : r₀ ≠ r₁ := fun e => by subst e; omega
  have nr02 : r₀ ≠ r₂ := fun e => by subst e; omega
  have nr12 : r₁ ≠ r₂ := fun e => by subst e; omega
  -- a point excludes the two points on its lines
  have excl : ∀ (x : Equiv.Perm (Fin N)) {a b : Fin N}, x c₁ = a → x c₂ = b → a ≠ b :=
    fun x a b ha hb e => nc12 (x.injective (ha.trans (e.trans hb.symm)))
  have hblock : IsMarkedBlock c₀ c₁ c₂ r₀ r₁ r₂ O M := ⟨hc₁, hc₂, hr₁, hr₂, hOrow, hM⟩
  have hM'M : M' ⊆ M := by
    rw [hM, hM']
    refine Set.union_subset_union_right _ ?_
    simp [Set.insert_subset_iff]
  have hmemO : (c₁, r₁) ∈ M' := hM' ▸ Set.mem_union_left _ hmid
  -- no rectangle leaves the straight points or arrives at the others
  have keep : ∀ r : EmptyRectB N, r.rect.Avoids M' →
      (r.src c₁ = r₁ → r.tgt c₁ = r₁) ∧ (r.src c₂ = r₂ → r.tgt c₂ = r₂) ∧
      (r.tgt c₁ = r₂ → r.src c₁ = r₂) ∧ (r.tgt c₂ = r₁ → r.src c₂ = r₁) := by
    intro r hr
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> by_contra h'
    · refine (r.avoids_cross_of_leaves hc₁ hr₁ h h').2 fun p hp => hr p ?_
      rcases hp with rfl | hp
      · simp [hM']
      · exact Set.mem_singleton_iff.1 hp ▸ hmemO
    · refine (r.avoids_cross_of_leaves hc₂ hr₂ h h').2 fun p hp => hr p ?_
      rcases hp with rfl | hp
      · exact hmemO
      · simp [Set.mem_singleton_iff.1 hp, hM']
    · refine (r.avoids_straight_of_arrives hc₁ hr₂ h' h).2 fun p hp => hr p ?_
      rcases hp with rfl | hp
      · simp [hM']
      · exact Set.mem_singleton_iff.1 hp ▸ hmemO
    · refine (r.avoids_straight_of_arrives hc₂ hr₁ h' h).2 fun p hp => hr p ?_
      rcases hp with rfl | hp
      · exact hmemO
      · simp [Set.mem_singleton_iff.1 hp, hM']
  have hCM' : IsClosedUnder M' C := hC.mono (hM' ▸ Set.subset_union_left)
  refine IsExactWithin.of_rank (typeRank c₁ c₂ r₁ r₂) 6 (fun x _ => typeRank_le ..)
    (avoidingBoundary_avoidingBoundary_of_lines T hN hrows hcols)
    (fun z hz => avoidingBoundary_mem_supported hCM' hz) (fun j z hz x _ hj => ?_) fun j => ?_
  · refine avoidingBoundary_apply_eq_zero hz fun r hs ht hr => ?_
    obtain ⟨k1, k2, k3, k4⟩ := keep r hr
    have := typeRank_mono k1 k2 k3 k4
    have := hs.2
    rw [ht] at *
    omega
  · -- within a type the marks of the block do not matter
    have congr' : ∀ {A B : Set (Equiv.Perm (Fin N))},
        (∀ r : EmptyRectB N, r.src ∈ B → r.tgt ∈ B →
          (r.src c₁ = r₁ ↔ r.tgt c₁ = r₁) ∧ (r.src c₂ = r₂ ↔ r.tgt c₂ = r₂)) →
        A = B → IsExactWithin (avoidingBoundary k T.sign M) B →
        IsExactWithin (avoidingBoundary k T.sign M') A := by
      rintro A B hst rfl h
      refine isExactWithin_congr_cells h fun r hs ht => ?_
      obtain ⟨s1, s2⟩ := hst r hs ht
      rw [hM']
      exact hblock.avoids_corners_iff hmid s1 s2
    by_cases hj : j ≤ 6
    swap
    · intro z hz _
      exact ⟨0, zero_mem _, fun x hx => absurd (hx.2 ▸ typeRank_le ..) hj⟩
    have e := typeRank_eq_iff nc12 nr12
    have set_eq : ∀ {P : Equiv.Perm (Fin N) → Prop},
        (∀ x, typeRank c₁ c₂ r₁ r₂ x = j ↔ P x) →
        {x | x ∈ C ∧ typeRank c₁ c₂ r₁ r₂ x = j} = {x | x ∈ C ∧ P x} :=
      fun h => Set.ext fun x => and_congr_right fun _ => h x
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact congr' (fun r hs ht => ⟨iff_of_false (fun h => nr12 (h.symm.trans hs.2.1))
        (fun h => nr12 (h.symm.trans ht.2.1)), iff_of_false (fun h => nr12 (hs.2.2.symm.trans h))
        fun h => nr12 (ht.2.2.symm.trans h)⟩) (set_eq fun x => (e x).1) hB
    · exact congr' (fun r hs ht => ⟨iff_of_false (fun h => nr12 (h.symm.trans hs.2.1))
        (fun h => nr12 (h.symm.trans ht.2.1)), iff_of_false (fun h => excl _ hs.2.1 h rfl)
        fun h => excl _ ht.2.1 h rfl⟩) (set_eq fun x => (e x).2.1)
        (hblock.isExactWithin_upperLeft hC hB)
    · exact congr' (fun r hs ht => ⟨iff_of_false (fun h => excl _ h hs.2.1 rfl)
        (fun h => excl _ h ht.2.1 rfl), iff_of_false (fun h => nr12 (hs.2.1.symm.trans h))
        fun h => nr12 (ht.2.1.symm.trans h)⟩) (set_eq fun x => (e x).2.2.1)
        (hblock.isExactWithin_lowerRight hC hB)
    · exact congr' (fun r hs ht => ⟨iff_of_false hs.2.1 ht.2.1,
        iff_of_false hs.2.2.2.2 ht.2.2.2.2⟩) (set_eq fun x => (e x).2.2.2.1)
        (hblock.isExactWithin_off_points hC hA hB hM'M hrows hcols)
    · exact congr' (fun r hs ht => ⟨iff_of_true hs.2.1 ht.2.1, iff_of_false hs.2.2 ht.2.2⟩)
        (set_eq fun x => (e x).2.2.2.2.1) (hblock.isExactWithin_lowerLeft hC hA)
    · exact congr' (fun r hs ht => ⟨iff_of_false hs.2.2 ht.2.2, iff_of_true hs.2.1 ht.2.1⟩)
        (set_eq fun x => (e x).2.2.2.2.2.1) (hblock.isExactWithin_upperRight hC hA)
    · exact congr' (fun r hs ht => ⟨iff_of_true hs.2.1 ht.2.1, iff_of_true hs.2.2 ht.2.2⟩)
        (set_eq fun x => (e x).2.2.2.2.2.2) hA

end Grid
