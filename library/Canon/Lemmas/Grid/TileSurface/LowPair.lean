/-
Lemmas only: the two lowest points of a grid state inside a tile.
-/
import Canon.Lemmas.Grid.TileSurface.TileCount
import Canon.Lemmas.Grid.EmptyRect
import Canon.Lemmas.Grid.PointRectangles

/-!
# The two lowest points inside a tile

The rows inside a tile are ordered upwards from its bottom.  The two lowest points of a state
inside a tile span, in one of the two orders, an empty rectangle inside the tile; exchanging them
gives a state with the same two rows, and this pairing is an involution.

* `Grid.exists_isLowPair`, `Grid.IsLowPair.eq`: existence and uniqueness of the two lowest points.
* `Grid.IsLowPair.emptyAt`: the rectangle between them is empty.
* `Grid.IsLowPair.mul_swap`: the lowest points after an exchange of two points inside the tile.
* `Grid.EmptyRectB.eq_pair_of_inside`: the only empty rectangle inside the tile, below the
  second lowest point, is the one between the two lowest points.
-/

namespace Grid

variable {n : ℕ} {T : RectB n}

/-- The columns `k₁`, `k₂` hold the lowest and the second lowest point of `x` inside the tile. -/
def IsLowPair (T : RectB n) (x : Equiv.Perm (Fin n)) (k₁ k₂ : Fin n) : Prop :=
  k₁ ∈ tileColumns T x ∧ k₂ ∈ tileColumns T x ∧
    arcPos T.bottom (x k₁) < arcPos T.bottom (x k₂) ∧
    ∀ i ∈ tileColumns T x, i ≠ k₁ → i ≠ k₂ → arcPos T.bottom (x k₂) < arcPos T.bottom (x i)

/-- A state with two points inside a tile has a lowest and a second lowest one. -/
theorem exists_isLowPair {x : Equiv.Perm (Fin n)} (h : 2 ≤ (tileColumns T x).card) :
    ∃ k₁ k₂, IsLowPair T x k₁ k₂ := by
  classical
  have hinj : Function.Injective fun i => arcPos T.bottom (x i) :=
    (arcPos_injective T.bottom).comp x.injective
  obtain ⟨k₁, hk₁, hmin₁⟩ := (tileColumns T x).exists_min_image
    (fun i => arcPos T.bottom (x i)) (Finset.card_pos.1 (by omega))
  have hne : ((tileColumns T x).erase k₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hk₁]
    omega
  obtain ⟨k₂, hk₂, hmin₂⟩ := ((tileColumns T x).erase k₁).exists_min_image
    (fun i => arcPos T.bottom (x i)) hne
  obtain ⟨hk₂ne, hk₂mem⟩ := Finset.mem_erase.1 hk₂
  refine ⟨k₁, k₂, hk₁, hk₂mem, lt_of_le_of_ne (hmin₁ k₂ hk₂mem) fun e => hk₂ne (hinj e).symm,
    fun i hi h1 h2 => lt_of_le_of_ne (hmin₂ i (Finset.mem_erase.2 ⟨h1, hi⟩)) fun e =>
      h2 (hinj e).symm⟩

/-- The two lowest points are unique. -/
theorem IsLowPair.eq {x : Equiv.Perm (Fin n)} {k₁ k₂ l₁ l₂ : Fin n} (h : IsLowPair T x k₁ k₂)
    (h' : IsLowPair T x l₁ l₂) : k₁ = l₁ ∧ k₂ = l₂ := by
  obtain ⟨hk₁, hk₂, hk, hmin⟩ := h
  obtain ⟨hl₁, hl₂, hl, hmin'⟩ := h'
  by_cases e₁ : k₁ = l₁
  · subst e₁
    refine ⟨rfl, ?_⟩
    by_contra e₂
    have a := hmin l₂ hl₂ (fun e => by rw [e] at hl; omega) (Ne.symm e₂)
    have b := hmin' k₂ hk₂ (fun e => by rw [e] at hk; omega) e₂
    omega
  · exfalso
    by_cases e₂ : k₂ = l₁
    · subst e₂
      by_cases e₃ : k₁ = l₂
      · subst e₃
        omega
      · have := hmin' k₁ hk₁ e₁ e₃
        omega
    · have a := hmin l₁ hl₁ (Ne.symm e₁) (Ne.symm e₂)
      by_cases e₃ : k₁ = l₂
      · subst e₃
        omega
      · have := hmin' k₁ hk₁ e₁ e₃
        omega

/-- The two lowest points are different. -/
theorem IsLowPair.ne {x : Equiv.Perm (Fin n)} {k₁ k₂ : Fin n} (h : IsLowPair T x k₁ k₂) :
    k₁ ≠ k₂ := fun e => by
  have := h.2.2.1
  rw [e] at this
  omega

/-- The columns of the points of a state inside a tile. -/
theorem mem_tileColumns {x : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ tileColumns T x ↔ InTileArc T.left T.right i ∧ InTileArc T.bottom T.top (x i) := by
  simp [tileColumns]

/-- Exchanging two points inside a tile keeps the columns of the points inside it. -/
theorem tileColumns_mul_swap {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : a ∈ tileColumns T x) (hb : b ∈ tileColumns T x) :
    tileColumns T (x * Equiv.swap a b) = tileColumns T x := by
  rw [mem_tileColumns] at ha hb
  ext i
  rw [mem_tileColumns, mem_tileColumns, Equiv.Perm.mul_apply]
  rcases eq_or_ne i a with rfl | h1
  · rw [Equiv.swap_apply_left]
    simp [ha.1, ha.2, hb.2]
  · rcases eq_or_ne i b with rfl | h2
    · rw [Equiv.swap_apply_right]
      simp [hb.1, hb.2, ha.2]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The lowest points after exchanging two points inside the tile. -/
theorem IsLowPair.mul_swap {x : Equiv.Perm (Fin n)} {k₁ k₂ a b : Fin n}
    (h : IsLowPair T x k₁ k₂) (ha : a ∈ tileColumns T x) (hb : b ∈ tileColumns T x) :
    IsLowPair T (x * Equiv.swap a b) (Equiv.swap a b k₁) (Equiv.swap a b k₂) := by
  have hmem : ∀ i ∈ tileColumns T x, Equiv.swap a b i ∈ tileColumns T x := by
    intro i hi
    rcases eq_or_ne i a with rfl | h1
    · rwa [Equiv.swap_apply_left]
    · rcases eq_or_ne i b with rfl | h2
      · rwa [Equiv.swap_apply_right]
      · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold IsLowPair
  rw [tileColumns_mul_swap ha hb]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  refine ⟨hmem _ h.1, hmem _ h.2.1, h.2.2.1, fun i hi h1 h2 => ?_⟩
  exact h.2.2.2 _ (hmem i hi) (fun e => h1 (by rw [← e, Equiv.swap_apply_self]))
    fun e => h2 (by rw [← e, Equiv.swap_apply_self])

/-- Membership in a tile interval, by positions from its start. -/
theorem inTileArc_iff_arcPos {a b i : Fin n} (hab : a ≠ b) :
    InTileArc a b i ↔ 0 < arcPos a i ∧ arcPos a i ≤ arcPos a b := by
  unfold InTileArc
  rw [inOpenArc_base_left]
  have hb : 0 < arcPos a b := Nat.pos_of_ne_zero fun e => hab (arcPos_eq_zero_iff.1 e).symm
  constructor
  · rintro (h | rfl) <;> omega
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h2 with e | e
    · exact Or.inr (arcPos_injective a e)
    · exact Or.inl ⟨h1, e⟩

/-- The points of `x` in the tile are read on the positions of their column and of their row. -/
theorem mem_tileColumns_iff {x : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ tileColumns T x ↔
      (0 < arcPos T.left i ∧ arcPos T.left i ≤ arcPos T.left T.right) ∧
        0 < arcPos T.bottom (x i) ∧ arcPos T.bottom (x i) ≤ arcPos T.bottom T.top := by
  rw [mem_tileColumns, inTileArc_iff_arcPos T.left_ne_right, inTileArc_iff_arcPos T.bottom_ne_top]

/-- When the lowest point is left of the second lowest, the rectangle between them is empty. -/
theorem IsLowPair.emptyAt {x : Equiv.Perm (Fin n)} {k₁ k₂ : Fin n} (h : IsLowPair T x k₁ k₂)
    (hlt : arcPos T.left k₁ < arcPos T.left k₂) : EmptyAt x k₁ k₂ := by
  intro i hi hi'
  obtain ⟨⟨hk₁, hk₁'⟩, hr₁, hr₁'⟩ := mem_tileColumns_iff.1 h.1
  obtain ⟨⟨hk₂, hk₂'⟩, hr₂, hr₂'⟩ := mem_tileColumns_iff.1 h.2.1
  rw [inOpenArc_iff_arcPos T.left] at hi
  rw [inOpenArc_iff_arcPos T.bottom] at hi'
  have hlow := h.2.2.1
  have hmem : i ∈ tileColumns T x := mem_tileColumns_iff.2 ⟨by omega, by omega⟩
  have := h.2.2.2 i hmem (fun e => by subst e; omega) (fun e => by subst e; omega)
  omega

/-- An empty rectangle whose cells all lie inside the open block of a tile joins two points of
its initial state inside the tile, the left one also below. -/
theorem EmptyRectB.ends_inside (r : EmptyRectB n)
    (hc : ∀ i, InArc r.rect.left r.rect.right i → InOpenArc T.left T.right i)
    (hr : ∀ j, InArc r.rect.bottom r.rect.top j → InOpenArc T.bottom T.top j) :
    r.rect.left ∈ tileColumns T r.src ∧ r.rect.right ∈ tileColumns T r.src ∧
      arcPos T.left r.rect.left < arcPos T.left r.rect.right ∧
      arcPos T.bottom r.rect.bottom < arcPos T.bottom r.rect.top := by
  have main : ∀ {a b L R : Fin n}, L ≠ R → (∀ i, InArc L R i → InOpenArc a b i) →
      0 < arcPos a L ∧ arcPos a L ≤ arcPos a b ∧ 0 < arcPos a R ∧ arcPos a R ≤ arcPos a b ∧
        arcPos a L < arcPos a R := by
    intro a b L R hLR h
    have h0 := arcPos_self a
    have hne : arcPos a L ≠ arcPos a R := fun e => hLR (arcPos_injective a e)
    have hA : ¬ InArc L R a := fun e => by
      have := inOpenArc_base_left.1 (h a e)
      omega
    have hB : ¬ InArc L R b := fun e => by
      have := inOpenArc_base_left.1 (h b e)
      omega
    have hL : 0 < arcPos a L ∧ arcPos a L < arcPos a b := inOpenArc_base_left.1 (h L (by
      rw [inArc_iff_arcPos a]
      omega))
    rw [inArc_iff_arcPos a] at hA hB
    omega
  obtain ⟨c1, c2, c3, c4, c5⟩ := main r.rect.left_ne_right hc
  obtain ⟨d1, d2, d3, d4, d5⟩ := main r.rect.bottom_ne_top hr
  refine ⟨mem_tileColumns_iff.2 ⟨⟨c1, c2⟩, ?_⟩, mem_tileColumns_iff.2 ⟨⟨c3, c4⟩, ?_⟩, c5, d5⟩
  · rw [r.src_left]
    exact ⟨d1, d2⟩
  · rw [r.src_right]
    exact ⟨d3, d4⟩

/-- An empty rectangle inside the tile and below the second lowest point joins the two lowest
points. -/
theorem EmptyRectB.eq_pair_of_inside (r : EmptyRectB n) {k₁ k₂ : Fin n}
    (h : IsLowPair T r.src k₁ k₂)
    (hc : ∀ i, InArc r.rect.left r.rect.right i → InOpenArc T.left T.right i)
    (hr : ∀ j, InArc r.rect.bottom r.rect.top j → InOpenArc T.bottom T.top j)
    (hlow : ∀ j, InArc r.rect.bottom r.rect.top j →
      arcPos T.bottom j < arcPos T.bottom (r.src k₂)) :
    r.rect.left = k₁ ∧ r.rect.right = k₂ := by
  obtain ⟨hL, hR, hLR, hBT⟩ := r.ends_inside hc hr
  have hB := hlow r.rect.bottom (by rw [inArc_iff_arcPos T.bottom]; omega)
  have hT : arcPos T.bottom r.rect.top ≤ arcPos T.bottom (r.src k₂) := by
    by_contra hcon
    have := hlow (r.src k₂) (by rw [inArc_iff_arcPos T.bottom]; omega)
    omega
  have e₁ : r.rect.left = k₁ := by
    by_contra hne
    by_cases h2 : r.rect.left = k₂
    · rw [← h2, r.src_left] at hT
      omega
    · have := h.2.2.2 _ hL hne h2
      rw [r.src_left] at this
      omega
  refine ⟨e₁, ?_⟩
  by_contra hne
  have := h.2.2.2 _ hR (fun e => r.rect.left_ne_right (e₁.trans e.symm)) hne
  rw [r.src_right] at this
  omega

/-- The cells of the rectangle between the two lowest points lie in the open block of the tile,
below the second lowest point. -/
theorem IsLowPair.chain_cases {x : Equiv.Perm (Fin n)} {k₁ k₂ : Fin n} (h : IsLowPair T x k₁ k₂)
    (hlt : arcPos T.left k₁ < arcPos T.left k₂) {i j : Fin n} (hi : InArc k₁ k₂ i)
    (hj : InArc (x k₁) (x k₂) j) :
    InOpenArc T.left T.right i ∧ InOpenArc T.bottom T.top j ∧
      arcPos T.bottom j < arcPos T.bottom (x k₂) := by
  obtain ⟨hc₁, hr₁⟩ := mem_tileColumns_iff.1 h.1
  obtain ⟨hc₂, hr₂⟩ := mem_tileColumns_iff.1 h.2.1
  rw [inArc_iff_arcPos T.left] at hi
  rw [inArc_iff_arcPos T.bottom] at hj
  have := h.2.2.1
  rw [inOpenArc_base_left, inOpenArc_base_left]
  omega

end Grid
