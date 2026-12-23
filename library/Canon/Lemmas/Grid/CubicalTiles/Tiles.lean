/-
Lemmas only: lattice squares are tiles whose interiors contain no lattice edge.
-/
import Canon.Lemmas.Grid.CubicalTiles.Order
import Canon.Lemmas.Grid.TileSurface.BorderedTiles

/-!
# Lattice squares as tiles

Let the columns and the rows of a grid be numbered by vertices of the cubical lattice, increasing
in the straightening order (`Grid.Cubical.IsStraightened`).  A cell is an *edge cell* when its
column and its row are joined by a lattice edge.  A square whose vertices number lines of the grid
is a tile (`Grid.Cubical.Square.exists_isTileOf`); no edge cell lies inside such a tile
(`Grid.Cubical.Square.IsTileOf.not_inTileBlock`), so families of squares satisfy the hypotheses
of descent along layers (`Grid.Cubical.blocksFree`) and of the bordered determinant
(`Grid.Cubical.tileU_ne_and_tileV_ne`).
-/

namespace Grid.Cubical

variable {n : ℕ} {cols rows : Fin n → Vertex}

/-- The columns and the rows are numbered by lattice vertices in the straightening order. -/
structure IsStraightened (cols rows : Fin n → Vertex) : Prop where
  /-- The vertices of the columns increase. -/
  cols_precedes : ∀ ⦃i j⦄, i < j → Precedes (cols i) (cols j)
  /-- The vertices of the rows increase. -/
  rows_precedes : ∀ ⦃i j⦄, i < j → Precedes (rows i) (rows j)

/-- The column and the row of the cell `p` are joined by an edge of the lattice. -/
def IsEdgeCell (cols rows : Fin n → Vertex) (p : Fin n × Fin n) : Prop :=
  Adjacent (cols p.1) (rows p.2)

/-- `T` is the tile of the square `s`: the extreme vertices bound one of its two intervals, in
the order of `Square.start` and `Square.stop`, and the middle vertices the other one. -/
def Square.IsTileOf (s : Square) (cols rows : Fin n → Vertex) (T : RectB n) : Prop :=
  (cols T.left = s.start ∧ cols T.right = s.stop ∧ rows T.bottom = s.first ∧
      rows T.top = s.second) ∨
    (cols T.left = s.first ∧ cols T.right = s.second ∧ rows T.bottom = s.start ∧
      rows T.top = s.stop)

/-- An increasing numbering is injective. -/
theorem injective_of_precedes {f : Fin n → Vertex} (hf : ∀ ⦃i j⦄, i < j → Precedes (f i) (f j)) :
    Function.Injective f := by
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd (h ▸ hf h') (Precedes.irrefl _)
  · exact h'
  · exact absurd (h ▸ hf h') (Precedes.irrefl _)

/-- An index in the open interval between two middle vertices numbers a vertex between them. -/
theorem precedes_of_inOpenArc_middle {f : Fin n → Vertex}
    (hf : ∀ ⦃i j⦄, i < j → Precedes (f i) (f j)) {s : Square} {a b i : Fin n}
    (ha : f a = s.first) (hb : f b = s.second) (h : InOpenArc a b i) :
    Precedes s.first (f i) ∧ Precedes (f i) s.second := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨ha ▸ hf h1, hb ▸ hf h2⟩
  · exact absurd (ha ▸ hb ▸ hf h1) s.precedes_first_second.asymm

/-- An index in the open interval between two extreme vertices numbers a vertex in their arc. -/
theorem inExtremeArc_of_inOpenArc {f : Fin n → Vertex}
    (hf : ∀ ⦃i j⦄, i < j → Precedes (f i) (f j)) {s : Square} {a b i : Fin n}
    (ha : f a = s.start) (hb : f b = s.stop) (h : InOpenArc a b i) :
    s.InExtremeArc (f i) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨ha ▸ hf h1, hb ▸ hf h2⟩
  · exact Or.inr ⟨ha ▸ hb ▸ hf h1, Or.inl (ha ▸ hf h2)⟩
  · exact Or.inr ⟨ha ▸ hb ▸ hf h1, Or.inr (hb ▸ hf h2)⟩

namespace Square

variable {s : Square} {T : RectB n}

/-- The corners of the tile of a square are edge cells. -/
theorem IsTileOf.isEdgeCell (hT : s.IsTileOf cols rows T) {p : Fin n × Fin n}
    (hp : IsTileCorner T p) : IsEdgeCell cols rows p := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := s.adjacent
  rcases hT with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [IsEdgeCell, h₁, h₂, h₃, h₄]
  all_goals first
    | exact a₁ | exact a₂ | exact a₃ | exact a₄
    | exact a₁.symm | exact a₂.symm | exact a₃.symm | exact a₄.symm

/-- No edge cell lies inside the tile of a square. -/
theorem IsTileOf.not_inTileBlock (hT : s.IsTileOf cols rows T) (h : IsStraightened cols rows)
    {p : Fin n × Fin n} (hp : IsEdgeCell cols rows p) : ¬ InTileBlock T p := by
  rintro ⟨hc, hr⟩
  rcases hT with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · obtain ⟨hb, hb'⟩ := precedes_of_inOpenArc_middle h.rows_precedes h₃ h₄ hr
    exact s.not_between hb hb' hp (inExtremeArc_of_inOpenArc h.cols_precedes h₁ h₂ hc)
  · obtain ⟨hb, hb'⟩ := precedes_of_inOpenArc_middle h.cols_precedes h₁ h₂ hc
    exact s.not_between hb hb' hp.symm (inExtremeArc_of_inOpenArc h.rows_precedes h₃ h₄ hr)

/-- Two squares whose tiles have the same ends of columns are equal. -/
theorem IsTileOf.eq_of_left_right {s' : Square} {T' : RectB n} (hT : s.IsTileOf cols rows T)
    (hT' : s'.IsTileOf cols rows T') (hl : T.left = T'.left) (hr : T.right = T'.right) :
    s = s' := by
  rcases hT with ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩ <;>
    rcases hT' with ⟨h₁', h₂', -, -⟩ | ⟨h₁', h₂', -, -⟩ <;>
    rw [← hl] at h₁' <;> rw [← hr] at h₂'
  · exact eq_of_start_stop (h₁ ▸ h₁') (h₂ ▸ h₂')
  · exact absurd ⟨h₁ ▸ h₁', h₂ ▸ h₂'⟩ (s.not_start_stop_eq_first_second s')
  · exact absurd ⟨h₁' ▸ h₁, h₂' ▸ h₂⟩ (s'.not_start_stop_eq_first_second s)
  · exact eq_of_first_second (h₁ ▸ h₁') (h₂ ▸ h₂')

/-- Two squares whose tiles have the same ends of rows are equal. -/
theorem IsTileOf.eq_of_bottom_top {s' : Square} {T' : RectB n} (hT : s.IsTileOf cols rows T)
    (hT' : s'.IsTileOf cols rows T') (hl : T.bottom = T'.bottom) (hr : T.top = T'.top) :
    s = s' := by
  rcases hT with ⟨-, -, h₁, h₂⟩ | ⟨-, -, h₁, h₂⟩ <;>
    rcases hT' with ⟨-, -, h₁', h₂'⟩ | ⟨-, -, h₁', h₂'⟩ <;>
    rw [← hl] at h₁' <;> rw [← hr] at h₂'
  · exact eq_of_first_second (h₁ ▸ h₁') (h₂ ▸ h₂')
  · exact absurd ⟨h₁' ▸ h₁, h₂' ▸ h₂⟩ (s'.not_start_stop_eq_first_second s)
  · exact absurd ⟨h₁ ▸ h₁', h₂ ▸ h₂'⟩ (s.not_start_stop_eq_first_second s')
  · exact eq_of_start_stop (h₁ ▸ h₁') (h₂ ▸ h₂')

/-- A square whose extreme vertices number columns and whose middle vertices number rows, or the
other way round, has a tile. -/
theorem exists_isTileOf
    (hs : (s.start ∈ Set.range cols ∧ s.stop ∈ Set.range cols ∧ s.first ∈ Set.range rows ∧
        s.second ∈ Set.range rows) ∨
      (s.first ∈ Set.range cols ∧ s.second ∈ Set.range cols ∧ s.start ∈ Set.range rows ∧
        s.stop ∈ Set.range rows)) :
    ∃ T : RectB n, s.IsTileOf cols rows T := by
  have hne : s.start ≠ s.stop := fun h => by
    have := congrArg Vertex.level h
    have := s.level_start_stop
    omega
  have hne' : s.first ≠ s.second := fun h => Precedes.irrefl _ (h ▸ s.precedes_first_second)
  rcases hs with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  · exact ⟨⟨a, b, c, d, fun e => hne (by rw [← ha, ← hb, e]),
      fun e => hne' (by rw [← hc, ← hd, e])⟩, Or.inl ⟨ha, hb, hc, hd⟩⟩
  · exact ⟨⟨a, b, c, d, fun e => hne' (by rw [← ha, ← hb, e]),
      fun e => hne (by rw [← hc, ← hd, e])⟩, Or.inr ⟨ha, hb, hc, hd⟩⟩

end Square

variable {ι : Type*} {T : ι → RectB n} {sq : ι → Square}

/-- No corner of a tile of a square lies inside another one. -/
theorem not_inTileBlock_corner (h : IsStraightened cols rows)
    (hT : ∀ t, (sq t).IsTileOf cols rows (T t)) (t t' : ι) (p : Fin n × Fin n)
    (hp : IsTileCorner (T t') p) : ¬ InTileBlock (T t) p :=
  (hT t).not_inTileBlock h ((hT t').isEdgeCell hp)

/-- Squares form tiles with free interiors over every set of edge cells. -/
theorem blocksFree (h : IsStraightened cols rows) (hT : ∀ t, (sq t).IsTileOf cols rows (T t))
    {Q : Set (Fin n × Fin n)} (hQ : ∀ p ∈ Q, IsEdgeCell cols rows p) : BlocksFree Q T := by
  refine fun t p hp => ⟨fun hq => (hT t).not_inTileBlock h (hQ p hq) hp, ?_⟩
  rintro ⟨t', ht'⟩
  exact not_inTileBlock_corner h hT t t' p ht' hp

/-- A cyclic interval open at its start determines its ends. -/
theorem inTileArc_eq_iff {a b a' b' : Fin n} (hab : a ≠ b) (hab' : a' ≠ b')
    (h : ∀ i, InTileArc a b i ↔ InTileArc a' b' i) : a = a' ∧ b = b' := by
  have h₁ := h a
  have h₂ := h b
  have h₃ := h a'
  have h₄ := h b'
  unfold InTileArc InOpenArc at *
  omega

/-- Tiles of different squares differ in both intervals. -/
theorem tileU_ne_and_tileV_ne (hT : ∀ t, (sq t).IsTileOf cols rows (T t))
    (hsq : Function.Injective sq) {a b : ι} (hab : a ≠ b) :
    tileU (T a) ≠ tileU (T b) ∧ tileV (T a) ≠ tileV (T b) := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := inTileArc_eq_iff (T a).left_ne_right (T b).left_ne_right fun i => by
      simpa [tileU] using Finset.ext_iff.1 h i
    exact hab (hsq ((hT a).eq_of_left_right (hT b) h₁ h₂))
  · intro h
    obtain ⟨h₁, h₂⟩ := inTileArc_eq_iff (T a).bottom_ne_top (T b).bottom_ne_top fun i => by
      simpa [tileV] using Finset.ext_iff.1 h i
    exact hab (hsq ((hT a).eq_of_bottom_top (hT b) h₁ h₂))

/-- The signed count of the states of a family of squares is its bordered determinant. -/
theorem sum_sign_squares_eq_det [Fintype ι] [DecidableEq ι] (h : IsStraightened cols rows)
    (hT : ∀ t, (sq t).IsTileOf cols rows (T t)) (hsq : Function.Injective sq) (P : Finset ι) :
    ∑ x ∈ Finset.univ.filter
        (fun x => ∀ t, (tileColumns (T t) x).card = if t ∈ P then 1 else 0),
      (Equiv.Perm.sign x : ℤ) =
      (-1) ^ P.card * (TileDet.bordered (fun t => tileU (T t)) (fun t => tileV (T t))
        (TileCrosses T) Finset.univ P).det :=
  sum_sign_tiles_eq_det (not_inTileBlock_corner h hT)
    (fun _ _ _ hab _ _ => tileU_ne_and_tileV_ne hT hsq hab) P

end Grid.Cubical
