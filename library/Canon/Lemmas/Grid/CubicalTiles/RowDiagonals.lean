/-
Lemmas only: for squares of the cubical lattice, exactness on the complex of row diagonals makes
the bordered determinant non-zero.
-/
import Canon.Lemmas.Grid.CubicalTiles.Curve
import Canon.Lemmas.Grid.CubicalTiles.Star
import Canon.Lemmas.Grid.TileSurface.KernelCochain

/-!
# The row diagonals of lattice squares

Join the two odd vertices of every square; the three edges at the neighbours of an even vertex in
one octant form a triangle.  Double the edges of the squares of the sheets, the copy `true` being
seen from the side `Grid.Cubical.Square.sideSign`, and let every triangle take the copy of its
side.  If every closed cochain on this complex that vanishes on the negative copies is the
coboundary of a function vanishing at the rows of the diagram, the bordered determinant of the
tiles is not zero (`Grid.Cubical.det_bordered_ne_zero_of_rowDiagonals`).
-/

open Finset

namespace Grid.Cubical

/-- The four vertices of the square lie in `B`. -/
def Square.InRegion (B : Finset Vertex) (s : Square) : Prop :=
  s.start ∈ B ∧ s.stop ∈ B ∧ s.first ∈ B ∧ s.second ∈ B

namespace Square

variable (s : Square)

/-- The ends of the column diagonal are even, those of the row diagonal odd. -/
theorem level_ends : s.colStart.level % 2 = 0 ∧ s.colStop.level % 2 = 0 ∧
    s.rowStart.level % 2 = 1 ∧ s.rowStop.level % 2 = 1 := by
  obtain ⟨h₁, h₂⟩ := s.level_first_second
  have h := s.level_start_stop
  unfold colStart colStop rowStart rowStop
  split_ifs <;> omega

/-- The ends of the diagonals are the four vertices. -/
theorem InRegion.ends {B : Finset Vertex} {s : Square} (h : s.InRegion B) :
    s.colStart ∈ B ∧ s.colStop ∈ B ∧ s.rowStart ∈ B ∧ s.rowStop ∈ B := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  unfold colStart colStop rowStart rowStop
  split_ifs <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- In a bipartite numbering the tile of a square runs between the ends of its diagonals. -/
theorem IsTileOf.ends {n : ℕ} {cols rows : Fin n → Vertex} {s : Square} {T : RectB n}
    (hT : s.IsTileOf cols rows T) (hp : IsBipartite cols rows) :
    cols T.left = s.colStart ∧ cols T.right = s.colStop ∧ rows T.bottom = s.rowStart ∧
      rows T.top = s.rowStop := by
  have hl := hp.cols_level T.left
  have e := s.level_start_stop
  obtain ⟨e₁, -⟩ := s.level_first_second
  unfold colStart colStop rowStart rowStop
  rcases hT with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;> rw [h₁] at hl <;>
    split_ifs <;> first | exact ⟨h₁, h₂, h₃, h₄⟩ | omega

/-- A square with a diagonal at an even vertex is one of the squares at it. -/
theorem exists_eq_squareAt {a : Vertex} (h : s.colStart = a ∨ s.colStop = a) :
    ∃ i j, s = squareAt a s.plane i j := by
  have ha : a = s.base ∨ a = s.top ∨ a = s.middle₁ ∨ a = s.middle₂ := by
    unfold colStart colStop start stop first second at h
    rcases h with rfl | rfl <;> split_ifs <;> simp
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨true, true, by cases p <;> simp [squareAt]⟩
  · exact ⟨false, false, by cases p <;> simp [squareAt, top]⟩
  · exact ⟨false, true, by cases p <;> simp [squareAt, middle₁]⟩
  · exact ⟨true, false, by cases p <;> simp [squareAt, middle₂]⟩

end Square

variable {n : ℕ} {cols rows : Fin n → Vertex} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → RectB n} {sq : ι → Square}

open Classical in
/-- **Exactness on the row diagonals.**  Tiles of squares in a finite region `B` whose row
diagonals connect the rows of the diagram have a non-zero bordered determinant as soon as every
closed cochain on the doubled row diagonals that vanishes on the negative copies is the coboundary
of a function vanishing on these rows. -/
theorem det_bordered_ne_zero_of_rowDiagonals (h : IsStraightened cols rows)
    (hp : IsBipartite cols rows) (hT : ∀ t, (sq t).IsTileOf cols rows (T t))
    (hsq : Function.Injective sq) (P : Finset ι) (B : Finset Vertex)
    (hcols : ∀ i, cols i ∈ B) (hrows : ∀ i, rows i ∈ B)
    (hconn : ∀ F : Vertex → ℚ, (∀ s : Square, s.InRegion B → F s.rowStop = F s.rowStart) →
      ∀ i j, F (rows i) = F (rows j))
    (hexact : ∀ g : Square → Bool → ℚ,
      (∀ s : Square, s.InRegion B → s ∉ Set.range sq → g s true = g s false) →
      (∀ a : Vertex, a.level % 2 = 0 → ∀ o : Octant, (∀ k, (octantSquare a o k).InRegion B) →
        ∑ k, (octantSign a o k : ℚ) * g (octantSquare a o k) (octantSide a o k) = 0) →
      (∀ t, g (sq t) (decide (t ∉ P)) = 0) →
      ∃ F : Vertex → ℚ, (∀ s : Square, s.InRegion B → ∀ c, g s c = F s.rowStop - F s.rowStart) ∧
        ∀ j, F (rows j) = 0) :
    (TileDet.bordered (fun t => tileU (T t)) (fun t => tileV (T t)) (TileCrosses T) univ P).det
      ≠ 0 := by
  obtain ⟨pos, hpos, hrange⟩ := exists_numbering B rfl
  have hinj := injective_of_precedes hpos
  have hiff : ∀ i j, Precedes (pos i) (pos j) ↔ i < j := by
    refine fun i j => ⟨fun hij => ?_, fun hij => hpos hij⟩
    rcases lt_trichotomy i j with h' | rfl | h'
    exacts [h', absurd hij (Precedes.irrefl _), absurd hij (hpos h').asymm]
  have hbet : ∀ u v w, InOpenArc u v w ↔ Between (pos u) (pos v) (pos w) := fun u v w => by
    simp only [InOpenArc, Between, hiff]
  have hnest : ∀ p q r t, ArcNested p q r t ↔ Nested (pos p) (pos q) (pos r) (pos t) :=
    fun p q r t => by simp only [ArcNested, Nested, hbet, hinj.eq_iff]
  have hmem : ∀ v ∈ B, ∃ i, pos i = v := fun v hv => by rwa [← mem_coe, ← hrange] at hv
  let S := {s : Square // s.InRegion B}
  choose idx hidx using hmem
  have hne : ∀ u v hu hv, u ≠ v → idx u hu ≠ idx v hv := fun u v hu hv huv e =>
    huv (by rw [← hidx u hu, ← hidx v hv, e])
  have hd : ∀ s : Square, s.colStart ≠ s.colStop ∧ s.rowStart ≠ s.rowStop := by
    intro s
    have h₁ : s.start ≠ s.stop := fun e => by
      have := congrArg Vertex.level e
      have := s.level_start_stop
      omega
    have h₂ : s.first ≠ s.second := fun e => Precedes.irrefl _ (e ▸ s.precedes_first_second)
    unfold Square.colStart Square.colStop Square.rowStart Square.rowStop
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  let R : S → RectB B.card := fun s =>
    ⟨idx _ s.2.ends.1, idx _ s.2.ends.2.1, idx _ s.2.ends.2.2.1, idx _ s.2.ends.2.2.2,
      hne _ _ _ _ (hd s.1).1, hne _ _ _ _ (hd s.1).2⟩
  have hR : ∀ s : S, pos (R s).left = s.1.colStart ∧ pos (R s).right = s.1.colStop ∧
      pos (R s).bottom = s.1.rowStart ∧ pos (R s).top = s.1.rowStop := fun s =>
    ⟨hidx _ _, hidx _ _, hidx _ _, hidx _ _⟩
  have hstr : IsStraightened pos pos := ⟨hpos, hpos⟩
  have hRT : ∀ s : S, s.1.IsTileOf pos pos (R s) := by
    intro s
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hR s
    simp only [Square.colStart, Square.colStop, Square.rowStart, Square.rowStop] at h₁ h₂ h₃ h₄
    by_cases he : s.1.base.level % 2 = 0
    · rw [if_pos he] at h₁ h₂ h₃ h₄
      exact Or.inl ⟨h₁, h₂, h₃, h₄⟩
    · rw [if_neg he] at h₁ h₂ h₃ h₄
      exact Or.inr ⟨h₁, h₂, h₃, h₄⟩
  have hsR : ∀ t, (sq t).InRegion B := by
    intro t
    rcases hT t with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · exact ⟨h₁ ▸ hcols _, h₂ ▸ hcols _, h₃ ▸ hrows _, h₄ ▸ hrows _⟩
    · exact ⟨h₃ ▸ hrows _, h₄ ▸ hrows _, h₁ ▸ hcols _, h₂ ▸ hcols _⟩
  let em : ι ↪ S := ⟨fun t => ⟨sq t, hsR t⟩, fun t t' e => hsq (congrArg Subtype.val e)⟩
  have hφ : StrictMono fun i => idx (cols i) (hcols i) := fun i j hij =>
    (hiff _ _).1 (by rw [hidx, hidx]; exact h.cols_precedes hij)
  have hψ : StrictMono fun i => idx (rows i) (hrows i) := fun i j hij =>
    (hiff _ _).1 (by rw [hidx, hidx]; exact h.rows_precedes hij)
  let Δ := {q : Vertex × Octant // q.1.level % 2 = 0 ∧ q.1 ∈ B ∧
    ∀ k, (octantSquare q.1 q.2 k).InRegion B}
  have hrow : ∀ (q : Δ) (k : Fin 3), octantRow q.1.1 q.1.2 k ∈ B := fun q k => by
    rcases (octantSquare_ends q.2.1 q.1.2 k).2 with ⟨-, h₁, -⟩ | ⟨-, h₁, -⟩
    exacts [h₁ ▸ (q.2.2.2 k).ends.2.2.1, h₁ ▸ (q.2.2.2 k).ends.2.2.2]
  have heq : ∀ u v hu hv, idx u hu = idx v hv ↔ u = v := fun u v hu hv =>
    ⟨fun e => by rw [← hidx u hu, ← hidx v hv, e], fun e => by subst e; rfl⟩
  let tri : Δ → RowTriangle R := fun q =>
    { col := idx q.1.1 q.2.2.1
      row := fun k => idx (octantRow q.1.1 q.1.2 k) (hrow q k)
      tile := fun k => ⟨octantSquare q.1.1 q.1.2 k, q.2.2.2 k⟩
      sign := octantSign q.1.1 q.1.2
      side := octantSide q.1.1 q.1.2
      atLeft := octantAtLeft q.1.1 q.1.2
      col_mem := fun k => by
        simp only [R, heq]
        exact (octantSquare_ends q.2.1 q.1.2 k).1
      ends := fun k => by
        simp only [R, heq]
        exact (octantSquare_ends q.2.1 q.1.2 k).2
      atColumn := fun t ht => by
        simp only [R, heq] at ht
        obtain ⟨i, j, hij⟩ := Square.exists_eq_squareAt t.1 ht
        have hloc : LocalIdentity q.1.1 q.1.2 t.1 := hij ▸ localIdentity q.2.1 q.1.2 _ i j
        have hcross : ∀ s : S, CrossesAtEnd R (idx q.1.1 q.2.2.1) s t ↔
            CrossesAt q.1.1 s.1 t.1 := fun s => by
          have e : s = t ↔ s.1 = t.1 := ⟨congrArg Subtype.val, Subtype.ext⟩
          simp only [CrossesAtEnd, CrossesAt, hnest, R, hidx, heq, ne_eq, e]
        have hwrap : ∀ s : S, tileWrap (R s).bottom (R s).top =
            if Precedes s.1.rowStop s.1.rowStart then 1 else 0 := fun s => by
          simp only [tileWrap, ← hiff, R, hidx]
        have e : ∀ s : S, s = t ↔ s.1 = t.1 := fun s => ⟨congrArg Subtype.val, Subtype.ext⟩
        simp only [windingSum, hcross, hwrap, e]
        simp only [R, heq]
        exact hloc }
  refine det_bordered_ne_zero_of_exact P hφ hψ (fun s t p hpc => not_inTileBlock_corner hstr hRT s t p hpc)
    (fun s t hl hr => Subtype.ext ((hRT s).eq_of_left_right (hRT t) hl hr))
    (fun s t hl hr => Subtype.ext ((hRT s).eq_of_bottom_top (hRT t) hl hr)) em ?_ ?_ tri ?_
  · intro t
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hT t).ends hp
    simp only [R, em, heq]
    exact ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm⟩
  · intro F hF i j
    have := hconn (fun v => if hv : v ∈ B then F (idx v hv) else 0) (fun s hs => by
      simp only [dif_pos hs.ends.2.2.1, dif_pos hs.ends.2.2.2]
      exact hF ⟨s, hs⟩) i j
    simpa [hrows i, hrows j] using this
  · intro g hsym hclosed hneg
    obtain ⟨F, hF, hF0⟩ := hexact
      (fun s c => if hs : s.InRegion B then g ⟨s, hs⟩ c else 0)
      (fun s hs hns => by
        simp only [dif_pos hs]
        exact hsym _ fun ⟨t, ht⟩ => hns ⟨t, congrArg Subtype.val ht⟩)
      (fun a ha o ho => by
        have haB : a ∈ B := by
          rcases (octantSquare_ends ha o 0).1 with e | e
          exacts [e ▸ (ho 0).ends.1, e ▸ (ho 0).ends.2.1]
        refine Eq.trans (sum_congr rfl fun k _ => ?_) (hclosed ⟨(a, o), ha, haB, ho⟩)
        simp only [dif_pos (ho k)]
        rfl)
      (fun t => by
        simp only [dif_pos (hsR t)]
        exact hneg t)
    refine ⟨fun c => F (pos c), fun s c => ?_, fun j => ?_⟩
    · simp only [R, hidx]
      rw [← hF s.1 s.2 c, dif_pos s.2]
    · simp only [hidx]
      exact hF0 j

end Grid.Cubical
