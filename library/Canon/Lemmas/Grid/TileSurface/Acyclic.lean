/-
Lemmas only: grid states with two points in one tile form exact complexes.
-/
import Canon.Lemmas.Grid.TileSurface.AvoidingComplex
import Canon.Lemmas.Grid.TileSurface.LowPair
import Canon.Lemmas.Grid.TileSurface.MatchingAcyclic
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# States with two points in a tile are cancelled

Let `Q` be a set of cells with all decorations and let tiles be given whose interiors contain
neither a cell of `Q` nor a corner of a tile.  A function `Ψ` on the states is a *corner drop*
(`Grid.IsCornerDrop`) if it keeps its value along the rectangles avoiding `Q` and the corners and
falls along the other rectangles avoiding `Q`.  Within a level of `Ψ`, a state with two points in
a tile is cancelled against the exchange of the two lowest points in that tile, so a set of such
states is exact modulo the states below it
(`Grid.Diagram.exists_boundary_mod_of_crowded`).

A family of signed tiles is a *tiled surface* of a diagram (`Grid.Diagram.IsTiling`) when the
signed sum of its corners is `X - O` and no interior contains a decoration or a corner; so a
bidegree all of whose states have two points in some tile has no tilde homology
(`Grid.Diagram.IsTiling.subsingleton_gridHomology`).
-/

open Finsupp

namespace Grid

variable {n : ℕ}

/-- The cell `p` lies in the interior of the tile `T`. -/
def InTileBlock (T : RectB n) (p : Fin n × Fin n) : Prop :=
  InOpenArc T.left T.right p.1 ∧ InOpenArc T.bottom T.top p.2

/-- The cell `p` is one of the four corners of the tile `T`. -/
def IsTileCorner (T : RectB n) (p : Fin n × Fin n) : Prop :=
  p = (T.left, T.bottom) ∨ p = (T.right, T.top) ∨ p = (T.left, T.top) ∨ p = (T.right, T.bottom)

/-- The corner cells of a family of tiles. -/
def cornerCells {ι : Type*} (T : ι → RectB n) : Set (Fin n × Fin n) :=
  {p | ∃ t, IsTileCorner (T t) p}

/-- No cell of `Q` and no corner of a tile lies inside a tile. -/
def BlocksFree {ι : Type*} (Q : Set (Fin n × Fin n)) (T : ι → RectB n) : Prop :=
  ∀ t p, InTileBlock (T t) p → p ∉ Q ∧ p ∉ cornerCells T

/-- The function `Ψ` keeps its value along the rectangles avoiding `Q` and the corners of the
tiles and falls along the other rectangles avoiding `Q`. -/
def IsCornerDrop {ι : Type*} (Q : Set (Fin n × Fin n)) (T : ι → RectB n)
    (Ψ : Equiv.Perm (Fin n) → ℤ) : Prop :=
  ∀ r : EmptyRectB n, r.rect.Avoids Q →
    (r.rect.Avoids (cornerCells T) → Ψ r.tgt = Ψ r.src) ∧
      (¬ r.rect.Avoids (cornerCells T) → Ψ r.tgt < Ψ r.src)

namespace Diagram

/-- The signed tiles `T`, `σ` form a tiled surface of the diagram `G`: the interiors of the tiles
contain no decoration and no corner, and the signed corners add up to `X - O`. -/
structure IsTiling (G : Diagram n) {ι : Type*} [Fintype ι] (T : ι → RectB n) (σ : ι → ℤˣ) :
    Prop where
  /-- No `X` lies inside a tile. -/
  block_X : ∀ t i, ¬ InTileBlock (T t) (i, G.X i)
  /-- No `O` lies inside a tile. -/
  block_O : ∀ t i, ¬ InTileBlock (T t) (i, G.O i)
  /-- No corner lies inside a tile. -/
  block_corner : ∀ t t' p, IsTileCorner (T t') p → ¬ InTileBlock (T t) p
  /-- The signed corners add up to `X - O`. -/
  corners : ∀ p : Fin n × Fin n, ∑ t, (σ t : ℤ) * cornerChain (T t) p =
    (if G.X p.1 = p.2 then 1 else 0) - (if G.O p.1 = p.2 then 1 else 0)

end Diagram

/-- The state `x` has two points inside one of the tiles. -/
def IsCrowded {ι : Type*} (T : ι → RectB n) (x : Equiv.Perm (Fin n)) : Prop :=
  ∃ t, 2 ≤ (tileColumns (T t) x).card

open Classical in
/-- A tile that, if possible, has two points, chosen from the numbers of points in the tiles. -/
noncomputable def crowdedTile {ι : Type*} [Nonempty ι] (v : ι → ℕ) : ι :=
  if h : ∃ t, 2 ≤ v t then h.choose else Classical.arbitrary ι

/-- A crowded state has two points in its chosen tile. -/
theorem two_le_crowdedTile {ι : Type*} [Nonempty ι] {T : ι → RectB n} {x : Equiv.Perm (Fin n)}
    (h : IsCrowded T x) :
    2 ≤ (tileColumns (T (crowdedTile fun t => (tileColumns (T t) x).card)) x).card := by
  have h' : ∃ t, 2 ≤ (tileColumns (T t) x).card := h
  rw [crowdedTile, dif_pos h']
  exact h'.choose_spec

/-- A rectangle avoiding all corners keeps the numbers of points in the tiles. -/
theorem EmptyRectB.card_tileColumns_eq {ι : Type*} {T : ι → RectB n} (r : EmptyRectB n)
    (h : r.rect.Avoids (cornerCells T)) (t : ι) :
    (tileColumns (T t) r.tgt).card = (tileColumns (T t) r.src).card := by
  have e := r.tileCount_src_sub_tgt (T t)
  rw [cornerSum, h _ ⟨t, Or.inl rfl⟩, h _ ⟨t, Or.inr (Or.inl rfl)⟩,
    h _ ⟨t, Or.inr (Or.inr (Or.inl rfl))⟩, h _ ⟨t, Or.inr (Or.inr (Or.inr rfl))⟩] at e
  omega

/-- A rectangle avoiding all corners keeps being crowded. -/
theorem EmptyRectB.isCrowded_iff {ι : Type*} {T : ι → RectB n} (r : EmptyRectB n)
    (h : r.rect.Avoids (cornerCells T)) : IsCrowded T r.tgt ↔ IsCrowded T r.src := by
  simp only [IsCrowded, r.card_tileColumns_eq h]

namespace Diagram

variable {G : Diagram n} {ι : Type*} {T : ι → RectB n} {Q : Set (Fin n × Fin n)}

open Classical in
/-- The weight that detects the cells outside the interior of a tile. -/
noncomputable def outsideWeight (T : RectB n) (p : Fin n × Fin n) : ℤ :=
  if InTileBlock T p then 0 else 1

/-- The weight that detects the cells at or above a row, counted upwards from the bottom of a
tile. -/
def aboveWeight (T : RectB n) (ρ : Fin n) (p : Fin n × Fin n) : ℤ :=
  if arcPos T.bottom ρ ≤ arcPos T.bottom p.2 then 1 else 0

variable (G) in
/-- A potential of a weight. -/
noncomputable def potential (hG : ∀ i j, G.comp i = G.comp j) (w : Fin n × Fin n → ℤ) :
    Equiv.Perm (Fin n) → ℤ :=
  (G.exists_potential hG w).choose

/-- The drop of a potential across a rectangle without decorations. -/
theorem potential_src_sub_tgt (hG : ∀ i j, G.comp i = G.comp j) (w : Fin n × Fin n → ℤ)
    (r : EmptyRectB n) (hX : ∀ i, r.rect.chain (i, G.X i) = 0)
    (hO : ∀ i, r.rect.chain (i, G.O i) = 0) :
    G.potential hG w r.src - G.potential hG w r.tgt = ∑ p, r.rect.chain p * w p :=
  (G.exists_potential hG w).choose_spec r hX hO

/-- A potential of a nonnegative weight does not rise across a rectangle without decorations, and
stays only if the rectangle avoids the support of the weight. -/
theorem potential_tgt_lt_or_eq (hG : ∀ i j, G.comp i = G.comp j) {w : Fin n × Fin n → ℤ}
    (hw : ∀ p, 0 ≤ w p) (r : EmptyRectB n) (hX : ∀ i, r.rect.chain (i, G.X i) = 0)
    (hO : ∀ i, r.rect.chain (i, G.O i) = 0) :
    G.potential hG w r.tgt < G.potential hG w r.src ∨
      (G.potential hG w r.tgt = G.potential hG w r.src ∧
        ∀ p, r.rect.chain p ≠ 0 → w p = 0) := by
  have h := potential_src_sub_tgt hG w r hX hO
  have hterm : ∀ p, 0 ≤ r.rect.chain p * w p := fun p =>
    mul_nonneg (r.rect.chain_nonneg p) (hw p)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hterm p) with h0 | h0
  · refine Or.inr ⟨by omega, fun p hp => ?_⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hterm p).1 h0.symm p (Finset.mem_univ p)
    exact (mul_eq_zero.1 this).resolve_left hp
  · exact Or.inl (by omega)

/-- A potential is unchanged across a rectangle avoiding the support of its weight. -/
theorem potential_tgt_eq (hG : ∀ i j, G.comp i = G.comp j) {w : Fin n × Fin n → ℤ}
    (r : EmptyRectB n) (hX : ∀ i, r.rect.chain (i, G.X i) = 0)
    (hO : ∀ i, r.rect.chain (i, G.O i) = 0) (h : ∀ p, r.rect.chain p ≠ 0 → w p = 0) :
    G.potential hG w r.tgt = G.potential hG w r.src := by
  have h1 := potential_src_sub_tgt hG w r hX hO
  rw [Finset.sum_eq_zero fun p _ => ?_] at h1
  · omega
  · by_cases hp : r.rect.chain p = 0
    · rw [hp, zero_mul]
    · rw [h p hp, mul_zero]

variable [Nonempty ι]

/-- The chosen tile of a state. -/
noncomputable def tileOf (T : ι → RectB n) (x : Equiv.Perm (Fin n)) : RectB n :=
  T (crowdedTile fun t => (tileColumns (T t) x).card)

open Classical in
/-- The row of the second lowest point in the chosen tile, for a crowded state. -/
noncomputable def secondRow (T : ι → RectB n) (x : Equiv.Perm (Fin n)) : Fin n :=
  if h : IsCrowded T x then x (exists_isLowPair (two_le_crowdedTile h)).choose_spec.choose
  else (T (Classical.arbitrary ι)).left

/-- The second row is that of any second lowest point in the chosen tile. -/
theorem secondRow_eq {x : Equiv.Perm (Fin n)} (h : IsCrowded T x) {k₁ k₂ : Fin n}
    (hp : IsLowPair (tileOf T x) x k₁ k₂) : secondRow T x = x k₂ := by
  rw [secondRow, dif_pos h]
  exact congrArg x
    ((exists_isLowPair (two_le_crowdedTile h)).choose_spec.choose_spec.eq hp).2

variable (G) in
/-- The key that orders the states. -/
noncomputable def tileKey (hG : ∀ i j, G.comp i = G.comp j) (T : ι → RectB n)
    (Ψ : Equiv.Perm (Fin n) → ℤ) (x : Equiv.Perm (Fin n)) : ℤ ×ₗ (ℤ ×ₗ ℤ) :=
  toLex (Ψ x,
    toLex (G.potential hG (outsideWeight (tileOf T x)) x,
      G.potential hG (aboveWeight (tileOf T x) (secondRow T x)) x))

variable {Ψ : Equiv.Perm (Fin n) → ℤ}

/-- Across a rectangle avoiding `Q` from a crowded state the key drops, or the rectangle joins the
two lowest points of the chosen tile, the lower one on the left. -/
theorem tileKey_tgt_lt_or (hG : ∀ i j, G.comp i = G.comp j) (hQ : G.ContainsMarks Q)
    (hΨ : IsCornerDrop Q T Ψ) (r : EmptyRectB n) (hr : r.rect.Avoids Q)
    (hcr : IsCrowded T r.src) :
    G.tileKey hG T Ψ r.tgt < G.tileKey hG T Ψ r.src ∨
      ∀ k₁ k₂, IsLowPair (tileOf T r.src) r.src k₁ k₂ → r.rect.left = k₁ ∧ r.rect.right = k₂ ∧
        arcPos (tileOf T r.src).left k₁ < arcPos (tileOf T r.src).left k₂ := by
  have hX : ∀ i, r.rect.chain (i, G.X i) = 0 := fun i => hr _ (hQ i).1
  have hO : ∀ i, r.rect.chain (i, G.O i) = 0 := fun i => hr _ (hQ i).2
  by_cases hc₁ : r.rect.Avoids (cornerCells T)
  swap
  · exact Or.inl (Prod.Lex.toLex_lt_toLex.2 (Or.inl ((hΨ r hr).2 hc₁)))
  have h₁ := (hΨ r hr).1 hc₁
  have hv : (fun t => (tileColumns (T t) r.tgt).card) = fun t => (tileColumns (T t) r.src).card :=
    funext (r.card_tileColumns_eq hc₁)
  have htile : tileOf T r.tgt = tileOf T r.src := by unfold tileOf; rw [hv]
  have hw₂ : ∀ p, 0 ≤ outsideWeight (tileOf T r.src) p := fun p => by
    unfold outsideWeight; split_ifs <;> norm_num
  rcases potential_tgt_lt_or_eq hG hw₂ r hX hO with h | ⟨h₂, hc₂⟩
  · refine Or.inl (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h₁, Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)⟩))
    rw [htile]
    exact h
  obtain ⟨k₁, k₂, hp⟩ := exists_isLowPair (T := tileOf T r.src) (two_le_crowdedTile hcr)
  have hblock : ∀ p, r.rect.chain p ≠ 0 → InTileBlock (tileOf T r.src) p := fun p hp => by
    by_contra hb
    have := hc₂ p hp
    rw [outsideWeight, if_neg hb] at this
    exact one_ne_zero this
  have hL : InArc r.rect.left r.rect.right r.rect.left := by
    have := r.rect.left_ne_right; unfold InArc; omega
  have hB : InArc r.rect.bottom r.rect.top r.rect.bottom := by
    have := r.rect.bottom_ne_top; unfold InArc; omega
  have hcol : ∀ i, InArc r.rect.left r.rect.right i →
      InOpenArc (tileOf T r.src).left (tileOf T r.src).right i := fun i hi => by
    refine (hblock (i, r.rect.bottom) ?_).1
    simp [RectB.chain, hi, hB]
  have hrow : ∀ j, InArc r.rect.bottom r.rect.top j →
      InOpenArc (tileOf T r.src).bottom (tileOf T r.src).top j := fun j hj => by
    refine (hblock (r.rect.left, j) ?_).2
    simp [RectB.chain, hL, hj]
  obtain ⟨hmL, hmR, hLR, -⟩ := r.ends_inside hcol hrow
  have hsec : secondRow T r.tgt = secondRow T r.src := by
    have hp' : IsLowPair (tileOf T r.tgt) r.tgt (Equiv.swap r.rect.left r.rect.right k₁)
        (Equiv.swap r.rect.left r.rect.right k₂) := by
      rw [htile, r.tgt_eq]
      exact hp.mul_swap hmL hmR
    have hcr' : IsCrowded T r.tgt := (r.isCrowded_iff hc₁).2 hcr
    rw [secondRow_eq hcr' hp', secondRow_eq hcr hp, r.tgt_eq, Equiv.Perm.mul_apply,
      Equiv.swap_apply_self]
  have hw₃ : ∀ p, 0 ≤ aboveWeight (tileOf T r.src) (secondRow T r.src) p := fun p => by
    unfold aboveWeight; split_ifs <;> norm_num
  rcases potential_tgt_lt_or_eq hG hw₃ r hX hO with h | ⟨h₃, hc₃⟩
  · refine Or.inl (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h₁, Prod.Lex.toLex_lt_toLex.2 (Or.inr ?_)⟩))
    rw [htile, hsec]
    exact ⟨h₂, h⟩
  refine Or.inr fun a b hab => ?_
  suffices e : r.rect.left = a ∧ r.rect.right = b from
    ⟨e.1, e.2, e.1 ▸ e.2 ▸ hLR⟩
  refine r.eq_pair_of_inside hab hcol hrow fun j hj => ?_
  have := hc₃ (r.rect.left, j) (by simp [RectB.chain, hL, hj])
  rw [aboveWeight, secondRow_eq hcr hab] at this
  split_ifs at this with hle
  · omega
  · exact not_le.1 hle

/-- The rectangle between the two lowest points of the chosen tile avoids `Q` and the corners,
keeps the key and leads to a crowded state with the same two lowest rows. -/
theorem pair_rectangle (hG : ∀ i j, G.comp i = G.comp j) (hQ : G.ContainsMarks Q)
    (hT : BlocksFree Q T) (hΨ : IsCornerDrop Q T Ψ) {x : Equiv.Perm (Fin n)}
    (hcr : IsCrowded T x) {k₁ k₂ : Fin n} (hp : IsLowPair (tileOf T x) x k₁ k₂)
    (hlt : arcPos (tileOf T x).left k₁ < arcPos (tileOf T x).left k₂) :
    ∃ r : EmptyRectB n, r.rect.Avoids Q ∧ r.rect.Avoids (cornerCells T) ∧ r.src = x ∧
      r.tgt = x * Equiv.swap k₁ k₂ ∧ r.rect.left = k₁ ∧ r.rect.right = k₂ ∧
      IsCrowded T r.tgt ∧ tileOf T r.tgt = tileOf T x ∧
      IsLowPair (tileOf T r.tgt) r.tgt k₂ k₁ ∧ G.tileKey hG T Ψ r.tgt = G.tileKey hG T Ψ x := by
  set r := EmptyRectB.ofCols x k₁ k₂ hp.ne (hp.emptyAt hlt) with hr
  have hin : ∀ p, r.rect.chain p ≠ 0 → InTileBlock (tileOf T x) p ∧
      arcPos (tileOf T x).bottom p.2 < arcPos (tileOf T x).bottom (x k₂) := by
    intro p hp'
    rw [hr, EmptyRectB.chain_ofCols] at hp'
    by_cases hc : InArc k₁ k₂ p.1 ∧ InArc (x k₁) (x k₂) p.2
    · obtain ⟨e1, e2, e3⟩ := hp.chain_cases hlt hc.1 hc.2
      exact ⟨⟨e1, e2⟩, e3⟩
    · rw [if_neg hc] at hp'
      exact absurd rfl hp'
  have hrQ : r.rect.Avoids Q := fun p hp' => by
    by_contra h
    exact (hT _ p (hin p h).1).1 hp'
  have hc₁ : r.rect.Avoids (cornerCells T) := fun p hp' => by
    by_contra h
    exact (hT _ p (hin p h).1).2 hp'
  have hX : ∀ i, r.rect.chain (i, G.X i) = 0 := fun i => hrQ _ (hQ i).1
  have hO : ∀ i, r.rect.chain (i, G.O i) = 0 := fun i => hrQ _ (hQ i).2
  have hv : (fun t => (tileColumns (T t) r.tgt).card) = fun t => (tileColumns (T t) x).card :=
    funext (r.card_tileColumns_eq hc₁)
  have htile : tileOf T r.tgt = tileOf T x := by unfold tileOf; rw [hv]
  have hcr' : IsCrowded T r.tgt := (r.isCrowded_iff hc₁).2 hcr
  have hp' : IsLowPair (tileOf T r.tgt) r.tgt k₂ k₁ := by
    rw [htile]
    have := hp.mul_swap hp.1 hp.2.1
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
  refine ⟨r, hrQ, hc₁, rfl, rfl, rfl, rfl, hcr', htile, hp', ?_⟩
  have hsec : secondRow T r.tgt = secondRow T x := by
    rw [secondRow_eq hcr' hp', secondRow_eq hcr hp]
    exact mul_swap_apply_left x k₁ k₂
  unfold tileKey
  rw [htile, hsec, (hΨ r hrQ).1 hc₁,
    potential_tgt_eq hG r hX hO (fun p h => by rw [outsideWeight, if_pos (hin p h).1]),
    potential_tgt_eq hG r hX hO (fun p h => by
      rw [aboveWeight, secondRow_eq hcr hp, if_neg (not_le.2 (hin p h).2)])]
  rfl

variable (k : Type*) [CommRing k]

open Classical in
/-- The candidate null-homotopy on the states of `B`: if the lowest point of the chosen tile is on
the right, the state at the start of the rectangle between the two lowest points, with its
sign. -/
noncomputable def partner (T : ι → RectB n) (S : EmptyRectB n → ℤˣ)
    (B : Set (Equiv.Perm (Fin n))) (x : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) →₀ k :=
  if x ∈ B then
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.tgt = x ∧
        IsLowPair (tileOf T x) x r.rect.right r.rect.left ∧
        arcPos (tileOf T x).left r.rect.left < arcPos (tileOf T x).left r.rect.right),
      single r.src ((S r : ℤ) : k)
  else 0

variable {k}

/-- The null-homotopy vanishes on a state whose lowest point is on the left. -/
theorem partner_eq_zero (S : EmptyRectB n → ℤˣ) (B : Set (Equiv.Perm (Fin n)))
    {x : Equiv.Perm (Fin n)} {k₁ k₂ : Fin n} (hp : IsLowPair (tileOf T x) x k₁ k₂)
    (hlt : arcPos (tileOf T x).left k₁ < arcPos (tileOf T x).left k₂) :
    partner k T S B x = 0 := by
  classical
  unfold partner
  split_ifs
  · refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨-, h1, h2⟩ := (Finset.mem_filter.1 hr).2
    obtain ⟨e1, e2⟩ := hp.eq h1
    rw [e1, e2] at hlt
    omega
  · rfl

variable {B N : Set (Equiv.Perm (Fin n))}

/-- The null-homotopy on a state whose lowest point is on the right. -/
theorem exists_partner_eq (hG : ∀ i j, G.comp i = G.comp j) (hQ : G.ContainsMarks Q)
    (hT : BlocksFree Q T) (hΨ : IsCornerDrop Q T Ψ)
    (hB : ∀ r : EmptyRectB n, r.rect.Avoids Q → r.rect.Avoids (cornerCells T) →
      (r.src ∈ B ↔ r.tgt ∈ B))
    (S : EmptyRectB n → ℤˣ) {x : Equiv.Perm (Fin n)} (hxB : x ∈ B) (hx : IsCrowded T x)
    {k₁ k₂ : Fin n} (hp : IsLowPair (tileOf T x) x k₁ k₂)
    (hgt : arcPos (tileOf T x).left k₂ < arcPos (tileOf T x).left k₁) :
    ∃ r : EmptyRectB n, r.rect.Avoids Q ∧ r.tgt = x ∧ r.src ∈ B ∧
      r.rect.left = k₂ ∧ r.rect.right = k₁ ∧
      IsLowPair (tileOf T r.src) r.src k₂ k₁ ∧
      G.tileKey hG T Ψ r.src = G.tileKey hG T Ψ x ∧
      partner k T S B x = single r.src ((S r : ℤ) : k) := by
  classical
  have hp' : IsLowPair (tileOf T x) (x * Equiv.swap k₁ k₂) k₂ k₁ := by
    have := hp.mul_swap hp.1 hp.2.1
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
  set r := EmptyRectB.ofCols _ k₂ k₁ hp'.ne (hp'.emptyAt hgt) with hr
  have htgt : r.tgt = x := by
    change x * Equiv.swap k₁ k₂ * Equiv.swap k₂ k₁ = x
    rw [Equiv.swap_comm k₂ k₁, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hc : r.rect.Avoids (cornerCells T) := fun p hmem => by
    by_contra h
    rw [hr, EmptyRectB.chain_ofCols] at h
    by_cases hc' : InArc k₂ k₁ p.1 ∧
        InArc ((x * Equiv.swap k₁ k₂) k₂) ((x * Equiv.swap k₁ k₂) k₁) p.2
    · obtain ⟨e1, e2, -⟩ := hp'.chain_cases hgt hc'.1 hc'.2
      exact (hT _ p ⟨e1, e2⟩).2 hmem
    · rw [if_neg hc'] at h
      exact h rfl
  have hv : (fun t => (tileColumns (T t) r.src).card) = fun t => (tileColumns (T t) x).card := by
    funext t
    rw [← r.card_tileColumns_eq hc t, htgt]
  have htile : tileOf T r.src = tileOf T x := by unfold tileOf; rw [hv]
  have hcr' : IsCrowded T r.src := (r.isCrowded_iff hc).1 (htgt.symm ▸ hx)
  have hp'' : IsLowPair (tileOf T r.src) r.src k₂ k₁ := by rw [htile]; exact hp'
  obtain ⟨r', hrQ, -, hsrc, -, hl, hr', -, -, -, hkey⟩ :=
    pair_rectangle hG hQ hT hΨ hcr' hp'' (by rw [htile]; exact hgt)
  have hrr : r' = r := EmptyRectB.ext_cols hsrc hl hr'
  rw [hrr, htgt] at hkey
  rw [hrr] at hrQ
  refine ⟨r, hrQ, htgt, (hB r hrQ hc).2 (htgt.symm ▸ hxB), rfl, rfl, hp'', hkey.symm, ?_⟩
  unfold partner
  rw [if_pos hxB, Finset.sum_eq_single r]
  · intro b hb hne
    obtain ⟨hbt, h1, -⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨e1, e2⟩ := hp.eq h1
    refine absurd (EmptyRectB.ext_cols ?_ e2.symm e1.symm) hne
    have hb' : b.src = b.tgt * Equiv.swap b.rect.left b.rect.right := by
      rw [b.tgt_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
    rw [hb', hbt, ← e1, ← e2, Equiv.swap_comm k₂ k₁]
    rfl
  · intro hnot
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, htgt, hp, hgt⟩) hnot

/-- The rectangles from a state, other than the one between its two lowest points, lower the
key. -/
theorem tileKey_lt_of_ne (hG : ∀ i j, G.comp i = G.comp j) (hQ : G.ContainsMarks Q)
    (hΨ : IsCornerDrop Q T Ψ) {x : Equiv.Perm (Fin n)}
    (hx : IsCrowded T x) {k₁ k₂ : Fin n} (hp : IsLowPair (tileOf T x) x k₁ k₂) (b : EmptyRectB n)
    (hbs : b.src = x) (hb : b.rect.Avoids Q)
    (hne : b.rect.left = k₁ → b.rect.right = k₂ →
      ¬ arcPos (tileOf T x).left k₁ < arcPos (tileOf T x).left k₂) :
    G.tileKey hG T Ψ b.tgt < G.tileKey hG T Ψ x := by
  subst hbs
  rcases tileKey_tgt_lt_or hG hQ hΨ b hb hx with h | h
  · exact h
  · obtain ⟨e1, e2, e3⟩ := h k₁ k₂ hp
    exact absurd e3 (hne e1 e2)

/-- **A set of crowded states is exact modulo the states below it.**  Let `B` and `N` be disjoint,
all states of `B` crowded, `B` invariant under the rectangles avoiding `Q` and the corners, and
let the rectangles avoiding `Q` lead from `B` into `B ∪ N` and from `N` into `N`.  A chain on `B`
of degree `d` whose boundary is a chain on `N` is a boundary from `B` up to a chain on `N`. -/
theorem exists_boundary_mod_of_crowded (hG : ∀ i j, G.comp i = G.comp j) (hQ : G.ContainsMarks Q)
    (hT : BlocksFree Q T) (hΨ : IsCornerDrop Q T Ψ) {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (hdisj : Disjoint B N) (hcr : ∀ x ∈ B, IsCrowded T x)
    (hB : ∀ r : EmptyRectB n, r.rect.Avoids Q → r.rect.Avoids (cornerCells T) →
      (r.src ∈ B ↔ r.tgt ∈ B))
    (hBN : ∀ r : EmptyRectB n, r.rect.Avoids Q → r.src ∈ B → r.tgt ∈ B ∪ N)
    (hNN : ∀ r : EmptyRectB n, r.rect.Avoids Q → r.src ∈ N → r.tgt ∈ N)
    {d : ℤ} {z : Equiv.Perm (Fin n) →₀ k} (hz : z ∈ supported k k (G.degreePart B d))
    (hdz : avoidingBoundary k S Q z ∈ supported k k (G.degreePart N (d - 1))) :
    ∃ w ∈ supported k k (G.degreePart B (d + 1)),
      avoidingBoundary k S Q w - z ∈ supported k k (G.degreePart N d) := by
  classical
  have hsign : ∀ r : EmptyRectB n, ((S r : ℤ) : k) * ((S r : ℤ) : k) = 1 := fun r => by
    rcases Int.units_eq_one_or (S r) with h | h <;> rw [h] <;> norm_num
  have hrect : ∀ b : EmptyRectB n, b.src = b.tgt * Equiv.swap b.rect.left b.rect.right :=
    fun b => by rw [b.tgt_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
  set h := Finsupp.linearCombination k (partner k T S B) with hh
  have hval : ∀ x ∈ B, partner k T S B x ∈ supported k k
      {y | y ∈ G.degreePart B (G.maslov x + 1) ∧ G.tileKey hG T Ψ y = G.tileKey hG T Ψ x} := by
    intro x hxB
    obtain ⟨k₁, k₂, hp⟩ := exists_isLowPair (T := tileOf T x) (two_le_crowdedTile (hcr x hxB))
    rcases lt_or_gt_of_ne fun e => hp.ne (arcPos_injective _ e) with hlt | hgt
    · rw [partner_eq_zero S B hp hlt]
      exact Submodule.zero_mem _
    · obtain ⟨r, hr, htgt, hsB, -, -, -, hkey, hv⟩ :=
        exists_partner_eq (k := k) hG hQ hT hΨ hB S hxB (hcr x hxB) hp hgt
      rw [hv]
      obtain ⟨h1, -⟩ := hQ.grading_tgt r hr
      rw [htgt] at h1
      exact single_mem_supported k _ ⟨⟨hsB, by omega⟩, hkey⟩
  have hmem : ∀ (e : ℤ) (c : ℤ ×ₗ (ℤ ×ₗ ℤ)) v,
      v ∈ supported k k ({y ∈ G.degreePart B (e - 1) | G.tileKey hG T Ψ y < c} ∪
        G.degreePart N (e - 1)) →
      h v ∈ supported k k ({y ∈ G.degreePart B e | G.tileKey hG T Ψ y < c} ∪ G.degreePart N e) := by
    intro e c v hv
    rw [supported_eq_span_single] at hv
    refine Submodule.span_induction (p := fun v _ => h v ∈ supported k k
      ({y ∈ G.degreePart B e | G.tileKey hG T Ψ y < c} ∪ G.degreePart N e)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨y, hy, rfl⟩
      rw [hh, Finsupp.linearCombination_single, one_smul]
      rcases hy with ⟨⟨hyB, hyd⟩, hlt⟩ | ⟨hyN, -⟩
      · refine supported_mono ?_ (hval y hyB)
        rintro w ⟨h1, h2⟩
        rw [hyd, sub_add_cancel] at h1
        exact Or.inl ⟨h1, by rw [h2]; exact hlt⟩
      · have : partner k T S B y = 0 := if_neg (Set.disjoint_right.1 hdisj hyN)
        rw [this]
        exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      rw [map_smul]
      exact Submodule.smul_mem _ a hb
  refine exists_boundary_mod_of_triangular (G.tileKey hG T Ψ) (avoidingBoundary k S Q) h
    (S := G.degreePart B d) (T := G.degreePart B (d + 1)) (N := G.degreePart N d)
    (N₀ := G.degreePart N (d - 1)) (Set.toFinite _)
    (fun v _ => avoidingBoundary_avoidingBoundary G hS (fun i => (hQ i).1) v)
    (fun v hv => avoidingBoundary_mem hQ S hNN hv) (fun v hv => ?_) (fun x hx => ?_)
    (fun x hx => ?_) hz hdz
  · rw [supported_eq_span_single] at hv
    refine Submodule.span_induction (p := fun v _ => h v ∈ supported k k (G.degreePart N d))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨y, ⟨hyN, -⟩, rfl⟩
      rw [hh, Finsupp.linearCombination_single, one_smul,
        show partner k T S B y = 0 from if_neg (Set.disjoint_right.1 hdisj hyN)]
      exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      rw [map_smul]
      exact Submodule.smul_mem _ a hb
  · rw [hh, Finsupp.linearCombination_single, one_smul]
    refine supported_mono ?_ (hval x hx.1)
    rintro y ⟨h1, -⟩
    rwa [hx.2] at h1
  · obtain ⟨hxB, hxd⟩ := hx
    have hx' := hcr x hxB
    obtain ⟨k₁, k₂, hp⟩ := exists_isLowPair (T := tileOf T x) (two_le_crowdedTile hx')
    rw [hh, Finsupp.linearCombination_single, one_smul, ← hh]
    -- the terms other than the matched one lower the key
    have hother : ∀ {y l₁ l₂} (b : EmptyRectB n), y ∈ B → IsLowPair (tileOf T y) y l₁ l₂ →
        b.src = y → b.rect.Avoids Q →
        (b.rect.left = l₁ → b.rect.right = l₂ →
          ¬ arcPos (tileOf T y).left l₁ < arcPos (tileOf T y).left l₂) →
        b.tgt ∈ {w ∈ G.degreePart B (G.maslov y - 1) |
          G.tileKey hG T Ψ w < G.tileKey hG T Ψ y} ∪ G.degreePart N (G.maslov y - 1) := by
      intro y l₁ l₂ b hyB hl hbs hb hne
      obtain ⟨h1, -⟩ := hQ.grading_tgt b hb
      rw [hbs] at h1
      rcases hBN b hb (hbs.symm ▸ hyB) with hbB | hbN
      · exact Or.inl ⟨⟨hbB, h1⟩, tileKey_lt_of_ne hG hQ hΨ (hcr y hyB) hl b hbs hb hne⟩
      · exact Or.inr ⟨hbN, h1⟩
    rcases lt_or_gt_of_ne fun e => hp.ne (arcPos_injective _ e) with hlt | hgt
    · obtain ⟨r, hr, hrc, hsrc, -, hl, hrr, hcr', htile, hp', -⟩ :=
        pair_rectangle hG hQ hT hΨ hx' hp hlt
      have hrB : r.tgt ∈ B := (hB r hr hrc).1 (hsrc.symm ▸ hxB)
      obtain ⟨r', -, htgt', -, hl', hr', -, -, hv⟩ :=
        exists_partner_eq (k := k) hG hQ hT hΨ hB S hrB hcr' hp' (by rw [htile]; exact hlt)
      have hsame : r' = r := EmptyRectB.ext_cols
        (by rw [hrect r', hrect r, htgt', hl', hr', hl, hrr]) (hl'.trans hl.symm)
        (hr'.trans hrr.symm)
      have hlow : avoidingBoundary k S Q (single x 1) - single r.tgt ((S r : ℤ) : k) ∈
          supported k k ({w ∈ G.degreePart B (d - 1) | G.tileKey hG T Ψ w < G.tileKey hG T Ψ x} ∪
            G.degreePart N (d - 1)) := by
        rw [avoidingBoundary_single, ← Finset.add_sum_erase _ _ (Finset.mem_filter.2
          ⟨Finset.mem_univ r, hsrc, hr⟩), add_sub_cancel_left]
        refine Submodule.sum_mem _ fun b hb => single_mem_supported k _ ?_
        obtain ⟨hne, hb'⟩ := Finset.mem_erase.1 hb
        obtain ⟨hbs, hbQ⟩ := (Finset.mem_filter.1 hb').2
        rw [← hxd]
        exact hother b hxB hp hbs hbQ fun e1 e2 _ => hne (EmptyRectB.ext_cols
          (hbs.trans hsrc.symm) (e1.trans hl.symm) (e2.trans hrr.symm))
      have := hmem d (G.tileKey hG T Ψ x) _ hlow
      rw [map_sub, hh, Finsupp.linearCombination_single, hv, hsame, hsrc, smul_single,
        smul_eq_mul, hsign, ← hh] at this
      rw [partner_eq_zero S B hp hlt, map_zero, zero_add]
      exact this
    · obtain ⟨r, hr, htgt, hsB, hl, hrr, hp', hkey, hv⟩ :=
        exists_partner_eq (k := k) hG hQ hT hΨ hB S hxB hx' hp hgt
      obtain ⟨hM, -⟩ := hQ.grading_tgt r hr
      rw [htgt, hxd] at hM
      have h1 : avoidingBoundary k S Q (single r.src 1) - single x ((S r : ℤ) : k) ∈
          supported k k ({w ∈ G.degreePart B d | G.tileKey hG T Ψ w < G.tileKey hG T Ψ x} ∪
            G.degreePart N d) := by
        rw [avoidingBoundary_single, ← Finset.add_sum_erase _ _ (Finset.mem_filter.2
          ⟨Finset.mem_univ r, rfl, hr⟩), htgt, add_sub_cancel_left]
        refine Submodule.sum_mem _ fun b hb => single_mem_supported k _ ?_
        obtain ⟨hne, hb'⟩ := Finset.mem_erase.1 hb
        obtain ⟨hbs, hbQ⟩ := (Finset.mem_filter.1 hb').2
        rw [← hkey, hM]
        exact hother b hsB hp' hbs hbQ fun e1 e2 _ => hne (EmptyRectB.ext_cols
          hbs (e1.trans hl.symm) (e2.trans hrr.symm))
      have h2 : h (avoidingBoundary k S Q (single x 1)) ∈ supported k k
          ({w ∈ G.degreePart B d | G.tileKey hG T Ψ w < G.tileKey hG T Ψ x} ∪
            G.degreePart N d) := by
        refine hmem d _ _ ?_
        rw [avoidingBoundary_single]
        refine Submodule.sum_mem _ fun b hb => single_mem_supported k _ ?_
        obtain ⟨hbs, hbQ⟩ := (Finset.mem_filter.1 hb).2
        rw [← hxd]
        exact hother b hxB hp hbs hbQ fun _ _ => not_lt.2 hgt.le
      have h3 := Submodule.add_mem _ (Submodule.smul_mem _ ((S r : ℤ) : k) h1) h2
      rw [smul_sub, ← map_smul, smul_single, smul_single, smul_eq_mul, smul_eq_mul, mul_one,
        hsign, sub_add_eq_add_sub] at h3
      rw [hv]
      exact h3

omit [Nonempty ι] in
/-- The potential of the corner weight is a corner drop. -/
theorem isCornerDrop_potential (hG : ∀ i j, G.comp i = G.comp j) (hQ : G.ContainsMarks Q)
    (T : ι → RectB n) :
    IsCornerDrop Q T (G.potential hG ((cornerCells T).indicator fun _ => 1)) := by
  intro r hr
  have hX : ∀ i, r.rect.chain (i, G.X i) = 0 := fun i => hr _ (hQ i).1
  have hO : ∀ i, r.rect.chain (i, G.O i) = 0 := fun i => hr _ (hQ i).2
  have hw : ∀ p, 0 ≤ (cornerCells T).indicator (fun _ => (1 : ℤ)) p :=
    fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p
  refine ⟨fun hc => potential_tgt_eq hG r hX hO fun p hp => ?_, fun hc => ?_⟩
  · exact Set.indicator_of_notMem (fun hmem => hp (hc p hmem)) _
  · rcases potential_tgt_lt_or_eq hG hw r hX hO with h | ⟨-, h⟩
    · exact h
    · refine absurd (fun p hp => ?_) hc
      by_contra hne
      have := h p hne
      rw [Set.indicator_of_mem hp] at this
      exact one_ne_zero this

omit [Nonempty ι] in
variable [Fintype ι] {σ : ι → ℤˣ} in
/-- The interiors of a tiled surface are free of decorations and corners. -/
theorem IsTiling.blocksFree (hT : G.IsTiling T σ) : BlocksFree G.markCells T := by
  rintro t ⟨i, j⟩ hp
  refine ⟨fun hQ => ?_, fun ⟨t', ht'⟩ => hT.block_corner t t' _ ht' hp⟩
  rcases hQ with h | h
  · exact hT.block_X t i (by rw [h]; exact hp)
  · exact hT.block_O t i (by rw [h]; exact hp)

variable [Fintype ι] {σ : ι → ℤˣ} in
/-- **A bidegree all of whose states have two points in some tile has no tilde homology.** -/
theorem IsTiling.subsingleton_gridHomology (hG : ∀ i j, G.comp i = G.comp j)
    (hT : G.IsTiling T σ) (k : Type*) [CommRing k] {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (d : ℤ) (s : G.Component → ℚ)
    (hcr : ∀ x, G.alexander x = s → IsCrowded T x) :
    Subsingleton (G.gridHomology k S Finset.univ d s) := by
  rw [subsingleton_gridHomology_univ_iff hS]
  intro z hz hdz
  have hQ := G.containsMarks_markCells
  have hclosed : ∀ r : EmptyRectB n, r.rect.Avoids G.markCells →
      (G.alexander r.src = s ↔ G.alexander r.tgt = s) := fun r hr => by
    rw [(hQ.grading_tgt r hr).2]
  obtain ⟨w, hw, hwz⟩ := exists_boundary_mod_of_crowded (B := {x | G.alexander x = s}) (N := ∅)
    hG hQ hT.blocksFree (isCornerDrop_potential hG hQ T) hS (Set.disjoint_empty _) hcr
    (fun r hr _ => hclosed r hr) (fun r hr h => Or.inl ((hclosed r hr).1 h))
    (fun r _ h => absurd h (Set.notMem_empty _)) hz (by rw [hdz]; exact Submodule.zero_mem _)
  refine ⟨w, hw, sub_eq_zero.1 ?_⟩
  have : G.degreePart (∅ : Set (Equiv.Perm (Fin n))) d = ∅ := by
    ext x
    simp [degreePart]
  rw [this, supported_empty] at hwz
  exact hwz

end Diagram

end Grid
