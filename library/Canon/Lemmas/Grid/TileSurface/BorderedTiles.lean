/-
Lemmas only: the signed number of grid states with prescribed points in the tiles, as a bordered
determinant.
-/
import Canon.Lemmas.Grid.TileSurface.Acyclic
import Canon.Lemmas.Grid.TileSurface.BorderedDet

/-!
# The signed count of the states of a layer

For tiles no corner of which lies inside a tile, states with two points in a tile cancel in signed
sums: the two leftmost-numbered such points are exchanged.  So when two tiles through one lattice
point have different intervals in both directions, which makes them cross, the signed number of
the states with one point in each tile of a set `P` and none in the other tiles is a bordered
determinant (`Grid.sum_sign_tiles_eq_det`).  A non-zero determinant shows that such states exist
and that their signed number is not zero.
-/

open Finset

namespace Grid

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → RectB n}

/-- The columns of the lattice points in a tile. -/
def tileU (T : RectB n) : Finset (Fin n) := univ.filter fun i => InTileArc T.left T.right i

/-- The rows of the lattice points in a tile. -/
def tileV (T : RectB n) : Finset (Fin n) := univ.filter fun j => InTileArc T.bottom T.top j

/-- `A` crosses `B` with fewer columns and more rows. -/
def TileCrosses (T : ι → RectB n) (a b : ι) : Prop :=
  tileU (T a) ⊆ tileU (T b) ∧ tileV (T b) ⊆ tileV (T a) ∧
    (tileU (T a) ≠ tileU (T b) ∨ tileV (T a) ≠ tileV (T b))

instance (T : ι → RectB n) : DecidableRel (TileCrosses T) := fun a b => by
  unfold TileCrosses; infer_instance

instance (T : ι → RectB n) : Std.Irrefl (TileCrosses T) :=
  ⟨fun _ h => h.2.2.elim (fun e => e rfl) fun e => e rfl⟩

instance (T : ι → RectB n) : IsTrans ι (TileCrosses T) :=
  ⟨fun a b c h h' => ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, by
    by_contra hcon
    push Not at hcon
    rcases h.2.2 with e | e
    · exact e (Subset.antisymm h.1 (hcon.1 ▸ h'.1))
    · exact e (Subset.antisymm (hcon.2 ▸ h'.2.1) h.2.1)⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The points in a tile are counted by the box of its columns and rows. -/
theorem count_tile (x : Equiv.Perm (Fin n)) (t : ι) :
    TileDet.count (fun t => tileU (T t)) (fun t => tileV (T t)) x t =
      (tileColumns (T t) x).card := by
  simp [TileDet.count, tileColumns, tileU, tileV, filter_filter]

/-- An endpoint of an interval that separates two points of a tile interval lies inside the
latter. -/
theorem inOpenArc_of_separates {a b l r i j : Fin n} (hab : a ≠ b) (hi : InTileArc l r i)
    (hj : InTileArc l r j) (h : ¬ (InTileArc a b i ↔ InTileArc a b j)) : InOpenArc l r a ∨ InOpenArc l r b := by
  unfold InTileArc InOpenArc at *
  omega

/-- An interval that is not contained in another one has an endpoint of that one inside it, if
the two meet. -/
theorem inOpenArc_of_not_subset {a b l r i j : Fin n} (hab : a ≠ b) (hi : InTileArc l r i)
    (hi' : InTileArc a b i) (hj : InTileArc l r j) (hj' : ¬ InTileArc a b j) :
    InOpenArc l r a ∨ InOpenArc l r b :=
  inOpenArc_of_separates hab hi hj fun h => hj' (h.1 hi')

variable (hfree : ∀ t t' p, IsTileCorner (T t') p → ¬ InTileBlock (T t) p)

include hfree

omit [Fintype ι] [DecidableEq ι] in
/-- Exchanging two points inside a tile keeps the number of points in every tile. -/
theorem card_tileColumns_mul_swap (t t' : ι) (x : Equiv.Perm (Fin n)) {a b : Fin n}
    (ha : a ∈ tileColumns (T t) x) (hb : b ∈ tileColumns (T t) x) :
    (tileColumns (T t') (x * Equiv.swap a b)).card = (tileColumns (T t') x).card := by
  rcases eq_or_ne a b with rfl | hab
  · rw [Equiv.swap_self]; rfl
  rw [mem_tileColumns] at ha hb
  have hc : ∀ y : Equiv.Perm (Fin n), ((tileColumns (T t') y).card : ℤ) =
      ∑ i, (if InTileArc (T t').left (T t').right i then 1 else 0) *
        (if InTileArc (T t').bottom (T t').top (y i) then 1 else 0) := by
    intro y
    unfold tileColumns
    rw [natCast_card_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_and]
    split_ifs <;> simp
  apply Nat.cast_injective (R := ℤ)
  rw [hc, hc, ← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_eq_add a b hab]
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    by_cases hh : InTileArc (T t').left (T t').right a ↔ InTileArc (T t').left (T t').right b
    · simp only [hh]; ring
    by_cases hv : InTileArc (T t').bottom (T t').top (x a) ↔
        InTileArc (T t').bottom (T t').top (x b)
    · simp only [hv]; ring
    exfalso
    rcases inOpenArc_of_separates (T t').left_ne_right ha.1 hb.1 hh with h | h <;>
      rcases inOpenArc_of_separates (T t').bottom_ne_top ha.2 hb.2 hv with h' | h' <;>
      refine hfree t t' (_, _) ?_ ⟨h, h'⟩ <;> simp [IsTileCorner]
  · rintro i ⟨h1, h2⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, sub_self]

omit [DecidableEq ι] in
/-- The states with one vector of numbers of points, two or more in some tile, cancel. -/
theorem sum_sign_crowded_eq_zero (ν : ι → ℕ) (hν : ∃ t, 2 ≤ ν t) :
    ∑ x ∈ univ.filter (fun x =>
      TileDet.count (fun t => tileU (T t)) (fun t => tileV (T t)) x = ν),
        (Equiv.Perm.sign x : ℤ) = 0 := by
  classical
  obtain ⟨t, ht⟩ := hν
  have hν' : ∀ {x : Equiv.Perm (Fin n)},
      x ∈ univ.filter (fun x =>
        TileDet.count (fun t => tileU (T t)) (fun t => tileV (T t)) x = ν) ↔
      ∀ t', (tileColumns (T t') x).card = ν t' := by
    intro x
    simp only [mem_filter, mem_univ, true_and, funext_iff, count_tile]
  let two : Finset (Fin n) → Equiv.Perm (Fin n) := fun s =>
    if h : 2 ≤ s.card then
      Equiv.swap (s.min' (card_pos.1 (by omega)))
        ((s.erase (s.min' (card_pos.1 (by omega)))).min' (card_pos.1 (by
          rw [card_erase_of_mem (s.min'_mem _)]; omega)))
    else 1
  have htwo : ∀ s : Finset (Fin n), 2 ≤ s.card →
      ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ two s = Equiv.swap a b := by
    intro s h
    have h' := (s.erase (s.min' (card_pos.1 (by omega)))).min'_mem (card_pos.1 (by
      rw [card_erase_of_mem (s.min'_mem _)]; omega))
    exact ⟨_, s.min'_mem _, _, (mem_erase.1 h').2, Ne.symm (mem_erase.1 h').1, dif_pos h⟩
  have hkeep : ∀ x ∈ univ.filter (fun x =>
        TileDet.count (fun t => tileU (T t)) (fun t => tileV (T t)) x = ν),
      ∃ a b, a ≠ b ∧ two (tileColumns (T t) x) = Equiv.swap a b ∧
        tileColumns (T t) (x * Equiv.swap a b) = tileColumns (T t) x ∧
        ∀ t', (tileColumns (T t') (x * Equiv.swap a b)).card = (tileColumns (T t') x).card := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab, he⟩ := htwo _ (by rw [hν'.1 hx t]; exact ht)
    exact ⟨a, b, hab, he, tileColumns_mul_swap ha hb,
      fun t' => card_tileColumns_mul_swap hfree t t' x ha hb⟩
  refine sum_involution (fun x _ => x * two (tileColumns (T t) x)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨a, b, hab, he, -, -⟩ := hkeep x hx
    rw [he, map_mul, Equiv.Perm.sign_swap hab]
    simp
  · intro x hx _
    obtain ⟨a, b, hab, he, -, -⟩ := hkeep x hx
    rw [he, Ne, mul_eq_left]
    exact fun h => hab (Equiv.swap_eq_one_iff.1 h)
  · intro x hx
    obtain ⟨a, b, -, he, -, hc⟩ := hkeep x hx
    rw [he, hν']
    intro t'
    rw [hc, hν'.1 hx t']
  · intro x hx
    obtain ⟨a, b, -, he, hcols, -⟩ := hkeep x hx
    simp only [he, hcols]
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- **The signed count of a layer.**  For tiles without corners inside tiles, any two of which
through one lattice point have different intervals in both directions, the signed number of the
states with one point in each tile of `P` and none in the others is `(-1) ^ #P` times the
bordered determinant. -/
theorem sum_sign_tiles_eq_det
    (hcross : ∀ a b x, a ≠ b → x ∈ tileU (T a) ×ˢ tileV (T a) → x ∈ tileU (T b) ×ˢ tileV (T b) →
      tileU (T a) ≠ tileU (T b) ∧ tileV (T a) ≠ tileV (T b))
    (P : Finset ι) :
    ∑ x ∈ univ.filter
        (fun x => ∀ t, (tileColumns (T t) x).card = if t ∈ P then 1 else 0),
      (Equiv.Perm.sign x : ℤ) =
      (-1) ^ P.card * (TileDet.bordered (fun t => tileU (T t)) (fun t => tileV (T t))
        (TileCrosses T) univ P).det := by
  rw [← TileDet.sum_sign_eq_det (u := fun t => tileU (T t)) (v := fun t => tileV (T t))
    (N := TileCrosses T) ?_ ?_ ?_ (sum_sign_crowded_eq_zero hfree) P univ (subset_univ _)]
  · simp only [count_tile, mem_univ, true_implies]
  · exact fun t => ⟨(T t).right, mem_filter.2 ⟨mem_univ _, Or.inr rfl⟩⟩
  · exact fun a b h => ⟨h.1, h.2.1⟩
  · intro a b i hi j hj hi' hj' hab
    obtain ⟨hU, hV⟩ := hcross a b (i, j) hab (mem_product.2 ⟨hi, hj⟩) (mem_product.2 ⟨hi', hj'⟩)
    have key : ∀ c d : ι, i ∈ tileU (T c) → j ∈ tileV (T c) → i ∈ tileU (T d) → j ∈ tileV (T d) →
        tileU (T c) ⊆ tileU (T d) ∨ tileV (T c) ⊆ tileV (T d) := by
      intro c d hc hc' hd hd'
      by_contra hcon
      rw [not_or, not_subset, not_subset] at hcon
      obtain ⟨⟨k, hk, hk'⟩, l, hl, hl'⟩ := hcon
      simp only [tileU, tileV, mem_filter, mem_univ, true_and] at hc hc' hd hd' hk hk' hl hl'
      rcases inOpenArc_of_not_subset (T d).left_ne_right hc hd hk hk' with h | h <;>
        rcases inOpenArc_of_not_subset (T d).bottom_ne_top hc' hd' hl hl' with h' | h' <;>
        refine hfree c d (_, _) ?_ ⟨h, h'⟩ <;> simp [IsTileCorner]
    by_cases h : tileU (T a) ⊆ tileU (T b)
    · refine Or.inl ⟨h, ?_, Or.inl hU⟩
      exact (key b a hi' hj' hi hj).resolve_left fun h' => hU (Subset.antisymm h h')
    · refine Or.inr ⟨?_, (key a b hi hj hi' hj').resolve_left h, Or.inl (Ne.symm hU)⟩
      by_contra h'
      exact hV (Subset.antisymm ((key a b hi hj hi' hj').resolve_left h)
        ((key b a hi' hj' hi hj).resolve_left h'))

end Grid
