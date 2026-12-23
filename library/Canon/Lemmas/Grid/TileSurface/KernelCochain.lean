/-
Lemmas only: a kernel vector of the bordered matrix of tiles is a closed cochain on the row
diagonals, so exactness there makes the determinant non-zero.
-/
import Canon.Lemmas.Grid.TileSurface.TileTriangle
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Field.Rat

/-!
# The kernel of a bordered matrix as a cochain

Tiles `T` on the rows and columns of a diagram sit in a larger family `R` of tiles, whose row
pairs are the edges of a graph on the rows, doubled at the tiles of `T`.  A kernel vector of the
bordered matrix gives a cochain on this graph that is closed on every triangle of
`Grid.RowTriangle` and vanishes on the copies chosen by the signs.  If such a cochain is always
the coboundary of a function vanishing on the rows of the diagram and the graph joins these rows,
the determinant is not zero (`Grid.det_bordered_ne_zero_of_exact`).
-/

open Finset Matrix

namespace Grid

variable {M : ℕ} {E : Type*} [DecidableEq E]

/-- Three tiles at a column whose rows run round a triangle, with a choice of side at each, and
the crossing numbers at that column being those of the winding. -/
structure RowTriangle (R : E → RectB M) where
  /-- The common column. -/
  col : Fin M
  /-- The rows of the triangle. -/
  row : Fin 3 → Fin M
  /-- The tiles. -/
  tile : Fin 3 → E
  /-- The signs of the edges. -/
  sign : Fin 3 → ℤ
  /-- The sides seen from the triangle. -/
  side : Fin 3 → Bool
  /-- The end of the column at which the triangle winds. -/
  atLeft : Bool
  col_mem : ∀ i, (R (tile i)).left = col ∨ (R (tile i)).right = col
  ends : ∀ i, (sign i = 1 ∧ (R (tile i)).bottom = row i ∧ (R (tile i)).top = row (i + 1)) ∨
    (sign i = -1 ∧ (R (tile i)).top = row i ∧ (R (tile i)).bottom = row (i + 1))
  atColumn : ∀ t, ((R t).left = col ∨ (R t).right = col) →
    ∑ i, sign i * ((if CrossesAtEnd R col (tile i) t then 1 else 0) +
        if tile i = t then (if side i then 1 else 0) else 0) =
      windingSum R tile sign * if atLeft
        then (if (R t).left = col then 1 else 0) else (if (R t).right = col then 1 else 0)

/-- Containment of intervals passes to a larger set of indices. -/
theorem arcNested_map {n : ℕ} {φ : Fin n → Fin M} (hφ : StrictMono φ) (B T b t : Fin n) :
    ArcNested (φ B) (φ T) (φ b) (φ t) ↔ ArcNested B T b t := by
  simp only [ArcNested, InOpenArc, hφ.lt_iff_lt, hφ.injective.eq_iff]

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → RectB n}

omit [Fintype ι] [DecidableEq ι] [DecidableEq E] in
/-- Crossing passes to a larger family. -/
theorem tileCrosses_map {φ ψ : Fin n → Fin M} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {R : E → RectB M}
    (hcol : ∀ s t, (R s).left = (R t).left → (R s).right = (R t).right → s = t) (em : ι ↪ E)
    (hT : ∀ t, (R (em t)).left = φ (T t).left ∧ (R (em t)).right = φ (T t).right ∧
      (R (em t)).bottom = ψ (T t).bottom ∧ (R (em t)).top = ψ (T t).top) (s t : ι) :
    TileCrosses R (em s) (em t) ↔ TileCrosses T s t := by
  have hcol' : ∀ s t, (T s).left = (T t).left → (T s).right = (T t).right → s = t := fun s t h h' =>
    em.injective (hcol _ _ (by rw [(hT s).1, (hT t).1, h]) (by rw [(hT s).2.1, (hT t).2.1, h']))
  obtain ⟨h1, h2, h3, h4⟩ := hT s
  obtain ⟨k1, k2, k3, k4⟩ := hT t
  rw [tileCrosses_iff hcol, tileCrosses_iff hcol', h1, h2, h3, h4, k1, k2, k3, k4,
    arcNested_map hφ, arcNested_map hψ, em.injective.ne_iff]

omit [DecidableEq ι] in
/-- A chain of tiles whose columns cover every index equally often has no boundary. -/
theorem sum_mul_sub_eq_zero {x : ι → ℤ} {c : ℤ}
    (hx : ∀ i, ∑ t, x t * (if InTileArc (T t).left (T t).right i then 1 else 0) = c)
    (f : Fin n → ℤ) : ∑ t, x t * (f (T t).right - f (T t).left) = 0 := by
  have hf : ∀ t, x t * (f (T t).right - f (T t).left) = ∑ i, f i *
      (x t * ((if i = (T t).right then 1 else 0) - (if i = (T t).left then 1 else 0))) := by
    intro t
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ,
      if_true]
    ring
  rw [sum_congr rfl fun t _ => hf t, sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← mul_sum]
  obtain ⟨j, hj⟩ : ∃ j : Fin n, (j : ℕ) = if (i : ℕ) + 1 < n then (i : ℕ) + 1 else 0 :=
    ⟨⟨if (i : ℕ) + 1 < n then (i : ℕ) + 1 else 0, by split_ifs <;> omega⟩, rfl⟩
  have hstep : ∀ t, x t *
      ((if i = (T t).right then 1 else 0) - (if i = (T t).left then 1 else 0)) =
        x t * (if InTileArc (T t).left (T t).right i then 1 else 0) -
          x t * (if InTileArc (T t).left (T t).right j then 1 else 0) := by
    intro t
    rw [← mul_sub]
    congr 1
    have := (T t).left_ne_right
    unfold InTileArc InOpenArc
    split_ifs at hj <;> split_ifs <;> omega
  rw [sum_congr rfl fun t _ => hstep t, sum_sub_distrib, hx, hx, sub_self, mul_zero]

open Classical in
/-- **Exactness makes the bordered determinant non-zero.** -/
theorem det_bordered_ne_zero_of_exact (P : Finset ι) {φ ψ : Fin n → Fin M} (hφ : StrictMono φ)
    (hψ : StrictMono ψ) {R : E → RectB M}
    (hfree : ∀ s t p, IsTileCorner (R t) p → ¬ InTileBlock (R s) p)
    (hcol : ∀ s t, (R s).left = (R t).left → (R s).right = (R t).right → s = t)
    (hrow : ∀ s t, (R s).bottom = (R t).bottom → (R s).top = (R t).top → s = t)
    (em : ι ↪ E)
    (hT : ∀ t, (R (em t)).left = φ (T t).left ∧ (R (em t)).right = φ (T t).right ∧
      (R (em t)).bottom = ψ (T t).bottom ∧ (R (em t)).top = ψ (T t).top)
    (hconn : ∀ F : Fin M → ℚ, (∀ e, F (R e).top = F (R e).bottom) → ∀ i j, F (ψ i) = F (ψ j))
    {Δ : Type*} (tri : Δ → RowTriangle R)
    (hexact : ∀ g : E → Bool → ℚ, (∀ e, e ∉ Set.range em → g e true = g e false) →
      (∀ τ, ∑ i, ((tri τ).sign i : ℚ) * g ((tri τ).tile i) ((tri τ).side i) = 0) →
      (∀ t, g (em t) (decide (t ∉ P)) = 0) →
      ∃ F : Fin M → ℚ, (∀ e c, g e c = F (R e).top - F (R e).bottom) ∧ ∀ j, F (ψ j) = 0) :
    (TileDet.bordered (fun t => tileU (T t)) (fun t => tileV (T t)) (TileCrosses T) univ P).det
      ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  set a : Fin n → ℤ := fun j => v (Sum.inl j) with ha
  set x : ι → ℤ := fun t => v (Sum.inr t) with hx
  -- the equations of a kernel vector
  have htop : ∀ i, ∑ t, x t * (if InTileArc (T t).left (T t).right i then 1 else 0) =
      -∑ j, a j := by
    intro i
    have h := congrFun hv (Sum.inl i)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, TileDet.bordered, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.of_apply, Pi.zero_apply, one_mul] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    refine Eq.trans ?_ h
    refine congrArg₂ _ rfl (sum_congr rfl fun t _ => ?_)
    simp [tileU, hx, mul_comm]
  have hbot : ∀ s, ∑ j, (if InTileArc (T s).bottom (T s).top j then 1 else 0) * a j +
      (if s ∉ P then x s else 0) +
        ∑ t, (if TileCrosses T s t then 1 else 0) * x t = 0 := by
    intro s
    have h := congrFun hv (Sum.inr s)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, TileDet.bordered, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.of_apply, Pi.zero_apply, TileDet.cornerBlock, mem_univ, true_and,
      if_true, add_mul, sum_add_distrib, ← add_assoc] at h
    refine Eq.trans ?_ h
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · simp [tileV, ha]
    · rw [Fintype.sum_eq_single s fun t ht => by simp [Ne.symm ht]]
      simp [hx]
    · refine sum_congr rfl fun t _ => ?_
      by_cases hc : TileCrosses T s t <;> simp [hc, hx]
  have hbdry := sum_mul_sub_eq_zero htop
  -- the wraps
  let pref : Fin M → ℤ := fun c => ∑ j, if ψ j ≤ c then a j else 0
  let W : ℤ := ∑ t, x t * tileWrap (R (em t)).left (R (em t)).right
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine hv0 (funext fun p => ?_)
    rcases p with j | t
    · exact absurd j.isLt (by omega)
    · exact absurd (T t).left.isLt (by omega)
  have hW : W = -∑ j, a j := by
    rw [← htop ⟨0, hn⟩]
    refine sum_congr rfl fun t _ => ?_
    rw [(hT t).1, (hT t).2.1, inTileArc_eq _ _ _ (T t).left_ne_right,
      if_pos (Fin.le_def.2 (Nat.zero_le _)), if_pos (Fin.le_def.2 (Nat.zero_le _))]
    simp [tileWrap, hφ.lt_iff_lt]
  let g₀ : E → ℤ := fun e =>
    (∑ t, x t * if TileCrosses R e (em t) then 1 else 0) - W * tileWrap (R e).bottom (R e).top +
      pref (R e).top - pref (R e).bottom
  let g : E → Bool → ℤ := fun e c => g₀ e + ∑ t, if em t = e ∧ c = true then x t else 0
  have hgsheet : ∀ s c, g (em s) c = g₀ (em s) + if c then x s else 0 := by
    intro s c
    simp only [g, em.injective.eq_iff]
    rw [Fintype.sum_eq_single s fun t ht => by simp [ht]]
    simp
  have hneg : ∀ s, g (em s) (decide (s ∉ P)) = 0 := by
    intro s
    have hp : ∀ j, (if InTileArc (T s).bottom (T s).top j then 1 else 0) * a j =
        ((if ψ j ≤ ψ (T s).top then a j else 0) - if ψ j ≤ ψ (T s).bottom then a j else 0) +
          tileWrap (ψ (T s).bottom) (ψ (T s).top) * a j := by
      intro j
      rw [inTileArc_eq _ _ j (T s).bottom_ne_top]
      simp only [hψ.le_iff_le, tileWrap, hψ.lt_iff_lt]
      split_ifs <;> ring
    have h := hbot s
    rw [sum_congr rfl fun j _ => hp j, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
    rw [hgsheet]
    simp only [g₀, (hT s).2.2.1, (hT s).2.2.2, hW, pref, tileCrosses_map hφ hψ hcol em hT]
    simp only [mul_comm _ (x _)] at h
    simp only [decide_eq_true_eq]
    linear_combination h
  have hclosed : ∀ τ, ∑ i, (tri τ).sign i * g ((tri τ).tile i) ((tri τ).side i) = 0 := by
    intro τ
    have hstar := sum_triangle_eq hfree hcol hrow (tri τ).row (tri τ).col_mem (tri τ).ends
      (fun i => if (tri τ).side i then 1 else 0) (tri τ).atLeft (tri τ).atColumn
    have hpref : ∑ i, (tri τ).sign i *
        (pref (R ((tri τ).tile i)).top - pref (R ((tri τ).tile i)).bottom) = 0 := by
      have h : ∀ i, (tri τ).sign i *
          (pref (R ((tri τ).tile i)).top - pref (R ((tri τ).tile i)).bottom) =
            pref ((tri τ).row (i + 1)) - pref ((tri τ).row i) := by
        intro i
        rcases (tri τ).ends i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> ring
      rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun i => pref ((tri τ).row i)
    have hterm : ∀ i, (tri τ).sign i * g ((tri τ).tile i) ((tri τ).side i) =
        ∑ t, x t * ((tri τ).sign i * ((if TileCrosses R ((tri τ).tile i) (em t) then 1 else 0) +
            if (tri τ).tile i = em t then (if (tri τ).side i then 1 else 0) else 0)) -
          W * ((tri τ).sign i * tileWrap (R ((tri τ).tile i)).bottom (R ((tri τ).tile i)).top) +
          (tri τ).sign i *
            (pref (R ((tri τ).tile i)).top - pref (R ((tri τ).tile i)).bottom) := by
      intro i
      have e1 : ∀ t, (if em t = (tri τ).tile i ∧ (tri τ).side i = true then x t else 0) =
          x t * if (tri τ).tile i = em t then (if (tri τ).side i then 1 else 0) else 0 := by
        intro t
        simp only [ite_and, mul_ite, mul_one, mul_zero, eq_comm (a := em t)]
      have e2 : ∀ t, x t * ((tri τ).sign i *
          ((if TileCrosses R ((tri τ).tile i) (em t) then 1 else 0) +
            if (tri τ).tile i = em t then (if (tri τ).side i then 1 else 0) else 0)) =
          (tri τ).sign i * (x t * if TileCrosses R ((tri τ).tile i) (em t) then 1 else 0) +
            (tri τ).sign i * (x t *
              if (tri τ).tile i = em t then (if (tri τ).side i then 1 else 0) else 0) :=
        fun t => by ring
      simp only [g, g₀, e1, e2, sum_add_distrib, ← mul_sum]
      ring
    rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, hpref, add_zero, sum_sub_distrib,
      sum_comm, ← mul_sum]
    simp only [← mul_sum, hstar]
    rw [show W * ∑ i, (tri τ).sign i *
        tileWrap (R ((tri τ).tile i)).bottom (R ((tri τ).tile i)).top =
      ∑ t, x t * (windingSum R (tri τ).tile (tri τ).sign *
        tileWrap (R (em t)).left (R (em t)).right) by
      rw [show W = ∑ t, x t * tileWrap (R (em t)).left (R (em t)).right from rfl, sum_mul]
      exact sum_congr rfl fun t _ => by rw [windingSum]; ring, ← sum_sub_distrib,
      ← hbdry fun c => stepAt (tri τ).atLeft (windingSum R (tri τ).tile (tri τ).sign) (tri τ).col (φ c)]
    refine sum_congr rfl fun t _ => ?_
    rw [(hT t).1, (hT t).2.1]
    ring
  obtain ⟨F, hF, hF0⟩ := hexact (fun e c => (g e c : ℚ))
    (fun e he => by
      have : ∀ t, em t ≠ e := fun t h => he ⟨t, h⟩
      simp [g, this])
    (fun τ => by exact_mod_cast hclosed τ) (fun t => by exact_mod_cast hneg t)
  have hx0 : ∀ t, x t = 0 := fun t => by
    have h : (g (em t) true : ℚ) = g (em t) false := by rw [hF, hF]
    have h' : g (em t) true = g (em t) false := by exact_mod_cast h
    rwa [hgsheet, hgsheet, if_pos rfl, if_neg Bool.false_ne_true, add_left_cancel_iff] at h'
  have hW0 : W = 0 := by simp [W, hx0]
  have hdiff : ∀ e, (pref (R e).top : ℚ) - F (R e).top =
      (pref (R e).bottom : ℚ) - F (R e).bottom := by
    intro e
    have h := hF e false
    simp only [g, g₀, hx0, hW0, zero_mul, sum_const_zero, ite_self, add_zero, zero_sub,
      neg_zero, zero_add] at h
    push_cast at h
    linarith
  have hconst : ∀ i j, pref (ψ i) = pref (ψ j) := fun i j => by
    have h := hconn (fun c => (pref c : ℚ) - F c) hdiff i j
    simp only [hF0, sub_zero] at h
    exact_mod_cast h
  have hcum : ∀ i, pref (ψ i) = ∑ j ∈ Iic i, a j := fun i => by
    simp only [pref, hψ.le_iff_le]
    rw [← sum_filter]
    exact sum_congr (by ext j; simp) fun _ _ => rfl
  have htot : ∑ j, a j = 0 := by linarith [hW, hW0]
  have hlast : pref (ψ ⟨n - 1, by omega⟩) = 0 := by
    rw [← htot]
    simp only [pref, hψ.le_iff_le]
    exact sum_congr rfl fun j _ => if_pos (Fin.le_def.2 (by simp; omega))
  have ha0 : ∀ i, a i = 0 := by
    intro i
    have hz : ∀ j, ∑ m ∈ Iic j, a m = 0 := fun j => by rw [← hcum, hconst j, hlast]
    have h := hz i
    rw [← Iio_insert, sum_insert (by simp)] at h
    suffices ∑ m ∈ Iio i, a m = 0 by linarith
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · refine sum_eq_zero fun m hm => ?_
      have : (m : ℕ) < (i : ℕ) := Fin.lt_def.1 (mem_Iio.1 hm)
      omega
    · rw [← hz ⟨(i : ℕ) - 1, by omega⟩]
      refine sum_congr (Finset.ext fun m => ?_) fun _ _ => rfl
      simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_def]
      omega
  exact hv0 (funext fun p => by rcases p with j | t; exacts [ha0 j, hx0 t])

end Grid
