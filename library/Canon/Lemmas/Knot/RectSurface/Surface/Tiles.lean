/-
Lemmas only: the tiles of the grid of sign framed rectilinear spine data.
-/
import Canon.Lemmas.Grid.TileSurface.RealTiles
import Canon.Lemmas.Knot.RectSurface.Surface.TileLines

/-!
# The tiles of a sign framed rectilinear spine

Every interval of rectilinear spine data gives a tile between the two sides of its line, or two
tiles if it passes a vertex, and every vertex gives the square of half side `2 η` about it.  With
the sign read from the normal field these tiles have the marks as their signed corners, so they
form a tiled surface of the diagram of the marks, with one tile fewer than `n + 2 g`.

* `Knot.SpineModel.exists_isTiling_of_marks`: the tiles.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Real

noncomputable section

namespace Knot.SpineModel

/-- A rectangle with chosen order of its sides and a sign. -/
structure Box where
  /-- The first vertical side. -/
  x₀ : ℝ
  /-- The second vertical side. -/
  x₁ : ℝ
  /-- The first horizontal side. -/
  y₀ : ℝ
  /-- The second horizontal side. -/
  y₁ : ℝ
  /-- The sign. -/
  sign : ℤˣ

/-- The unit with the sign of a number. -/
def sgnUnit (x : ℝ) : ℤˣ := if 0 < x then 1 else -1

theorem sgnUnit_of_pos {x : ℝ} (h : 0 < x) : sgnUnit x = 1 := if_pos h

theorem sgnUnit_of_not_pos {x : ℝ} (h : ¬ 0 < x) : sgnUnit x = -1 := if_neg h

open scoped Classical in
/-- The indicator of a place. -/
def spot (P Q : ℝ × ℝ) : ℤ := if Q = P then 1 else 0

/-- The signed corners of a box at a place. -/
def Box.chain (b : Box) (P : ℝ × ℝ) : ℤ :=
  (b.sign : ℤ) * (spot P (b.x₀, b.y₀) + spot P (b.x₁, b.y₁) - spot P (b.x₀, b.y₁) -
    spot P (b.x₁, b.y₀))

/-- Boxes with their sides on the lines of a diagram give a tiled surface of it. -/
theorem exists_isTiling_of_boxes {n : ℕ} (G : Grid.Diagram n) {α β : Fin n → ℝ}
    (hα : StrictMono α) (hβ : StrictMono β) {ι : Type*} [Fintype ι] (b : ι → Box)
    (hx : ∀ t, (b t).x₀ ≠ (b t).x₁) (hy : ∀ t, (b t).y₀ ≠ (b t).y₁)
    (hrange : ∀ t, (b t).x₀ ∈ range α ∧ (b t).x₁ ∈ range α ∧ (b t).y₀ ∈ range β ∧
      (b t).y₁ ∈ range β)
    (hX : ∀ t i, α i ∈ uIoo (b t).x₀ (b t).x₁ → β (G.X i) ∉ uIoo (b t).y₀ (b t).y₁)
    (hO : ∀ t i, α i ∈ uIoo (b t).x₀ (b t).x₁ → β (G.O i) ∉ uIoo (b t).y₀ (b t).y₁)
    (hcorner : ∀ t t', ∀ u ∈ ({(b t').x₀, (b t').x₁} : Set ℝ),
      ∀ v ∈ ({(b t').y₀, (b t').y₁} : Set ℝ),
      u ∈ uIoo (b t).x₀ (b t).x₁ → v ∉ uIoo (b t).y₀ (b t).y₁)
    (hsum : ∀ i j, ∑ t, (b t).chain (α i, β j) =
      (if G.X i = j then 1 else 0) - (if G.O i = j then 1 else 0)) :
    ∃ T : ι → Grid.RectB n, ∃ σ : ι → ℤˣ, G.IsTiling T σ := by
  classical
  let σ : ι → ℤˣ := fun t =>
    (b t).sign * sgnUnit ((b t).x₁ - (b t).x₀) * sgnUnit ((b t).y₁ - (b t).y₀)
  have hmin : ∀ {x y : ℝ} {s : Set ℝ}, x ∈ s → y ∈ s → min x y ∈ s ∧ max x y ∈ s :=
    fun {x y s} h1 h2 => ⟨by rcases min_choice x y with e | e <;> rw [e] <;> assumption,
      by rcases max_choice x y with e | e <;> rw [e] <;> assumption⟩
  obtain ⟨T, hT, -⟩ := G.exists_isTiling_of_positions hα hβ σ
    (x₀ := fun t => min (b t).x₀ (b t).x₁) (x₁ := fun t => max (b t).x₀ (b t).x₁)
    (y₀ := fun t => min (b t).y₀ (b t).y₁) (y₁ := fun t => max (b t).y₀ (b t).y₁)
    (fun t => min_lt_max.2 (hx t)) (fun t => min_lt_max.2 (hy t))
    (fun t => (hmin (hrange t).1 (hrange t).2.1).1) (fun t => (hmin (hrange t).1 (hrange t).2.1).2)
    (fun t => (hmin (hrange t).2.2.1 (hrange t).2.2.2).1)
    (fun t => (hmin (hrange t).2.2.1 (hrange t).2.2.2).2)
    hX hO
    (fun t t' u hu v hv => by
      have key : ∀ {x y w : ℝ}, w ∈ ({min x y, max x y} : Set ℝ) → w ∈ ({x, y} : Set ℝ) :=
        fun {x y w} hw => by
          rcases le_total x y with hle | hle <;> simp [hle] at hw ⊢ <;> tauto
      exact hcorner t t' u (key hu) v (key hv))
    (fun i j => by
      rw [← hsum i j]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [σ, Box.chain, spot, Prod.ext_iff]
      rcases (hx t).lt_or_gt with hxt | hxt <;> rcases (hy t).lt_or_gt with hyt | hyt <;>
        simp only [min_eq_left hxt.le, max_eq_right hxt.le, min_eq_right hxt.le,
          max_eq_left hxt.le, min_eq_left hyt.le, max_eq_right hyt.le, min_eq_right hyt.le,
          max_eq_left hyt.le, sgnUnit_of_pos, sgnUnit_of_not_pos, sub_pos, hxt, hyt, hxt.not_gt,
          hyt.not_gt, not_false_eq_true, mul_one, mul_neg, neg_mul, neg_neg,
          Units.val_neg] <;> ring)
  exact ⟨T, σ, hT⟩

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {η : ℝ} {k : ℕ}

/-! ### The boxes -/

/-- The outer offset line on the side `s` of the vertex `l`, vertical. -/
def outerX (d : SpineData) (η : ℝ) (l : ℕ) (s : Bool) : ℝ :=
  d.p l 0 + η * if s then 2 else -2

/-- The outer offset line on the side `s` of the vertex `l`, horizontal. -/
def outerY (d : SpineData) (η : ℝ) (l : ℕ) (s : Bool) : ℝ :=
  d.p l 1 + η * if s then 2 else -2

/-- The side of the horizontal line at which the vertical one ends at the joint `i`. -/
def jointY (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  lineY g r η k (horOf i) (horSide d r k i) true

open scoped Classical in
/-- The side of the vertical line at which the horizontal one ends at the joint `i`. -/
def jointX (d : SpineData) (r : ℕ → Rail) (η : ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  lineX r η k (vertOf i) (!decide (0 < d.ν k ((r k).τ i) 0 * d.ν k ((r k).τ i) 1))
    (vertSide d r k i)

open scoped Classical in
/-- The first tile of a vertical interval. -/
def vBox (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (k : ℕ) (q : ℤ) : Box where
  x₀ := lineX r η k q false (vertSide d r k (2 * q))
  x₁ := lineX r η k q true (vertSide d r k (2 * q))
  y₀ := jointY g d r η k (2 * q)
  y₁ := if HasVertexV r k q then outerY d η (k - 1) (vertSide d r k (2 * q))
    else jointY g d r η k (2 * q + 1)
  sign := sgnUnit (d.ν k ((r k).τ (2 * q)) 0)

/-- The tile of a vertical interval past the vertex `l`. -/
def vBox' (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (l : ℕ) (q : ℤ) : Box where
  x₀ := lineX r η (l + 1) q false (vertSide d r (l + 1) (2 * q + 1))
  x₁ := lineX r η (l + 1) q true (vertSide d r (l + 1) (2 * q + 1))
  y₀ := outerY d η l (vertSide d r (l + 1) (2 * q + 1))
  y₁ := jointY g d r η (l + 1) (2 * q + 1)
  sign := sgnUnit (d.ν (l + 1) ((r (l + 1)).τ (2 * q + 1)) 0)

open scoped Classical in
/-- The first tile of a horizontal interval. -/
def hBox (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (k : ℕ) (q : ℤ) : Box where
  x₀ := jointX d r η k (2 * q + 1)
  x₁ := if HasVertexH g r k q then outerX d η k (horSide d r k (2 * q + 1))
    else jointX d r η k (2 * q + 2)
  y₀ := lineY g r η k q (horSide d r k (2 * q + 1)) false
  y₁ := lineY g r η k q (horSide d r k (2 * q + 1)) true
  sign := -sgnUnit (d.ν k ((r k).τ (2 * q + 1)) 1)

/-- The tile of a horizontal interval past the vertex `l`. -/
def hBox' (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (l : ℕ) (q : ℤ) : Box where
  x₀ := outerX d η l (horSide d r l (2 * q + 2))
  x₁ := jointX d r η l (2 * q + 2)
  y₀ := lineY g r η l q (horSide d r l (2 * q + 2)) false
  y₁ := lineY g r η l q (horSide d r l (2 * q + 2)) true
  sign := -sgnUnit (d.ν l ((r l).τ (2 * q + 2)) 1)

/-- The square about the vertex `l`. -/
def squareBox (d : SpineData) (η : ℝ) (l : ℕ) : Box where
  x₀ := outerX d η l false
  x₁ := outerX d η l true
  y₀ := outerY d η l false
  y₁ := outerY d η l true
  sign := -sgnUnit (d.A l 0 * d.B l 1)

/-! ### The chains -/

/-- The end of a vertical tile at the joint `i`. -/
def vEnd (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (k : ℕ) (i : ℤ) (P : ℝ × ℝ) : ℤ :=
  (sgnUnit (d.ν k ((r k).τ i) 0) : ℤ) *
    (spot P (lineX r η k (vertOf i) true (vertSide d r k i), jointY g d r η k i) -
      spot P (lineX r η k (vertOf i) false (vertSide d r k i), jointY g d r η k i))

/-- The end of a horizontal tile at the joint `i`. -/
def hEnd (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (k : ℕ) (i : ℤ) (P : ℝ × ℝ) : ℤ :=
  (sgnUnit (d.ν k ((r k).τ i) 1) : ℤ) *
    (spot P (jointX d r η k i, lineY g r η k (horOf i) (horSide d r k i) true) -
      spot P (jointX d r η k i, lineY g r η k (horOf i) (horSide d r k i) false))

/-- What the vertical interval through the vertex `l` leaves there. -/
def vMid (d : SpineData) (η : ℝ) (l : ℕ) (P : ℝ × ℝ) : ℤ :=
  -(sgnUnit (d.A l 0 * d.B l 1) : ℤ) *
    (spot P (d.p l 0 + η * offsetX True true false, outerY d η l false) -
        spot P (d.p l 0 + η * offsetX True false false, outerY d η l false) -
      (spot P (d.p l 0 + η * offsetX True true true, outerY d η l true) -
        spot P (d.p l 0 + η * offsetX True false true, outerY d η l true)))

/-- What the horizontal interval through the vertex `l` leaves there. -/
def hMid (d : SpineData) (η : ℝ) (l : ℕ) (P : ℝ × ℝ) : ℤ :=
  -(sgnUnit (d.A l 0 * d.B l 1) : ℤ) *
    (spot P (outerX d η l false, d.p l 1 + η * offsetY True false true) -
        spot P (outerX d η l false, d.p l 1 + η * offsetY True false false) -
      (spot P (outerX d η l true, d.p l 1 + η * offsetY True true true) -
        spot P (outerX d η l true, d.p l 1 + η * offsetY True true false)))

open scoped Classical in
/-- The sign of a mark. -/
def markSign (p : Prop) : ℤ := if p then 1 else -1

/-- The ends at a joint have the marks of the joint as corners. -/
theorem joint_chain (k : ℕ) (i : ℤ) (h0 : d.ν k ((r k).τ i) 0 ≠ 0)
    (h1 : d.ν k ((r k).τ i) 1 ≠ 0) (P : ℝ × ℝ) :
    (if Even i then -1 else 1 : ℤ) * (vEnd g d r η k i P + hEnd g d r η k i P) =
      ∑ s : Bool, markSign (IsJointX d r k i s) * spot P (jointMark g d r η k i s) := by
  rw [Fintype.sum_bool]
  simp only [vEnd, hEnd, jointX, jointY, jointMark_eq, IsJointX, jointForward, jointSide,
    markSign]
  rcases h0.lt_or_gt with hu | hu <;> rcases h1.lt_or_gt with hw | hw
  · have hP : 0 < d.ν k ((r k).τ i) 0 * d.ν k ((r k).τ i) 1 := mul_pos_of_neg_of_neg hu hw
    by_cases he : Even i <;>
      simp [hP, he, hu, sgnUnit_of_not_pos hu.not_gt, sgnUnit_of_not_pos hw.not_gt] <;> ring
  · have hP : ¬ 0 < d.ν k ((r k).τ i) 0 * d.ν k ((r k).τ i) 1 :=
      (mul_neg_of_neg_of_pos hu hw).not_gt
    by_cases he : Even i <;>
      simp [hP, he, hu, sgnUnit_of_not_pos hu.not_gt, sgnUnit_of_pos hw] <;> ring
  · have hP : ¬ 0 < d.ν k ((r k).τ i) 0 * d.ν k ((r k).τ i) 1 :=
      (mul_neg_of_pos_of_neg hu hw).not_gt
    by_cases he : Even i <;>
      simp [hP, he, hu.not_gt, sgnUnit_of_pos hu, sgnUnit_of_not_pos hw.not_gt] <;> ring
  · have hP : 0 < d.ν k ((r k).τ i) 0 * d.ν k ((r k).τ i) 1 := mul_pos hu hw
    by_cases he : Even i <;>
      simp [hP, he, hu.not_gt, sgnUnit_of_pos hu, sgnUnit_of_pos hw] <;> ring

/-- The square and the ends about a vertex have the quadrant marks as corners. -/
theorem vertex_chain (l : ℕ) (P : ℝ × ℝ) :
    (squareBox d η l).chain P + vMid d η l P + hMid d η l P =
      ∑ sx : Bool, ∑ sy : Bool,
        markSign (IsQuadrantX d l sx sy) * spot P (quadrantMark d η l sx sy) := by
  simp only [Fintype.sum_bool]
  by_cases hs : 0 < d.A l 0 * d.B l 1 <;>
    simp [Box.chain, squareBox, vMid, hMid, markSign, IsQuadrantX, hs, sgnUnit, quadrantMark,
      outerX, outerY, offsetX, offsetY] <;> ring

namespace IsRectilinear

variable (h : IsRectilinear g a δ d r) (hf : IsSignFramed g d r)

include h hf

theorem sgnUnit_vertI (hk : k < 2 * g) (q : ℤ) :
    sgnUnit (d.ν k ((r k).τ (2 * q + 1)) 0) = sgnUnit (d.ν k ((r k).τ (2 * q)) 0) := by
  have hle : (r k).τ (2 * q) ≤ (r k).τ (2 * q + 1) :=
    ((h.rail k hk).strictMono (lt_add_one _)).le
  have hc : Continuous fun s => d.ν k s 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (h.data.smooth_ν k).continuous
  simp only [sgnUnit, pos_iff_pos_of_ne_zero hc (x := (r k).τ (2 * q + 1))
    (y := (r k).τ (2 * q)) fun t ht => hf.vertical k hk q t (uIcc_subset_Icc
      (right_mem_Icc.2 hle) (left_mem_Icc.2 hle) ht)]

theorem sgnUnit_horI (hk : k < 2 * g) (q : ℤ) :
    sgnUnit (d.ν k ((r k).τ (2 * q + 2)) 1) = sgnUnit (d.ν k ((r k).τ (2 * q + 1)) 1) := by
  have hle : (r k).τ (2 * q + 1) ≤ (r k).τ (2 * q + 2) :=
    ((h.rail k hk).strictMono (by omega)).le
  have hc : Continuous fun s => d.ν k s 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (h.data.smooth_ν k).continuous
  simp only [sgnUnit, pos_iff_pos_of_ne_zero hc (x := (r k).τ (2 * q + 2))
    (y := (r k).τ (2 * q + 1)) fun t ht => hf.horizontal k hk q t (uIcc_subset_Icc
      (right_mem_Icc.2 hle) (left_mem_Icc.2 hle) ht)]

theorem vBox_chain (hk : k < 2 * g) {q : ℤ} (hv : ¬ HasVertexV r k q) (P : ℝ × ℝ) :
    (vBox g d r η k q).chain P =
      vEnd g d r η k (2 * q + 1) P - vEnd g d r η k (2 * q) P := by
  simp only [Box.chain, vBox, vEnd, vertOf_two_mul, vertOf_two_mul_add_one,
    h.sgnUnit_vertI hf hk q, lineX, offsetX, hv, if_false]
  ring

theorem hBox_chain (hk : k < 2 * g) {q : ℤ} (hv : ¬ HasVertexH g r k q) (P : ℝ × ℝ) :
    (hBox g d r η k q).chain P =
      hEnd g d r η k (2 * q + 1) P - hEnd g d r η k (2 * q + 2) P := by
  simp only [Box.chain, hBox, hEnd, horOf_two_mul_add_one,
    show horOf (2 * q + 2) = q by rw [horOf]; omega,
    h.sgnUnit_horI hf hk q, lineY, offsetY, hv, if_false, Units.val_neg]
  ring

omit hf in
theorem hEnd_add (hk : k < 2 * g) (i n : ℤ) (P : ℝ × ℝ) :
    hEnd g d r η k (i + n * (2 * (r k).m)) P = hEnd g d r η k i P := by
  have hh : horOf (i + n * (2 * (r k).m)) = horOf i + n * (r k).m := by
    rw [horOf, horOf, show i + n * (2 * (r k).m) - 1 = i - 1 + n * (r k).m * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  have hv : vertOf (i + n * (2 * (r k).m)) = vertOf i + n * (r k).m := by
    rw [vertOf, vertOf, show i + n * (2 * (r k).m) = i + n * (r k).m * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  simp only [hEnd, jointX, hh, hv, h.ν_add hk, h.lineX_add hk, h.lineY_add hk,
    h.vertSide_add hk, h.horSide_add hk]

variable (hr : IsRoots g a) (hδ : 0 ≤ δ)

include hr hδ

theorem vBox_chain_add (hk : k + 1 < 2 * g) {q : ℤ} (hv : HasVertexV r (k + 1) q) (P : ℝ × ℝ) :
    (vBox g d r η (k + 1) q).chain P + (vBox' g d r η k q).chain P =
      vEnd g d r η (k + 1) (2 * q + 1) P - vEnd g d r η (k + 1) (2 * q) P + vMid d η k P := by
  obtain ⟨hX, hside, hsign⟩ := h.vertex_vertical hf hr hδ hk hv
  have hR := h.rail (k + 1) hk
  have hu := hsign _ (left_mem_Icc.2 (hR.strictMono (lt_add_one (2 * q))).le)
  simp only [Box.chain, vBox, vBox', vEnd, vertOf_two_mul, vertOf_two_mul_add_one,
    h.sgnUnit_vertI hf hk q, lineX, hX, propext (iff_true_intro hv), add_tsub_cancel_right,
    vertSide, (hR.start_vertI q).2, (hR.end_vertI q).2, vMid]
  rcases hside with ⟨hΔ, h1, h2⟩ | ⟨hΔ, h1, h2⟩ <;> by_cases hs : 0 < d.A k 0 * d.B k 1 <;>
    simp only [hs, hΔ, hΔ.not_gt, true_iff, false_iff, not_true] at hu <;>
    simp [h2, h1.not_gt, sgnUnit, hu, hs] <;> ring

theorem hBox_chain_add (hk : k + 1 < 2 * g) {q : ℤ} (hv : HasVertexH g r k q) (P : ℝ × ℝ) :
    (hBox g d r η k q).chain P + (hBox' g d r η k q).chain P =
      hEnd g d r η k (2 * q + 1) P - hEnd g d r η k (2 * q + 2) P + hMid d η k P := by
  have hk' : k < 2 * g := by omega
  obtain ⟨hY, hside, hsign⟩ := h.vertex_horizontal hf hr hδ hk hv
  have hR := h.rail k hk'
  have hu := hsign _ (left_mem_Icc.2
    (hR.strictMono (show 2 * q + 1 < 2 * q + 2 by omega)).le)
  have hend : d.c k ((r k).τ (2 * q + 2)) 0 = (r k).X (q + 1) := by
    rw [show 2 * q + 2 = 2 * (q + 1) by ring]
    exact (hR.start_vertI (q + 1)).1
  simp only [Box.chain, hBox, hBox', hEnd, horOf_two_mul_add_one,
    show horOf (2 * q + 2) = q by rw [horOf]; omega,
    h.sgnUnit_horI hf hk' q, lineY, hY, propext (iff_true_intro hv),
    horSide, (hR.end_vertI q).1, hend, hMid]
  rcases hside with ⟨hΔ, h1, h2⟩ | ⟨hΔ, h1, h2⟩ <;> by_cases hs : 0 < d.A k 0 * d.B k 1 <;>
    simp only [hs, hΔ, hΔ.not_gt, true_iff, false_iff, not_true] at hu <;>
    simp [h2, h1.not_gt, sgnUnit, hu, hs] <;> ring

/-! ### The sums -/

open scoped Classical in
/-- The first tiles of one circle, and the second ones of its two vertices. -/
theorem circle_chain (hk : k < 2 * g) {qV qH : ℕ → ℤ}
    (hqV : ∀ l, l + 1 < 2 * g → ∃ q : Fin (r (l + 1)).m, (q : ℤ) = qV l ∧
      HasVertexV r (l + 1) q ∧ ∀ q' : Fin (r (l + 1)).m, HasVertexV r (l + 1) q' → q' = q)
    (hqH : ∀ l, l + 1 < 2 * g → ∃ q : Fin (r l).m, (q : ℤ) = qH l ∧
      HasVertexH g r l q ∧ ∀ q' : Fin (r l).m, HasVertexH g r l q' → q' = q)
    (P : ℝ × ℝ) :
    ∑ q : Fin (r k).m, ((vBox g d r η k q).chain P + (hBox g d r η k q).chain P) =
      ∑ q : Fin (r k).m, ∑ b : Bool, ∑ s : Bool,
          markSign (IsJointX d r k (jointIndex (q : ℤ) b) s) *
            spot P (jointMark g d r η k (jointIndex (q : ℤ) b) s) +
        (if 0 < k then vMid d η (k - 1) P - (vBox' g d r η (k - 1) (qV (k - 1))).chain P else 0) +
        (if k + 1 < 2 * g then hMid d η k P - (hBox' g d r η k (qH k)).chain P else 0) := by
  set m := (r k).m
  set cV := if 0 < k then vMid d η (k - 1) P - (vBox' g d r η (k - 1) (qV (k - 1))).chain P
    else 0 with hcV
  set cH := if k + 1 < 2 * g then hMid d η k P - (hBox' g d r η k (qH k)).chain P else 0 with hcH
  have eV : ∀ q : Fin m, (vBox g d r η k q).chain P = vEnd g d r η k (2 * (q : ℤ) + 1) P -
      vEnd g d r η k (2 * (q : ℤ)) P + if HasVertexV r k q then cV else 0 := by
    intro q
    split_ifs with hv
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := hv.1; omega⟩
      obtain ⟨q₀, e, -, huq⟩ := hqV l hk
      rw [hcV, if_pos l.succ_pos, add_tsub_cancel_right, ← e, ← huq q hv]
      linarith [h.vBox_chain_add hf hr hδ (η := η) hk hv P]
    · rw [add_zero, h.vBox_chain hf hk hv]
  have eH : ∀ q : Fin m, (hBox g d r η k q).chain P = hEnd g d r η k (2 * (q : ℤ) + 1) P -
      hEnd g d r η k (2 * (q : ℤ) + 2) P + if HasVertexH g r k q then cH else 0 := by
    intro q
    split_ifs with hv
    · obtain ⟨q₀, e, -, huq⟩ := hqH k hv.1
      rw [hcH, if_pos hv.1, ← e, ← huq q hv]
      linarith [h.hBox_chain_add hf hr hδ (η := η) hv.1 hv P]
    · rw [add_zero, h.hBox_chain hf hk hv]
  have sV : (∑ q : Fin m, if HasVertexV r k q then cV else 0) = cV := by
    by_cases hk0 : 0 < k
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      obtain ⟨q₀, -, hv, huq⟩ := hqV l hk
      rw [Fintype.sum_eq_single q₀ fun q hq => if_neg fun hq' => hq (huq q hq'), if_pos hv]
    · rw [hcV, if_neg hk0]
      simp
  have sH : (∑ q : Fin m, if HasVertexH g r k q then cH else 0) = cH := by
    by_cases hk0 : k + 1 < 2 * g
    · obtain ⟨q₀, -, hv, huq⟩ := hqH k hk0
      rw [Fintype.sum_eq_single q₀ fun q hq => if_neg fun hq' => hq (huq q hq'), if_pos hv]
    · rw [hcH, if_neg hk0]
      simp
  have shift : ∑ q : Fin m, hEnd g d r η k (2 * (q : ℤ) + 2) P =
      ∑ q : Fin m, hEnd g d r η k (2 * (q : ℤ)) P := by
    have hz : hEnd g d r η k (2 * (m : ℤ)) P = hEnd g d r η k 0 P := by
      have := h.hEnd_add hk (η := η) 0 1 P
      rwa [zero_add, one_mul] at this
    rw [Fin.sum_univ_eq_sum_range fun q : ℕ => hEnd g d r η k (2 * (q : ℤ) + 2) P,
      Fin.sum_univ_eq_sum_range fun q : ℕ => hEnd g d r η k (2 * (q : ℤ)) P]
    have e1 := Finset.sum_range_succ' (fun q : ℕ => hEnd g d r η k (2 * (q : ℤ)) P) m
    rw [Finset.sum_range_succ, hz] at e1
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Nat.cast_zero, mul_zero] at e1
    linarith
  have hJ : ∀ q : Fin m, ∑ b : Bool, ∑ s : Bool,
      markSign (IsJointX d r k (jointIndex (q : ℤ) b) s) *
        spot P (jointMark g d r η k (jointIndex (q : ℤ) b) s) =
      (vEnd g d r η k (2 * (q : ℤ) + 1) P - vEnd g d r η k (2 * (q : ℤ)) P) +
      (hEnd g d r η k (2 * (q : ℤ) + 1) P - hEnd g d r η k (2 * (q : ℤ)) P) := by
    intro q
    have hR := (h.rail k hk).strictMono
    have j1 := joint_chain (g := g) (η := η) k (2 * (q : ℤ) + 1)
      (hf.vertical k hk q _ (right_mem_Icc.2 (hR (lt_add_one _)).le))
      (hf.horizontal k hk q _ (left_mem_Icc.2 (hR (show 2 * (q : ℤ) + 1 < 2 * q + 2 by omega)).le))
      P
    have j0 := joint_chain (g := g) (η := η) k (2 * (q : ℤ))
      (hf.vertical k hk q _ (left_mem_Icc.2 (hR (lt_add_one _)).le))
      (hf.horizontal k hk ((q : ℤ) - 1) _ ⟨hR.monotone (by omega), hR.monotone (by omega)⟩) P
    rw [if_neg (by simp)] at j1
    rw [if_pos (even_two_mul _)] at j0
    simp only [Fintype.sum_bool] at j0 j1
    simp only [Fintype.sum_bool, jointIndex, if_true, Bool.false_eq_true, if_false, add_zero]
    rw [← j0, ← j1]
    ring
  simp only [eV, eH, hJ, Finset.sum_add_distrib, Finset.sum_sub_distrib, sV, sH, shift]
  ring

end IsRectilinear

/-! ### Good boxes -/

/-- The box lies between neighbouring lines of the marks and has its corners at places. -/
structure IsGoodBox (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (b : Box) : Prop where
  x_ne : b.x₀ ≠ b.x₁
  y_ne : b.y₀ ≠ b.y₁
  x_mem : ∀ u ∈ ({b.x₀, b.x₁} : Set ℝ), ∃ P ∈ xMarks g d r η ∪ oMarks g d r η, P.1 = u
  y_mem : ∀ v ∈ ({b.y₀, b.y₁} : Set ℝ), ∃ P ∈ xMarks g d r η ∪ oMarks g d r η, P.2 = v
  spots : ∀ u ∈ ({b.x₀, b.x₁} : Set ℝ), ∀ v ∈ ({b.y₀, b.y₁} : Set ℝ), IsTileSpot g d r η (u, v)
  clear : ∀ P, IsTileSpot g d r η P → P.1 ∈ uIoo b.x₀ b.x₁ → P.2 ∉ uIoo b.y₀ b.y₁

theorem jointMark_mem (hk : k < 2 * g) (i : ℤ) (s : Bool) :
    jointMark g d r η k i s ∈ xMarks g d r η ∪ oMarks g d r η := by
  by_cases hX : IsJointX d r k i s
  exacts [Or.inl (Or.inl ⟨k, hk, i, s, hX, rfl⟩), Or.inr (Or.inl ⟨k, hk, i, s, hX, rfl⟩)]

theorem quadrantMark_mem (hk : k + 1 < 2 * g) (sx sy : Bool) :
    quadrantMark d η k sx sy ∈ xMarks g d r η ∪ oMarks g d r η := by
  by_cases hX : IsQuadrantX d k sx sy
  exacts [Or.inl (Or.inr ⟨k, hk, sx, sy, hX, rfl⟩), Or.inr (Or.inr ⟨k, hk, sx, sy, hX, rfl⟩)]

theorem exists_fst_lineX (hk : k < 2 * g) (i : ℤ) (s : Bool) :
    ∃ P ∈ xMarks g d r η ∪ oMarks g d r η,
      P.1 = lineX r η k (vertOf i) s (vertSide d r k i) :=
  ⟨_, jointMark_mem hk i s, rfl⟩

theorem exists_snd_lineY (hk : k < 2 * g) (i : ℤ) (s : Bool) :
    ∃ P ∈ xMarks g d r η ∪ oMarks g d r η,
      P.2 = lineY g r η k (horOf i) (horSide d r k i) s := by
  refine ⟨_, jointMark_mem hk i (jointSide d r k i s), ?_⟩
  rw [jointMark_eq]
  show lineY g r η k (horOf i) _ (jointSide d r k i (jointSide d r k i s)) = _
  rw [show jointSide d r k i (jointSide d r k i s) = s by unfold jointSide; split_ifs <;> simp]

theorem exists_fst_outerX (hk : k + 1 < 2 * g) (s : Bool) :
    ∃ P ∈ xMarks g d r η ∪ oMarks g d r η, P.1 = outerX d η k s := by
  cases s
  · exact ⟨_, quadrantMark_mem hk false true, by simp [quadrantMark, outerX, offsetX]⟩
  · exact ⟨_, quadrantMark_mem hk true false, by simp [quadrantMark, outerX, offsetX]⟩

theorem exists_snd_outerY (hk : k + 1 < 2 * g) (s : Bool) :
    ∃ P ∈ xMarks g d r η ∪ oMarks g d r η, P.2 = outerY d η k s := by
  cases s
  · exact ⟨_, quadrantMark_mem hk false false, by simp [quadrantMark, outerY, offsetY]⟩
  · exact ⟨_, quadrantMark_mem hk true true, by simp [quadrantMark, outerY, offsetY]⟩

theorem isOffset_outer (s : Bool) :
    IsOffset (if s then 2 else -2) ∧ ((if s then (2 : ℝ) else -2) = 2 ∨
      (if s then (2 : ℝ) else -2) = -2) := by
  unfold IsOffset
  cases s <;> simp

theorem isTileSpot_lineX_lineY (hk : k < 2 * g) (q q' : ℤ) (s sy sx t : Bool) :
    IsTileSpot g d r η (lineX r η k q s sy, lineY g r η k q' sx t) :=
  Or.inl ⟨k, hk, _, _, _, _, isOffset_offsetX _ _ _, isOffset_offsetY _ _ _, rfl⟩

theorem lineX_ne (hη : IsGap g r η) (k : ℕ) (q : ℤ) (sy : Bool) :
    lineX r η k q false sy ≠ lineX r η k q true sy := fun e =>
  Bool.false_ne_true (offsetX_injective _ sy (mul_left_cancel₀ hη.pos.ne' (add_left_cancel e)))

theorem lineY_ne (hη : IsGap g r η) (k : ℕ) (q : ℤ) (sx : Bool) :
    lineY g r η k q sx false ≠ lineY g r η k q sx true := fun e => by
  have e' := mul_left_cancel₀ hη.pos.ne' (add_left_cancel e)
  by_cases hc : HasVertexH g r k q <;> cases sx <;> norm_num [offsetY, hc] at e'

namespace IsRectilinear

variable (h : IsRectilinear g a δ d r) (hf : IsSignFramed g d r) (hr : IsRoots g a)
  (hδ : 0 ≤ δ) (hη : IsGap g r η)

include h hf hr hδ hη

omit hη in
theorem isTileSpot_lineX_outerY (hk : k + 1 < 2 * g) {q : ℤ} (hv : HasVertexV r (k + 1) q)
    (s sy t : Bool) : IsTileSpot g d r η (lineX r η (k + 1) q s sy, outerY d η k t) :=
  Or.inr ⟨k, hk, _, _, isOffset_offsetX (HasVertexV r (k + 1) q) s sy, (isOffset_outer t).1,
    Or.inr (isOffset_outer t).2, by
      rw [lineX, (h.vertex_vertical hf hr hδ hk hv).1]; rfl⟩

omit hη in
theorem isTileSpot_outerX_lineY (hk : k + 1 < 2 * g) {q : ℤ} (hv : HasVertexH g r k q)
    (t sx s : Bool) : IsTileSpot g d r η (outerX d η k t, lineY g r η k q sx s) :=
  Or.inr ⟨k, hk, _, _, (isOffset_outer t).1, isOffset_offsetY (HasVertexH g r k q) sx s,
    Or.inl (isOffset_outer t).2, by
      rw [lineY, (h.vertex_horizontal hf hr hδ hk hv).1]; rfl⟩

omit hf hr hδ in
theorem jointY_ne_jointY (hk : k < 2 * g) (q : ℤ) :
    jointY g d r η k (2 * q) ≠ jointY g d r η k (2 * q + 1) := by
  intro e
  rw [jointY, jointY, horOf_two_mul, horOf_two_mul_add_one, lineY, lineY] at e
  exact (h.rail k hk).Y_ne q (hη.eq_of_Y_near h hk hk
    (abs_sub_lt_of_offset_eq hη e (isOffset_offsetY _ _ _) (isOffset_offsetY _ _ _))).2.2

omit hf hr hδ in
theorem jointX_ne_jointX (hk : k < 2 * g) (q : ℤ) :
    jointX d r η k (2 * q + 1) ≠ jointX d r η k (2 * q + 2) := by
  intro e
  rw [jointX, jointX, vertOf_two_mul_add_one, show 2 * q + 2 = 2 * (q + 1) by ring,
    vertOf_two_mul, lineX, lineX] at e
  exact (h.rail k hk).X_ne q (hη.eq_of_X_near h hk hk
    (abs_sub_lt_of_offset_eq hη e (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _))).2.2

theorem jointY_ne_outerY (hk : k + 1 < 2 * g) (i : ℤ) (t : Bool) :
    jointY g d r η (k + 1) i ≠ outerY d η k t := by
  intro e
  obtain ⟨q, hq, -⟩ := h.existsUnique_hasVertexH hδ hk
  rw [jointY, lineY, outerY, ← (h.vertex_horizontal hf hr hδ hk hq).1] at e
  have := (hη.eq_of_Y_near h hk (by omega) (abs_sub_lt_of_offset_eq hη e
    (isOffset_offsetY _ _ _) (isOffset_outer t).1)).1
  omega

theorem jointX_ne_outerX (hk : k + 1 < 2 * g) (i : ℤ) (t : Bool) :
    jointX d r η k i ≠ outerX d η k t := by
  intro e
  obtain ⟨q, hq, -⟩ := h.existsUnique_hasVertexV hδ hk
  rw [jointX, lineX, outerX, ← (h.vertex_vertical hf hr hδ hk hq).1] at e
  have := (hη.eq_of_X_near h (by omega) hk (abs_sub_lt_of_offset_eq hη e
    (isOffset_offsetX _ _ _) (isOffset_outer t).1)).1
  omega

theorem isGoodBox_vBox (hk : k < 2 * g) (q : ℤ) : IsGoodBox g d r η (vBox g d r η k q) := by
  by_cases hv : HasVertexV r k q
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := hv.1; omega⟩
    refine ⟨lineX_ne hη _ _ _, ?_, ?_, ?_, ?_,
      fun P hP hP1 => absurd hP1 (h.notMem_strip_fst hη hf hr hδ hP hk q _)⟩
    all_goals simp only [vBox, if_pos hv, add_tsub_cancel_right, mem_insert_iff,
      mem_singleton_iff]
    · exact h.jointY_ne_outerY hf hr hδ hη hk _ _
    · rintro u (rfl | rfl) <;>
      · have := exists_fst_lineX (d := d) (r := r) (η := η) hk (2 * q)
        rw [vertOf_two_mul] at this
        exact this _
    · rintro v (rfl | rfl)
      exacts [exists_snd_lineY hk _ _, exists_snd_outerY hk _]
    · rintro u (rfl | rfl) v (rfl | rfl)
      all_goals first
        | exact isTileSpot_lineX_lineY hk _ _ _ _ _ _
        | exact h.isTileSpot_lineX_outerY hf hr hδ hk hv _ _ _
  · refine ⟨lineX_ne hη _ _ _, ?_, ?_, ?_, ?_,
      fun P hP hP1 => absurd hP1 (h.notMem_strip_fst hη hf hr hδ hP hk q _)⟩
    all_goals simp only [vBox, if_neg hv, mem_insert_iff, mem_singleton_iff]
    · exact h.jointY_ne_jointY hη hk q
    · rintro u (rfl | rfl) <;>
      · have := exists_fst_lineX (d := d) (r := r) (η := η) hk (2 * q)
        rw [vertOf_two_mul] at this
        exact this _
    · rintro v (rfl | rfl) <;> exact exists_snd_lineY hk _ _
    · rintro u (rfl | rfl) v (rfl | rfl) <;> exact isTileSpot_lineX_lineY hk _ _ _ _ _ _

theorem isGoodBox_vBox' (hk : k + 1 < 2 * g) {q : ℤ} (hv : HasVertexV r (k + 1) q) :
    IsGoodBox g d r η (vBox' g d r η k q) := by
  refine ⟨lineX_ne hη _ _ _, (h.jointY_ne_outerY hf hr hδ hη hk _ _).symm, ?_, ?_, ?_,
    fun P hP hP1 => absurd hP1 (h.notMem_strip_fst hη hf hr hδ hP hk q _)⟩
  all_goals simp only [vBox', mem_insert_iff, mem_singleton_iff]
  · rintro u (rfl | rfl) <;>
    · have := exists_fst_lineX (d := d) (r := r) (η := η) hk (2 * q + 1)
      rw [vertOf_two_mul_add_one] at this
      exact this _
  · rintro v (rfl | rfl)
    exacts [exists_snd_outerY hk _, exists_snd_lineY hk _ _]
  · rintro u (rfl | rfl) v (rfl | rfl)
    all_goals first
      | exact isTileSpot_lineX_lineY hk _ _ _ _ _ _
      | exact h.isTileSpot_lineX_outerY hf hr hδ hk hv _ _ _

theorem isGoodBox_hBox (hk : k < 2 * g) (q : ℤ) : IsGoodBox g d r η (hBox g d r η k q) := by
  by_cases hv : HasVertexH g r k q
  · refine ⟨?_, lineY_ne hη _ _ _, ?_, ?_, ?_,
      fun P hP _ => h.notMem_strip_snd hη hf hr hδ hP hk q _⟩
    all_goals simp only [hBox, if_pos hv, mem_insert_iff, mem_singleton_iff]
    · exact h.jointX_ne_outerX hf hr hδ hη hv.1 _ _
    · rintro u (rfl | rfl)
      exacts [exists_fst_lineX hk _ _, exists_fst_outerX hv.1 _]
    · rintro v (rfl | rfl) <;>
      · have := exists_snd_lineY (d := d) (r := r) (η := η) hk (2 * q + 1)
        rw [horOf_two_mul_add_one] at this
        exact this _
    · rintro u (rfl | rfl) v (rfl | rfl)
      all_goals first
        | exact isTileSpot_lineX_lineY hk _ _ _ _ _ _
        | exact h.isTileSpot_outerX_lineY hf hr hδ hv.1 hv _ _ _
  · refine ⟨?_, lineY_ne hη _ _ _, ?_, ?_, ?_,
      fun P hP _ => h.notMem_strip_snd hη hf hr hδ hP hk q _⟩
    all_goals simp only [hBox, if_neg hv, mem_insert_iff, mem_singleton_iff]
    · exact h.jointX_ne_jointX hη hk q
    · rintro u (rfl | rfl) <;> exact exists_fst_lineX hk _ _
    · rintro v (rfl | rfl) <;>
      · have := exists_snd_lineY (d := d) (r := r) (η := η) hk (2 * q + 1)
        rw [horOf_two_mul_add_one] at this
        exact this _
    · rintro u (rfl | rfl) v (rfl | rfl) <;> exact isTileSpot_lineX_lineY hk _ _ _ _ _ _

theorem isGoodBox_hBox' (hk : k + 1 < 2 * g) {q : ℤ} (hv : HasVertexH g r k q) :
    IsGoodBox g d r η (hBox' g d r η k q) := by
  have hk' : k < 2 * g := by omega
  refine ⟨(h.jointX_ne_outerX hf hr hδ hη hk _ _).symm, lineY_ne hη _ _ _, ?_, ?_, ?_,
    fun P hP _ => h.notMem_strip_snd hη hf hr hδ hP hk' q _⟩
  all_goals simp only [hBox', mem_insert_iff, mem_singleton_iff]
  · rintro u (rfl | rfl)
    exacts [exists_fst_outerX hk _, exists_fst_lineX hk' _ _]
  · rintro v (rfl | rfl) <;>
    · have := exists_snd_lineY (d := d) (r := r) (η := η) hk' (2 * q + 2)
      rw [show horOf (2 * q + 2) = q by rw [horOf]; omega] at this
      exact this _
  · rintro u (rfl | rfl) v (rfl | rfl)
    all_goals first
      | exact isTileSpot_lineX_lineY hk' _ _ _ _ _ _
      | exact h.isTileSpot_outerX_lineY hf hr hδ hk hv _ _ _

theorem isGoodBox_squareBox (hk : k + 1 < 2 * g) : IsGoodBox g d r η (squareBox d η k) := by
  have hpos := hη.pos
  refine ⟨?_, ?_, ?_, ?_, ?_, fun P hP hP1 => ?_⟩
  · simp only [squareBox, outerX, Bool.false_eq_true, if_false, if_true]
    intro e; linarith
  · simp only [squareBox, outerY, Bool.false_eq_true, if_false, if_true]
    intro e; linarith
  · simp only [squareBox, mem_insert_iff, mem_singleton_iff]
    rintro u (rfl | rfl) <;> exact exists_fst_outerX hk _
  · simp only [squareBox, mem_insert_iff, mem_singleton_iff]
    rintro v (rfl | rfl) <;> exact exists_snd_outerY hk _
  · simp only [squareBox, mem_insert_iff, mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;>
      exact Or.inr ⟨k, hk, _, _, (isOffset_outer _).1, (isOffset_outer _).1,
        Or.inl (isOffset_outer _).2, rfl⟩
  · have key := h.notMem_square hη hf hr hδ hP hk
    simp only [squareBox, outerX, outerY, Bool.false_eq_true, if_false, if_true] at hP1 ⊢
    exact key hP1

end IsRectilinear

/-- The tiles: one of every interval of one period and three of every vertex. -/
abbrev TileIndex (g : ℕ) (r : ℕ → Rail) : Type :=
  (Σ k : Fin (2 * g), Fin (r k).m × Bool) ⊕ (Fin (2 * g - 1) × Option Bool)

/-- The box of a tile. -/
def tileBox (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (qV qH : ℕ → ℤ) :
    TileIndex g r → Box
  | .inl ⟨k, q, b⟩ => if b then vBox g d r η k (q : ℤ) else hBox g d r η k (q : ℤ)
  | .inr (l, none) => squareBox d η l
  | .inr (l, some b) => if b then vBox' g d r η l (qV l) else hBox' g d r η l (qH l)

open scoped Classical in
/-- The signed marks at a place are `X - O`. -/
theorem sum_markSign {M : Type*} [Fintype M] {f : M → ℝ × ℝ} (hf : Function.Injective f)
    (p : M → Prop) (P : ℝ × ℝ) :
    ∑ μ, markSign (p μ) * spot P (f μ) = (if P ∈ f '' {μ | p μ} then 1 else 0) -
      (if P ∈ f '' {μ | ¬ p μ} then 1 else 0) := by
  by_cases hP : ∃ μ, f μ = P
  · obtain ⟨μ, rfl⟩ := hP
    rw [Fintype.sum_eq_single μ fun ν hν => by rw [spot, if_neg (hf.ne hν), mul_zero]]
    simp only [hf.mem_set_image, mem_ofPred_eq, spot, if_true, mul_one, markSign]
    by_cases hp : p μ <;> simp [hp]
  · simp only [not_exists] at hP
    rw [Finset.sum_eq_zero fun μ _ => by rw [spot, if_neg (hP μ), mul_zero],
      if_neg fun hm => by obtain ⟨μ, -, e⟩ := hm; exact hP μ e,
      if_neg fun hm => by obtain ⟨μ, -, e⟩ := hm; exact hP μ e, sub_zero]

/-- **The tiles of sign framed rectilinear data form a tiled surface of the diagram of the
marks.** -/
theorem exists_isTiling_of_marks (hr : IsRoots g a) (hδ : 0 ≤ δ)
    (h : IsRectilinear g a δ d r) (hf : IsSignFramed g d r) (hη : IsGap g r η) {n : ℕ}
    {G : Grid.Diagram n} {α β : Fin n → ℝ} (hα : StrictMono α) (hβ : StrictMono β)
    (hX : range (fun i => (α i, β (G.X i))) = xMarks g d r η)
    (hO : range (fun i => (α i, β (G.O i))) = oMarks g d r η) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → Grid.RectB n) (σ : ι → ℤˣ),
      G.IsTiling T σ ∧ Fintype.card ι + 1 = n + 2 * g := by
  classical
  have exV : ∀ l, ∃ z : ℤ, l + 1 < 2 * g → ∃ q : Fin (r (l + 1)).m, (q : ℤ) = z ∧
      HasVertexV r (l + 1) q ∧ ∀ q' : Fin (r (l + 1)).m, HasVertexV r (l + 1) q' → q' = q :=
    fun l => if hl : l + 1 < 2 * g then
      have ⟨q, h1, h2⟩ := h.existsUnique_hasVertexV hδ hl
      ⟨(q : ℤ), fun _ => ⟨q, rfl, h1, h2⟩⟩
    else ⟨0, fun hl' => absurd hl' hl⟩
  have exH : ∀ l, ∃ z : ℤ, l + 1 < 2 * g → ∃ q : Fin (r l).m, (q : ℤ) = z ∧
      HasVertexH g r l q ∧ ∀ q' : Fin (r l).m, HasVertexH g r l q' → q' = q :=
    fun l => if hl : l + 1 < 2 * g then
      have ⟨q, h1, h2⟩ := h.existsUnique_hasVertexH hδ hl
      ⟨(q : ℤ), fun _ => ⟨q, rfl, h1, h2⟩⟩
    else ⟨0, fun hl' => absurd hl' hl⟩
  choose qV hqV using exV
  choose qH hqH using exH
  set b := tileBox g d r η qV qH with hb
  have good : ∀ t, IsGoodBox g d r η (b t) := by
    rintro (⟨k, q, _ | _⟩ | ⟨l, _ | _ | _⟩)
    · exact h.isGoodBox_hBox hf hr hδ hη k.isLt _
    · exact h.isGoodBox_vBox hf hr hδ hη k.isLt _
    · exact h.isGoodBox_squareBox hf hr hδ hη (by omega)
    · obtain ⟨q, e, hq, -⟩ := hqH l (by omega)
      exact h.isGoodBox_hBox' hf hr hδ hη (by omega) (e ▸ hq)
    · obtain ⟨q, e, hq, -⟩ := hqV l (by omega)
      exact h.isGoodBox_vBox' hf hr hδ hη (by omega) (e ▸ hq)
  have hα' : ∀ P ∈ xMarks g d r η ∪ oMarks g d r η, P.1 ∈ range α ∧ P.2 ∈ range β := by
    rw [← hX, ← hO]
    rintro P (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨mem_range_self _, mem_range_self _⟩
  have hspot : ∀ P ∈ xMarks g d r η ∪ oMarks g d r η, IsTileSpot g d r η P := by
    rintro P ((⟨k, hk, i, s, -, rfl⟩ | ⟨k, hk, sx, sy, -, rfl⟩) |
      (⟨k, hk, i, s, -, rfl⟩ | ⟨k, hk, sx, sy, -, rfl⟩))
    exacts [isTileSpot_jointMark hk i s, isTileSpot_quadrantMark hk sx sy,
      isTileSpot_jointMark hk i s, isTileSpot_quadrantMark hk sx sy]
  have hinj := h.markAt_injective hη hf hr hδ
  obtain ⟨T, σ, hT⟩ := exists_isTiling_of_boxes G hα hβ b (fun t => (good t).x_ne)
    (fun t => (good t).y_ne)
    (fun t => by
      obtain ⟨P, hP, e₀⟩ := (good t).x_mem _ (mem_insert _ _)
      obtain ⟨Q, hQ, e₁⟩ := (good t).x_mem _ (mem_insert_of_mem _ rfl)
      obtain ⟨R, hR, e₂⟩ := (good t).y_mem _ (mem_insert _ _)
      obtain ⟨S, hS, e₃⟩ := (good t).y_mem _ (mem_insert_of_mem _ rfl)
      exact ⟨e₀ ▸ (hα' P hP).1, e₁ ▸ (hα' Q hQ).1, e₂ ▸ (hα' R hR).2, e₃ ▸ (hα' S hS).2⟩)
    (fun t i => (good t).clear (α i, β (G.X i))
      (hspot _ (Or.inl (hX ▸ mem_range_self i))))
    (fun t i => (good t).clear (α i, β (G.O i))
      (hspot _ (Or.inr (hO ▸ mem_range_self i))))
    (fun t t' u hu v hv => (good t).clear (u, v) ((good t').spots u hu v hv))
    (fun i j => by
      set P : ℝ × ℝ := (α i, β j)
      have hmem : ∀ Z : Fin n → Fin n,
          P ∈ range (fun i' => (α i', β (Z i'))) ↔ Z i = j := fun Z => by
        constructor
        · rintro ⟨i', e⟩
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          obtain rfl := hα.injective e1
          exact hβ.injective e2
        · rintro rfl
          exact mem_range_self i
      have hq : ∑ μ, markSign (IsMarkX g d r μ) * spot P (markAt g d r η μ) =
          (if G.X i = j then 1 else 0) - (if G.O i = j then 1 else 0) := by
        rw [sum_markSign hinj, ← xMarks_eq h, ← oMarks_eq h, ← hX, ← hO]
        simp only [hmem]
      rw [← hq]
      obtain ⟨N, hN⟩ : ∃ N, 2 * g = N + 1 := ⟨2 * g - 1, by have := hr.genus_pos; omega⟩
      simp only [hb, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
        Fintype.sum_option, tileBox, markAt, IsMarkX, Fintype.sum_bool, if_true,
        Bool.false_eq_true, if_false]
      have hcirc := fun k : Fin (2 * g) =>
        h.circle_chain hf hr hδ (η := η) k.isLt hqV hqH P
      have hvert := fun l : ℕ => vertex_chain (d := d) (η := η) l P
      simp only [Fintype.sum_bool] at hcirc hvert
      simp only [hcirc, Finset.sum_add_distrib, ← hvert]
      rw [Fin.sum_univ_eq_sum_range fun k : ℕ => if 0 < k then
          vMid d η (k - 1) P - (vBox' g d r η (k - 1) (qV (k - 1))).chain P else 0,
        Fin.sum_univ_eq_sum_range fun k : ℕ => if k + 1 < 2 * g then
          hMid d η k P - (hBox' g d r η k (qH k)).chain P else 0]
      have eV : (∑ k ∈ Finset.range (2 * g), if 0 < k then
          vMid d η (k - 1) P - (vBox' g d r η (k - 1) (qV (k - 1))).chain P else 0) =
          ∑ l : Fin (2 * g - 1), (vMid d η l P - (vBox' g d r η l (qV l)).chain P) := by
        rw [Fin.sum_univ_eq_sum_range fun l : ℕ =>
          vMid d η l P - (vBox' g d r η l (qV l)).chain P, hN, Finset.sum_range_succ']
        simp
      have eH : (∑ k ∈ Finset.range (2 * g), if k + 1 < 2 * g then
          hMid d η k P - (hBox' g d r η k (qH k)).chain P else 0) =
          ∑ l : Fin (2 * g - 1), (hMid d η l P - (hBox' g d r η l (qH l)).chain P) := by
        rw [Fin.sum_univ_eq_sum_range fun l : ℕ =>
          hMid d η l P - (hBox' g d r η l (qH l)).chain P, hN, Finset.sum_range_succ]
        simp only [lt_irrefl, if_false, add_zero, add_tsub_cancel_right]
        exact Finset.sum_congr rfl fun l hl => if_pos (by simp at hl; omega)
      rw [eV, eH]
      simp only [Finset.sum_sub_distrib]
      ring)
  refine ⟨TileIndex g r, inferInstance, T, σ, hT, ?_⟩
  have hn : ∀ Z : Fin n → Fin n, (range fun i => (α i, β (Z i))).ncard = n := fun Z => by
    have hi : Function.Injective fun i => (α i, β (Z i)) :=
      fun i i' e => hα.injective (Prod.mk.inj e).1
    rw [← image_univ, ncard_image_of_injective _ hi, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hx := hn G.X
  have ho := hn G.O
  rw [hX, xMarks_eq h, ncard_image_of_injective _ hinj] at hx
  rw [hO, oMarks_eq h, ncard_image_of_injective _ hinj] at ho
  have hM : n + n = Fintype.card (MarkIndex g r) := by
    rw [← Nat.card_eq_fintype_card, ← ncard_add_ncard_compl {μ | IsMarkX g d r μ}]
    conv_lhs => rw [← hx]
    conv_rhs => rw [compl_ofPred, ho]
    rw [hx]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_option] at hM ⊢
  have := hr.genus_pos
  omega

end Knot.SpineModel

end
