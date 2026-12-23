/-
The marks of the grid of sign framed rectilinear spine data.
-/
import Canon.Lemmas.Knot.RectSurface.Rail

/-!
# The marks of a levelled, sign framed spine

The knot of such data has two sides along every line of the spine.  At a joint each side changes
between the two lines of the joint, and at a vertex the four sides do so in the four quadrants.  In
the grid each line of the spine is doubled at the distance `η`; the two halves of a line through a
vertex are pushed to the distances `η` and `2 η` so as to form a pinwheel about a square at the
vertex.  The marks are the places of the changes.

* `Knot.SpineModel.jointMark`, `Knot.SpineModel.quadrantMark`: the places.
* `Knot.SpineModel.xMarks`, `Knot.SpineModel.oMarks`: those where a vertical part begins or ends.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Real

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {d : SpineData} {r : ℕ → Rail} {η : ℝ}

/-- The vertical interval `q` of the circle `k` passes the vertex before it. -/
def HasVertexV (r : ℕ → Rail) (k : ℕ) (q : ℤ) : Prop :=
  0 < k ∧ ∃ n : ℤ, n * (2 * π) ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1))

/-- The horizontal interval `q` of the circle `k` passes the vertex after it. -/
def HasVertexH (g : ℕ) (r : ℕ → Rail) (k : ℕ) (q : ℤ) : Prop :=
  k + 1 < 2 * g ∧ ∃ n : ℤ, π + n * (2 * π) ∈ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2))

open scoped Classical in
/-- The offset, in units of `η`, of a side of a vertical line: `sx` tells on which side of the
line it is, and `sy`, for a line through a vertex (`c`), on which side of the vertex. -/
def offsetX (c : Prop) (sx sy : Bool) : ℝ :=
  if c then (if sx then (if sy then -1 else 2) else if sy then -2 else 1)
  else if sx then 1 else -1

open scoped Classical in
/-- The offset, in units of `η`, of a side of a horizontal line: `sy` tells on which side of the
line it is, and `sx`, for a line through a vertex (`c`), on which side of the vertex. -/
def offsetY (c : Prop) (sx sy : Bool) : ℝ :=
  if c then (if sy then (if sx then 2 else -1) else if sx then 1 else -2)
  else if sy then 1 else -1

/-- The vertical interval at the joint `i`. -/
def vertOf (i : ℤ) : ℤ := i / 2

/-- The horizontal interval at the joint `i`. -/
def horOf (i : ℤ) : ℤ := (i - 1) / 2

open scoped Classical in
/-- The side across the horizontal line that continues, at the joint `i`, the side `s` across the
vertical one. -/
def jointSide (d : SpineData) (r : ℕ → Rail) (k : ℕ) (i : ℤ) (s : Bool) : Bool :=
  if 0 < d.ν k ((r k).τ i) 0 * d.ν k ((r k).τ i) 1 then s else !s

open scoped Classical in
/-- The mark of the side `s` at the joint `i` of the circle `k`. -/
def jointMark (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (k : ℕ) (i : ℤ) (s : Bool) :
    ℝ × ℝ :=
  ((r k).X (vertOf i) + η * offsetX (HasVertexV r k (vertOf i)) s
      (decide (d.p (k - 1) 1 < d.c k ((r k).τ i) 1)),
    (r k).Y (horOf i) + η * offsetY (HasVertexH g r k (horOf i))
      (decide (d.p k 0 < d.c k ((r k).τ i) 0)) (jointSide d r k i s))

open scoped Classical in
/-- The side `s` runs forwards along the circle `k` at the joint `i`. -/
def jointForward (d : SpineData) (r : ℕ → Rail) (k : ℕ) (i : ℤ) (s : Bool) : Bool :=
  decide (d.ν k ((r k).τ i) 0 < 0) == s

/-- The mark in the quadrant `sx`, `sy` at the vertex `k`. -/
def quadrantMark (d : SpineData) (η : ℝ) (k : ℕ) (sx sy : Bool) : ℝ × ℝ :=
  (d.p k 0 + η * offsetX True sx sy, d.p k 1 + η * offsetY True sx sy)

/-- A joint mark begins a vertical part. -/
def IsJointX (d : SpineData) (r : ℕ → Rail) (k : ℕ) (i : ℤ) (s : Bool) : Prop :=
  Even i ↔ jointForward d r k i s = true

/-- A quadrant mark begins a vertical part. -/
def IsQuadrantX (d : SpineData) (k : ℕ) (sx sy : Bool) : Prop :=
  sx = sy ↔ 0 < d.A k 0 * d.B k 1

/-- The marks that begin vertical parts. -/
def xMarks (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) : Set (ℝ × ℝ) :=
  {P | (∃ k < 2 * g, ∃ i s, IsJointX d r k i s ∧ jointMark g d r η k i s = P) ∨
    ∃ k, k + 1 < 2 * g ∧ ∃ sx sy, IsQuadrantX d k sx sy ∧ quadrantMark d η k sx sy = P}

/-- The marks that end vertical parts. -/
def oMarks (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) : Set (ℝ × ℝ) :=
  {P | (∃ k < 2 * g, ∃ i s, ¬ IsJointX d r k i s ∧ jointMark g d r η k i s = P) ∨
    ∃ k, k + 1 < 2 * g ∧ ∃ sx sy, ¬ IsQuadrantX d k sx sy ∧ quadrantMark d η k sx sy = P}

/-- The distance `η` is small against the distances of the lines. -/
structure IsGap (g : ℕ) (r : ℕ → Rail) (η : ℝ) : Prop where
  pos : 0 < η
  gap_X : ∀ k < 2 * g, ∀ j < 2 * g, ∀ q q', (r k).X q ≠ (r j).X q' →
    8 * η ≤ |(r k).X q - (r j).X q'|
  gap_Y : ∀ k < 2 * g, ∀ j < 2 * g, ∀ q q', (r k).Y q ≠ (r j).Y q' →
    8 * η ≤ |(r k).Y q - (r j).Y q'|

/-- Rectilinear data have a small distance. -/
theorem IsRectilinear.exists_isGap {a : ℕ → ℝ} {δ : ℝ} (h : IsRectilinear g a δ d r) :
    ∃ η, IsGap g r η := by
  classical
  let ix : Finset (ℕ × ℤ) := (Finset.range (2 * g)).biUnion fun k =>
    (Finset.Ico (0 : ℤ) (r k).m).image (Prod.mk k)
  let D : Finset ℝ := ((ix ×ˢ ix).image fun p => |(r p.1.1).X p.1.2 - (r p.2.1).X p.2.2|) ∪
    (ix ×ˢ ix).image fun p => |(r p.1.1).Y p.1.2 - (r p.2.1).Y p.2.2|
  obtain ⟨η, hη, hmin⟩ : ∃ η > 0, ∀ x ∈ D, 0 < x → 8 * η ≤ x := by
    rcases (D.filter (0 < ·)).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun x hx hpos => ?_⟩
      have := Finset.mem_filter.2 ⟨hx, hpos⟩
      simp [h0] at this
    · refine ⟨(D.filter (0 < ·)).min' h0 / 8, ?_, fun x hx hpos => ?_⟩
      · have := (Finset.mem_filter.1 ((D.filter (0 < ·)).min'_mem h0)).2
        positivity
      · have := (D.filter (0 < ·)).min'_le x (Finset.mem_filter.2 ⟨hx, hpos⟩)
        linarith
  have hred : ∀ k < 2 * g, ∀ q, ∃ q₀, (k, q₀) ∈ ix ∧ (r k).X q = (r k).X q₀ ∧
      (r k).Y q = (r k).Y q₀ := by
    intro k hk q
    have hm : (0 : ℤ) < (r k).m := by exact_mod_cast (h.rail k hk).pos
    have hper : ∀ f : ℤ → ℝ, (∀ q, f (q + (r k).m) = f q) → f q = f (q % (r k).m) := fun f hf => by
      have hf' : Function.Periodic f ((r k).m : ℤ) := hf
      have e := (hf'.int_mul (q / (r k).m)) (q % (r k).m)
      rw [← e, Int.cast_id, mul_comm, Int.emod_add_mul_ediv q]
    refine ⟨q % (r k).m, Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, Finset.mem_image.2
      ⟨_, Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, rfl⟩⟩,
      hper _ (h.rail k hk).periodic_X, hper _ (h.rail k hk).periodic_Y⟩
  refine ⟨η, hη, fun k hk j hj q q' hne => ?_, fun k hk j hj q q' hne => ?_⟩
  · obtain ⟨q₀, h₀, e₀, -⟩ := hred k hk q
    obtain ⟨q₁, h₁, e₁, -⟩ := hred j hj q'
    refine hmin _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨((k, q₀), (j, q₁)),
      Finset.mem_product.2 ⟨h₀, h₁⟩, ?_⟩)) (abs_pos.2 (sub_ne_zero.2 hne))
    rw [e₀, e₁]
  · obtain ⟨q₀, h₀, -, e₀⟩ := hred k hk q
    obtain ⟨q₁, h₁, -, e₁⟩ := hred j hj q'
    refine hmin _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨((k, q₀), (j, q₁)),
      Finset.mem_product.2 ⟨h₀, h₁⟩, ?_⟩)) (abs_pos.2 (sub_ne_zero.2 hne))
    rw [e₀, e₁]

end Knot.SpineModel

end
