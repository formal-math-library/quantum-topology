/-
The offset lines of the grid of rectilinear spine data and the places on them.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.Strands
import Canon.Lemmas.Knot.RectSurface.Surface.VertexFrame

/-!
# Offset lines and marks

The marks of sign framed rectilinear spine data stand on the lines of the data moved by `η` or
`2 η`.  Two such places agree only if their lines and offsets do, so the marks of one period of
the rails are different.  Neither the strip between the two sides of a line nor the square of
half side `2 η` about a vertex contains a place of this kind in its interior.

* `Knot.SpineModel.xMarks_eq`, `Knot.SpineModel.oMarks_eq`: the marks of one period.
* `Knot.SpineModel.IsRectilinear.markAt_injective`: they are different.
* `Knot.SpineModel.IsRectilinear.notMem_strip_fst`,
  `Knot.SpineModel.IsRectilinear.notMem_strip_snd`,
  `Knot.SpineModel.IsRectilinear.notMem_square`: no such place is inside a strip or a square.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Real

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {η : ℝ} {k : ℕ}

/-- A side of the vertical line `q` of the circle `k`, for a part on the side `sy` of the vertex. -/
def lineX (r : ℕ → Rail) (η : ℝ) (k : ℕ) (q : ℤ) (s sy : Bool) : ℝ :=
  (r k).X q + η * offsetX (HasVertexV r k q) s sy

/-- A side of the horizontal line `q` of the circle `k`, for a part on the side `sx` of the
vertex. -/
def lineY (g : ℕ) (r : ℕ → Rail) (η : ℝ) (k : ℕ) (q : ℤ) (sx s : Bool) : ℝ :=
  (r k).Y q + η * offsetY (HasVertexH g r k q) sx s

open scoped Classical in
/-- The side of the vertex before the circle `k` on which the vertical line at the joint `i` is. -/
def vertSide (d : SpineData) (r : ℕ → Rail) (k : ℕ) (i : ℤ) : Bool :=
  decide (d.p (k - 1) 1 < d.c k ((r k).τ i) 1)

open scoped Classical in
/-- The side of the vertex after the circle `k` on which the horizontal line at the joint `i`
is. -/
def horSide (d : SpineData) (r : ℕ → Rail) (k : ℕ) (i : ℤ) : Bool :=
  decide (d.p k 0 < d.c k ((r k).τ i) 0)

theorem jointMark_eq (k : ℕ) (i : ℤ) (s : Bool) : jointMark g d r η k i s =
    (lineX r η k (vertOf i) s (vertSide d r k i),
      lineY g r η k (horOf i) (horSide d r k i) (jointSide d r k i s)) := rfl

theorem vertOf_two_mul (q : ℤ) : vertOf (2 * q) = q := by rw [vertOf]; omega

theorem vertOf_two_mul_add_one (q : ℤ) : vertOf (2 * q + 1) = q := by rw [vertOf]; omega

theorem horOf_two_mul (q : ℤ) : horOf (2 * q) = q - 1 := by rw [horOf]; omega

theorem horOf_two_mul_add_one (q : ℤ) : horOf (2 * q + 1) = q := by rw [horOf]; omega

/-! ### Periods -/

namespace IsRectilinear

variable (h : IsRectilinear g a δ d r) (hk : k < 2 * g)

include h hk

theorem X_add (q n : ℤ) : (r k).X (q + n * (r k).m) = (r k).X q := by
  have hp : Function.Periodic (r k).X ((r k).m : ℤ) := (h.rail k hk).periodic_X
  simpa using hp.int_mul n q

theorem Y_add (q n : ℤ) : (r k).Y (q + n * (r k).m) = (r k).Y q := by
  have hp : Function.Periodic (r k).Y ((r k).m : ℤ) := (h.rail k hk).periodic_Y
  simpa using hp.int_mul n q

theorem hasVertexV_add (q n : ℤ) : HasVertexV r k (q + n * (r k).m) ↔ HasVertexV r k q :=
  h.hasVertexV_congr hk ⟨n, by ring⟩

theorem hasVertexH_add (q n : ℤ) : HasVertexH g r k (q + n * (r k).m) ↔ HasVertexH g r k q :=
  h.hasVertexH_congr hk ⟨n, by ring⟩

theorem lineX_add (q n : ℤ) (s sy : Bool) :
    lineX r η k (q + n * (r k).m) s sy = lineX r η k q s sy := by
  simp only [lineX, h.X_add hk, propext (h.hasVertexV_add hk q n)]

theorem lineY_add (q n : ℤ) (sx s : Bool) :
    lineY g r η k (q + n * (r k).m) sx s = lineY g r η k q sx s := by
  simp only [lineY, h.Y_add hk, propext (h.hasVertexH_add hk q n)]

theorem c_add (i n : ℤ) :
    d.c k ((r k).τ (i + n * (2 * (r k).m))) = d.c k ((r k).τ i) := by
  rw [(h.rail k hk).period_int]
  exact (h.data.periodic_c k).int_mul n _

theorem ν_add (i n : ℤ) :
    d.ν k ((r k).τ (i + n * (2 * (r k).m))) = d.ν k ((r k).τ i) := by
  rw [(h.rail k hk).period_int]
  exact (h.data.periodic_ν k).int_mul n _

theorem vertSide_add (i n : ℤ) :
    vertSide d r k (i + n * (2 * (r k).m)) = vertSide d r k i := by
  simp only [vertSide, h.c_add hk]

theorem horSide_add (i n : ℤ) :
    horSide d r k (i + n * (2 * (r k).m)) = horSide d r k i := by
  simp only [horSide, h.c_add hk]

theorem jointMark_add (i n : ℤ) (s : Bool) :
    jointMark g d r η k (i + n * (2 * (r k).m)) s = jointMark g d r η k i s := by
  have hv : vertOf (i + n * (2 * (r k).m)) = vertOf i + n * (r k).m := by
    rw [vertOf, vertOf, show i + n * (2 * (r k).m) = i + n * (r k).m * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  have hh : horOf (i + n * (2 * (r k).m)) = horOf i + n * (r k).m := by
    rw [horOf, horOf, show i + n * (2 * (r k).m) - 1 = i - 1 + n * (r k).m * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  simp only [jointMark_eq, hv, hh, h.lineX_add hk, h.lineY_add hk, h.vertSide_add hk,
    h.horSide_add hk, jointSide, h.ν_add hk]

theorem isJointX_add (i n : ℤ) (s : Bool) :
    IsJointX d r k (i + n * (2 * (r k).m)) s ↔ IsJointX d r k i s := by
  simp only [IsJointX, jointForward, h.ν_add hk, Int.even_add,
    show Even (n * (2 * ((r k).m : ℤ))) from ⟨n * (r k).m, by ring⟩, iff_true]

end IsRectilinear

/-! ### The marks of one period -/

/-- The joint with the number `q` of the parity `b`. -/
def jointIndex (q : ℤ) (b : Bool) : ℤ := 2 * q + if b then 1 else 0

/-- The joints of one period with their sides, and the quadrants of the vertices. -/
abbrev MarkIndex (g : ℕ) (r : ℕ → Rail) : Type :=
  ((Σ k : Fin (2 * g), Fin (r k).m × Bool) × Bool) ⊕ (Fin (2 * g - 1) × Bool × Bool)

/-- The place of a mark. -/
def markAt (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) : MarkIndex g r → ℝ × ℝ
  | .inl (⟨k, q, b⟩, s) => jointMark g d r η k (jointIndex (q : ℤ) b) s
  | .inr (l, sx, sy) => quadrantMark d η l sx sy

/-- The mark begins a vertical part. -/
def IsMarkX (g : ℕ) (d : SpineData) (r : ℕ → Rail) : MarkIndex g r → Prop
  | .inl (⟨k, q, b⟩, s) => IsJointX d r k (jointIndex (q : ℤ) b) s
  | .inr (l, sx, sy) => IsQuadrantX d l sx sy

theorem IsRectilinear.exists_jointIndex (h : IsRectilinear g a δ d r) (hk : k < 2 * g) (i : ℤ) :
    ∃ (q : Fin (r k).m) (b : Bool) (n : ℤ), jointIndex (q : ℤ) b + n * (2 * (r k).m) = i := by
  have hm : (0 : ℤ) < (r k).m := by exact_mod_cast (h.rail k hk).pos
  have h0 := Int.emod_nonneg i (show 2 * ((r k).m : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos i (show 0 < 2 * ((r k).m : ℤ) by omega)
  refine ⟨⟨(i % (2 * (r k).m) / 2).toNat, by omega⟩, decide (i % (2 * (r k).m) % 2 = 1),
    i / (2 * (r k).m), ?_⟩
  have h2 := Int.emod_add_ediv_mul i (2 * (r k).m)
  simp only [jointIndex, decide_eq_true_eq]
  split_ifs <;> omega

theorem xMarks_eq (h : IsRectilinear g a δ d r) :
    xMarks g d r η = markAt g d r η '' {μ | IsMarkX g d r μ} := by
  ext P
  constructor
  · rintro (⟨k, hk, i, s, hX, rfl⟩ | ⟨k, hk, sx, sy, hX, rfl⟩)
    · obtain ⟨q, b, n, rfl⟩ := h.exists_jointIndex hk i
      exact ⟨.inl (⟨⟨k, hk⟩, q, b⟩, s), (h.isJointX_add hk _ n s).1 hX,
        (h.jointMark_add hk _ n s).symm⟩
    · exact ⟨.inr (⟨k, by omega⟩, sx, sy), hX, rfl⟩
  · rintro ⟨(⟨⟨k, q, b⟩, s⟩ | ⟨l, sx, sy⟩), hX, rfl⟩
    · exact Or.inl ⟨k, k.isLt, _, s, hX, rfl⟩
    · exact Or.inr ⟨l, by omega, sx, sy, hX, rfl⟩

theorem oMarks_eq (h : IsRectilinear g a δ d r) :
    oMarks g d r η = markAt g d r η '' {μ | ¬ IsMarkX g d r μ} := by
  ext P
  constructor
  · rintro (⟨k, hk, i, s, hX, rfl⟩ | ⟨k, hk, sx, sy, hX, rfl⟩)
    · obtain ⟨q, b, n, rfl⟩ := h.exists_jointIndex hk i
      exact ⟨.inl (⟨⟨k, hk⟩, q, b⟩, s), fun hX' => hX ((h.isJointX_add hk _ n s).2 hX'),
        (h.jointMark_add hk _ n s).symm⟩
    · exact ⟨.inr (⟨k, by omega⟩, sx, sy), hX, rfl⟩
  · rintro ⟨(⟨⟨k, q, b⟩, s⟩ | ⟨l, sx, sy⟩), hX, rfl⟩
    · exact Or.inl ⟨k, k.isLt, _, s, hX, rfl⟩
    · exact Or.inr ⟨l, by omega, sx, sy, hX, rfl⟩

/-! ### Offsets -/

/-- One of the offsets of the sides. -/
def IsOffset (o : ℝ) : Prop := o = 1 ∨ o = -1 ∨ o = 2 ∨ o = -2

theorem IsOffset.abs_le {o : ℝ} (ho : IsOffset o) : |o| ≤ 2 := by
  rcases ho with rfl | rfl | rfl | rfl <;> norm_num

theorem isOffset_offsetX (c : Prop) (s sy : Bool) : IsOffset (offsetX c s sy) := by
  unfold IsOffset offsetX
  by_cases hc : c <;> cases s <;> cases sy <;> norm_num [hc]

theorem isOffset_offsetY (c : Prop) (sx s : Bool) : IsOffset (offsetY c sx s) := by
  unfold IsOffset offsetY
  by_cases hc : c <;> cases s <;> cases sx <;> norm_num [hc]

theorem offsetX_injective (c : Prop) (sy : Bool) :
    Function.Injective fun s => offsetX c s sy := by
  intro s s' he
  simp only [offsetX] at he
  by_cases hc : c <;> cases s <;> cases s' <;> cases sy <;> norm_num [hc] at he <;> rfl

theorem offsetX_true_injective :
    Function.Injective fun v : Bool × Bool => offsetX True v.1 v.2 := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ he
  simp only [offsetX] at he
  cases u <;> cases u' <;> cases v <;> cases v' <;> norm_num at he <;> rfl

/-- Equal places on offset lines come from near lines. -/
theorem abs_sub_lt_of_offset_eq (hη : IsGap g r η) {L L' o o' : ℝ} (he : L + η * o = L' + η * o')
    (ho : IsOffset o) (ho' : IsOffset o') : |L - L'| < 8 * η := by
  rw [show L - L' = η * (o' - o) by linarith, abs_mul, abs_of_pos hη.pos]
  nlinarith [abs_sub o' o, ho.abs_le, ho'.abs_le, hη.pos]

/-- A point on two offset lines of one circle, or on an outer offset line at a vertex. -/
def IsTileSpot (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (P : ℝ × ℝ) : Prop :=
  (∃ k < 2 * g, ∃ q q' o o', IsOffset o ∧ IsOffset o' ∧
    P = ((r k).X q + η * o, (r k).Y q' + η * o')) ∨
  ∃ l, l + 1 < 2 * g ∧ ∃ o o', IsOffset o ∧ IsOffset o' ∧
    ((o = 2 ∨ o = -2) ∨ o' = 2 ∨ o' = -2) ∧ P = (d.p l 0 + η * o, d.p l 1 + η * o')

theorem isTileSpot_jointMark (hk : k < 2 * g) (i : ℤ) (s : Bool) :
    IsTileSpot g d r η (jointMark g d r η k i s) :=
  Or.inl ⟨k, hk, _, _, _, _, isOffset_offsetX _ _ _, isOffset_offsetY _ _ _, rfl⟩

theorem isTileSpot_quadrantMark (hk : k + 1 < 2 * g) (sx sy : Bool) :
    IsTileSpot g d r η (quadrantMark d η k sx sy) :=
  Or.inr ⟨k, hk, _, _, isOffset_offsetX _ _ _, isOffset_offsetY _ _ _,
    by cases sx <;> cases sy <;> norm_num [offsetX, offsetY], rfl⟩

namespace IsRectilinear

variable (h : IsRectilinear g a δ d r) (hη : IsGap g r η)

include h hη

variable (hf : IsSignFramed g d r) (hr : IsRoots g a) (hδ : 0 ≤ δ)

include hf hr hδ

/-- **The marks of one period are different.** -/
theorem markAt_injective : Function.Injective (markAt g d r η) := by
  have hv : ∀ l : Fin (2 * g - 1), ∃ q q', (r (l + 1)).X q = d.p l 0 ∧ (r l).Y q' = d.p l 1 :=
    fun l => by
      have hl : (l : ℕ) + 1 < 2 * g := by omega
      obtain ⟨q, hq, -⟩ := h.existsUnique_hasVertexV hδ hl
      obtain ⟨q', hq', -⟩ := h.existsUnique_hasVertexH hδ hl
      exact ⟨q, q', (h.vertex_vertical hf hr hδ hl hq).1, (h.vertex_horizontal hf hr hδ hl hq').1⟩
  rintro (⟨⟨k, q, b⟩, s⟩ | ⟨l, sx, sy⟩) (⟨⟨k', q', b'⟩, s'⟩ | ⟨l', sx', sy'⟩) he
  · simp only [markAt, jointMark_eq, Prod.mk.injEq, lineX, lineY] at he
    obtain ⟨hX, hY⟩ := he
    have h1 := hη.eq_of_X_near h k.isLt k'.isLt
      (abs_sub_lt_of_offset_eq hη hX (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _))
    have h2 := hη.eq_of_Y_near h k.isLt k'.isLt
      (abs_sub_lt_of_offset_eq hη hY (isOffset_offsetY _ _ _) (isOffset_offsetY _ _ _))
    obtain rfl : k = k' := Fin.ext h1.1
    have hm : (2 : ℤ) ≤ (r k).m := by exact_mod_cast (h.rail k k.isLt).two_le
    have hq := q.isLt
    have hq' := q'.isLt
    have ev : ∀ (q : ℤ) (b : Bool), vertOf (jointIndex q b) = q ∧
        horOf (jointIndex q b) = if b then q else q - 1 := fun q b => by
      cases b <;> simp [jointIndex, vertOf_two_mul, vertOf_two_mul_add_one, horOf_two_mul,
        horOf_two_mul_add_one]
    have e1 : ((r k).m : ℤ) ∣ (q : ℤ) - q' := by simpa [ev] using h1.2.1
    have e2 := h2.2.1
    rw [(ev _ b).2, (ev _ b').2] at e2
    obtain rfl : q = q' := by
      apply Fin.ext
      have := Int.eq_zero_of_abs_lt_dvd e1 (by rw [abs_lt]; omega)
      omega
    obtain rfl : b = b' := by
      by_contra hb
      cases b <;> cases b' <;> simp at hb e2 <;>
        · have := Int.le_of_dvd one_pos e2
          omega
    rw [offsetX_injective _ _ (mul_left_cancel₀ hη.pos.ne' (add_left_cancel hX))]
  · exfalso
    simp only [markAt, jointMark_eq, quadrantMark, Prod.mk.injEq, lineX, lineY] at he
    obtain ⟨hX, hY⟩ := he
    obtain ⟨q₁, q₂, e1, e2⟩ := hv l'
    rw [← e1] at hX
    rw [← e2] at hY
    have h1 := (hη.eq_of_X_near h k.isLt (by omega)
      (abs_sub_lt_of_offset_eq hη hX (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _))).1
    have h2 := (hη.eq_of_Y_near h k.isLt (by omega)
      (abs_sub_lt_of_offset_eq hη hY (isOffset_offsetY _ _ _) (isOffset_offsetY _ _ _))).1
    omega
  · exfalso
    simp only [markAt, jointMark_eq, quadrantMark, Prod.mk.injEq, lineX, lineY] at he
    obtain ⟨hX, hY⟩ := he
    obtain ⟨q₁, q₂, e1, e2⟩ := hv l
    rw [← e1] at hX
    rw [← e2] at hY
    have h1 := (hη.eq_of_X_near h (by omega) k'.isLt
      (abs_sub_lt_of_offset_eq hη hX (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _))).1
    have h2 := (hη.eq_of_Y_near h (by omega) k'.isLt
      (abs_sub_lt_of_offset_eq hη hY (isOffset_offsetY _ _ _) (isOffset_offsetY _ _ _))).1
    omega
  · simp only [markAt, quadrantMark, Prod.mk.injEq] at he
    obtain ⟨q₁, -, e1, -⟩ := hv l
    obtain ⟨q₂, -, e2, -⟩ := hv l'
    have hX := he.1
    rw [← e1, ← e2] at hX
    have h1 := hη.eq_of_X_near h (by omega) (by omega)
      (abs_sub_lt_of_offset_eq hη hX (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _))
    obtain rfl : l = l' := Fin.ext (by omega)
    have h2 := offsetX_true_injective (a₁ := (sx, sy)) (a₂ := (sx', sy'))
      (mul_left_cancel₀ hη.pos.ne' (add_left_cancel he.1))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rfl

omit hη in
/-- Every place has its first coordinate on an offset of a line. -/
theorem exists_offset_fst {P : ℝ × ℝ} (hP : IsTileSpot g d r η P) :
    ∃ k < 2 * g, ∃ q o, IsOffset o ∧ P.1 = (r k).X q + η * o := by
  rcases hP with ⟨k, hk, q, q', o, o', ho, -, rfl⟩ | ⟨l, hl, o, o', ho, -, -, rfl⟩
  · exact ⟨k, hk, q, o, ho, rfl⟩
  · obtain ⟨q, hq, -⟩ := h.existsUnique_hasVertexV hδ hl
    exact ⟨l + 1, hl, q, o, ho, by rw [(h.vertex_vertical hf hr hδ hl hq).1]⟩

omit hη in
/-- Every place has its second coordinate on an offset of a line. -/
theorem exists_offset_snd {P : ℝ × ℝ} (hP : IsTileSpot g d r η P) :
    ∃ k < 2 * g, ∃ q o, IsOffset o ∧ P.2 = (r k).Y q + η * o := by
  rcases hP with ⟨k, hk, q, q', o, o', -, ho', rfl⟩ | ⟨l, hl, o, o', -, ho', -, rfl⟩
  · exact ⟨k, hk, q', o', ho', rfl⟩
  · obtain ⟨q, hq, -⟩ := h.existsUnique_hasVertexH hδ hl
    exact ⟨l, by omega, q, o', ho', by rw [(h.vertex_horizontal hf hr hδ hl hq).1]⟩

/-- No place is inside the strip between the sides of a vertical line. -/
theorem notMem_strip_fst {P : ℝ × ℝ} (hP : IsTileSpot g d r η P) (hk : k < 2 * g) (q : ℤ)
    (sy : Bool) : P.1 ∉ uIoo (lineX r η k q false sy) (lineX r η k q true sy) := by
  obtain ⟨j, hj, q', o, ho, e⟩ := h.exists_offset_fst hf hr hδ hP
  intro hm
  rw [e, lineX, lineX] at hm
  have hpos := hη.pos
  have hA := isOffset_offsetX (HasVertexV r k q) false sy
  have hB := isOffset_offsetX (HasVertexV r k q) true sy
  simp only [uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff] at hm
  have hnear : |(r j).X q' - (r k).X q| < 8 * η := by
    rw [abs_lt]
    have := abs_le.1 ho.abs_le
    have := abs_le.1 hA.abs_le
    have := abs_le.1 hB.abs_le
    rcases hm with ⟨h1 | h1, h2 | h2⟩ <;> constructor <;> nlinarith
  rw [(hη.eq_of_X_near h hj hk hnear).2.2] at hm
  simp only [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hpos] at hm
  by_cases hc : HasVertexV r k q <;> cases sy <;> simp only [offsetX, hc, if_true, if_false,
    Bool.false_eq_true] at hm <;> rcases ho with rfl | rfl | rfl | rfl <;> norm_num at hm

/-- No place is inside the strip between the sides of a horizontal line. -/
theorem notMem_strip_snd {P : ℝ × ℝ} (hP : IsTileSpot g d r η P) (hk : k < 2 * g) (q : ℤ)
    (sx : Bool) : P.2 ∉ uIoo (lineY g r η k q sx false) (lineY g r η k q sx true) := by
  obtain ⟨j, hj, q', o, ho, e⟩ := h.exists_offset_snd hf hr hδ hP
  intro hm
  rw [e, lineY, lineY] at hm
  have hpos := hη.pos
  simp only [uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff] at hm
  have hA := isOffset_offsetY (HasVertexH g r k q) sx false
  have hB := isOffset_offsetY (HasVertexH g r k q) sx true
  have hnear : |(r j).Y q' - (r k).Y q| < 8 * η := by
    rw [abs_lt]
    have := abs_le.1 ho.abs_le
    have := abs_le.1 hA.abs_le
    have := abs_le.1 hB.abs_le
    rcases hm with ⟨h1 | h1, h2 | h2⟩ <;> constructor <;> nlinarith
  rw [(hη.eq_of_Y_near h hj hk hnear).2.2] at hm
  simp only [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hpos] at hm
  by_cases hc : HasVertexH g r k q <;> cases sx <;> simp only [offsetY, hc, if_true, if_false,
    Bool.false_eq_true] at hm <;> rcases ho with rfl | rfl | rfl | rfl <;> norm_num at hm

/-- No place is inside the square of half side `2 η` about a vertex. -/
theorem notMem_square {P : ℝ × ℝ} (hP : IsTileSpot g d r η P) (hl : k + 1 < 2 * g)
    (hx : P.1 ∈ uIoo (d.p k 0 + η * (-2)) (d.p k 0 + η * 2)) :
    P.2 ∉ uIoo (d.p k 1 + η * (-2)) (d.p k 1 + η * 2) := by
  intro hy
  have hpos := hη.pos
  rw [uIoo_of_lt (by linarith)] at hx hy
  obtain ⟨q₁, hq₁, -⟩ := h.existsUnique_hasVertexV hδ hl
  obtain ⟨q₂, hq₂, -⟩ := h.existsUnique_hasVertexH hδ hl
  have e1 := (h.vertex_vertical hf hr hδ hl hq₁).1
  have e2 := (h.vertex_horizontal hf hr hδ hl hq₂).1
  rcases hP with ⟨j, hj, q, q', o, o', ho, ho', rfl⟩ | ⟨l, hl', o, o', ho, ho', hout, rfl⟩
  · have := abs_le.1 ho.abs_le
    have := abs_le.1 ho'.abs_le
    have h1 := (hη.eq_of_X_near h hj hl (q := q) (q' := q₁)
      (by rw [e1, abs_lt]; constructor <;> nlinarith [hx.1, hx.2])).1
    have h2 := (hη.eq_of_Y_near h hj (by omega : k < 2 * g) (q := q') (q' := q₂)
      (by rw [e2, abs_lt]; constructor <;> nlinarith [hy.1, hy.2])).1
    omega
  · obtain ⟨q₃, hq₃, -⟩ := h.existsUnique_hasVertexV hδ hl'
    have e3 := (h.vertex_vertical hf hr hδ hl' hq₃).1
    have := abs_le.1 ho.abs_le
    have h1 := (hη.eq_of_X_near h hl' hl (q := q₃) (q' := q₁)
      (by rw [e1, e3, abs_lt]; constructor <;> nlinarith [hx.1, hx.2])).1
    obtain rfl : l = k := by omega
    rcases hout with (rfl | rfl) | rfl | rfl <;> simp at hx hy

end IsRectilinear

end Knot.SpineModel

end
