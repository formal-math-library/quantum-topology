import Canon.Lemmas.FurtherTheory.HandleCycles.Columns
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.Prod.Lex

/-!
# Discs with a row of holes

The disc of radius `R` about the origin without open discs of radius `ρ` about points `a i` of the
axis is a row of columns.  So two such discs with the same number of holes are homeomorphic by a map
which keeps the axis, the two sides of it, the circles and the vertical lines through the centres.

## Main results

* `FurtherTheory.HandleCycles.IsHoleRow.exists_homeomorph`: the homeomorphism.
-/

open Set

noncomputable section

namespace FurtherTheory.HandleCycles

variable {g : ℕ} {R ρ R' ρ' : ℝ} {a a' : Fin g → ℝ}

/-- The discs of radius `ρ` about the points `a i` of the axis lie in a row in the disc of radius
`R` about the origin. -/
structure IsHoleRow (R ρ : ℝ) (a : Fin g → ℝ) : Prop where
  radius_pos : 0 < ρ
  outer_pos : 0 < R
  lt : ∀ i j, i < j → a i + ρ < a j - ρ
  inner : ∀ i, -R < a i - ρ ∧ a i + ρ < R

/-- The ordinate of the edge of the holes. -/
def holeEdge (ρ : ℝ) (a : Fin g → ℝ) (x : ℝ) : ℝ := ∑ i, √(ρ ^ 2 - (x - a i) ^ 2)

/-- The disc of radius `R` about the origin without the open discs of radius `ρ` about the points
`a i` of the axis. -/
def holedDisc (R ρ : ℝ) (a : Fin g → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 0 ^ 2 + w 1 ^ 2 ≤ R ^ 2 ∧ ∀ i, ρ ^ 2 ≤ (w 0 - a i) ^ 2 + w 1 ^ 2}

/-- The ends, and the centre and the two ends of the diameter of each hole. -/
def mark (R ρ : ℝ) (a : Fin g → ℝ) : WithBot (WithTop (Fin g ×ₗ Fin 3)) → ℝ :=
  WithBot.recBotCoe (-R)
    (WithTop.recTopCoe R fun i => a (ofLex i).1 + (((ofLex i).2 : ℕ) - 1) * ρ)

/-- The outer circle. -/
theorem abs_eq_sqrt_iff {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ holedDisc R ρ a) :
    |w 1| = √(R ^ 2 - w 0 ^ 2) ↔ w 0 ^ 2 + w 1 ^ 2 = R ^ 2 := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by nlinarith [hw.1, sq_nonneg (w 1)]) (abs_nonneg _), sq_abs]
  constructor <;> intro h <;> linarith

namespace IsHoleRow

variable (h : IsHoleRow R ρ a)
include h

/-- The edge over a hole. -/
theorem holeEdge_eq {x : ℝ} {i : Fin g} (hi : |x - a i| ≤ ρ) :
    holeEdge ρ a x = √(ρ ^ 2 - (x - a i) ^ 2) := by
  refine Finset.sum_eq_single i (fun j _ hj => Real.sqrt_eq_zero_of_nonpos ?_) (by simp)
  have hρ := h.radius_pos
  rw [abs_le] at hi
  rcases lt_or_gt_of_ne hj with hj | hj <;> nlinarith [h.lt _ _ hj]

/-- The edge off the holes. -/
theorem holeEdge_eq_zero {x : ℝ} (hx : ∀ i, ρ < |x - a i|) : holeEdge ρ a x = 0 :=
  Finset.sum_eq_zero fun i _ => Real.sqrt_eq_zero_of_nonpos (by
    rw [sub_nonpos, sq_le_sq, abs_of_pos h.radius_pos]
    exact (hx i).le)

/-- A point is off the open holes if it is beyond their edge. -/
theorem holeEdge_le_iff {x y : ℝ} :
    holeEdge ρ a x ≤ |y| ↔ ∀ i, ρ ^ 2 ≤ (x - a i) ^ 2 + y ^ 2 := by
  have hρ := h.radius_pos
  by_cases hx : ∃ i, |x - a i| ≤ ρ
  · obtain ⟨i, hi⟩ := hx
    rw [h.holeEdge_eq hi, Real.sqrt_le_left (abs_nonneg y), sq_abs, sub_le_iff_le_add']
    refine ⟨fun hy j => ?_, fun h => h i⟩
    rcases eq_or_ne j i with rfl | hj
    · exact hy
    rw [abs_le] at hi
    rcases lt_or_gt_of_ne hj with hj | hj <;> nlinarith [h.lt _ _ hj, sq_nonneg y]
  · push Not at hx
    rw [h.holeEdge_eq_zero hx]
    refine ⟨fun _ i => ?_, fun _ => abs_nonneg y⟩
    have := sq_lt_sq.2 ((abs_of_pos hρ).trans_lt (hx i))
    nlinarith [sq_nonneg y]

/-- The edge vanishes off the open holes. -/
theorem holeEdge_eq_zero_iff {x : ℝ} :
    holeEdge ρ a x = 0 ↔ ∀ i, x ≤ a i - ρ ∨ a i + ρ ≤ x := by
  have h0 : holeEdge ρ a x = 0 ↔ holeEdge ρ a x ≤ |(0 : ℝ)| := by
    rw [abs_zero]
    exact ⟨fun h => h.le, fun h => h.antisymm (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)⟩
  rw [h0, h.holeEdge_le_iff]
  refine forall_congr' fun i => ?_
  have hρ := h.radius_pos
  rw [zero_pow two_ne_zero, add_zero, sq_le_sq, abs_of_pos hρ, le_abs]
  constructor <;> rintro (h | h) <;> first | exact .inl (by linarith) | exact .inr (by linarith)

/-- The holes end below the outer circle. -/
theorem holeEdge_lt {x : ℝ} (hx : x ∈ Ioo (-R) R) : holeEdge ρ a x < √(R ^ 2 - x ^ 2) := by
  have hρ := h.radius_pos
  by_cases hi : ∃ i, |x - a i| ≤ ρ
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨h1, h2⟩ := h.inner i
    obtain ⟨h3, h4⟩ := abs_le.1 hi
    rw [h.holeEdge_eq hi]
    refine Real.sqrt_lt_sqrt (by nlinarith) ?_
    rcases le_total 0 (a i) with h0 | h0 <;> nlinarith
  · push Not at hi
    rw [h.holeEdge_eq_zero hi]
    exact Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])

/-- The holed disc is a row of columns. -/
theorem isRow : IsRow (-R) R (holeEdge ρ a) fun x => √(R ^ 2 - x ^ 2) where
  continuous_edge := by unfold holeEdge; fun_prop
  continuous_top := by fun_prop
  edge_nonneg x := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  edge_lt_top x hx := h.holeEdge_lt hx
  left := ⟨h.holeEdge_eq_zero_iff.2 fun i => .inl (h.inner i).1.le, by simp⟩
  right := ⟨h.holeEdge_eq_zero_iff.2 fun i => .inr (h.inner i).2.le, by simp⟩

/-- The holed disc is a row of columns. -/
theorem row_eq : row (-R) R (holeEdge ρ a) (fun x => √(R ^ 2 - x ^ 2)) = holedDisc R ρ a := by
  have hR := h.outer_pos
  ext w
  refine ⟨fun hw => ⟨?_, h.holeEdge_le_iff.1 hw.2.1⟩, fun hw => ⟨?_, h.holeEdge_le_iff.2 hw.2, ?_⟩⟩
  · have := (Real.le_sqrt (abs_nonneg _) (by nlinarith [hw.1.1, hw.1.2])).1 hw.2.2
    rw [sq_abs] at this
    linarith
  · exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [hw.1, sq_nonneg (w 1)]) hR.le)
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [hw.1])

/-- The circle of a hole. -/
theorem circle_iff {w : EuclideanSpace ℝ (Fin 2)} (i : Fin g) :
    (w 0 - a i) ^ 2 + w 1 ^ 2 = ρ ^ 2 ↔
      (a i - ρ ≤ w 0 ∧ w 0 ≤ a i + ρ) ∧ |w 1| = holeEdge ρ a (w 0) := by
  have hρ := h.radius_pos
  constructor
  · intro hw
    have h1 : |w 0 - a i| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 1)]) hρ.le
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    rw [h.holeEdge_eq h1, ← hw, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
    exact ⟨⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨⟨h2, h3⟩, h4⟩
    rw [h.holeEdge_eq (abs_le.2 ⟨by linarith, by linarith⟩)] at h4
    rw [← sq_abs (w 1), h4, Real.sq_sqrt (by nlinarith)]
    ring

/-- The marks increase. -/
theorem strictMono_mark : StrictMono (mark R ρ a) := by
  have hb (i : Fin g ×ₗ Fin 3) :
      -1 ≤ (((ofLex i).2 : ℕ) - 1 : ℝ) ∧ (((ofLex i).2 : ℕ) - 1 : ℝ) ≤ 1 := by
    have h2 : (((ofLex i).2 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (ofLex i).2.is_le
    constructor <;> linarith [((ofLex i).2 : ℕ).cast_nonneg (α := ℝ)]
  have hρ := h.radius_pos
  refine WithBot.strictMono_iff.2
    ⟨WithTop.strictMono_iff.2 ⟨fun i j hij => ?_, fun i => ?_⟩, fun i => ?_⟩
  · change a (ofLex i).1 + (((ofLex i).2 : ℕ) - 1) * ρ <
      a (ofLex j).1 + (((ofLex j).2 : ℕ) - 1) * ρ
    rcases Prod.Lex.lt_iff.1 hij with h1 | ⟨h1, h2⟩
    · nlinarith [h.lt _ _ h1, (hb i).2, (hb j).1]
    · rw [h1]
      have : (((ofLex i).2 : ℕ) : ℝ) < ((ofLex j).2 : ℕ) := by exact_mod_cast h2
      gcongr
  · change a (ofLex i).1 + (((ofLex i).2 : ℕ) - 1) * ρ < R
    nlinarith [(hb i).2, (h.inner (ofLex i).1).2]
  · induction i using WithTop.recTopCoe with
    | top => exact neg_lt_self h.outer_pos
    | coe i =>
      change -R < a (ofLex i).1 + (((ofLex i).2 : ℕ) - 1) * ρ
      nlinarith [(hb i).1, (h.inner (ofLex i).1).1]

/-- An increasing bijection of the axis carries one row of holes to another. -/
theorem exists_orderIso (h' : IsHoleRow R' ρ' a') :
    ∃ X : ℝ ≃o ℝ, X (-R) = -R' ∧ X R = R' ∧
      ∀ i, X (a i - ρ) = a' i - ρ' ∧ X (a i) = a' i ∧ X (a i + ρ) = a' i + ρ' := by
  obtain ⟨X, hX⟩ := HandleCycles.exists_orderIso h.strictMono_mark h'.strictMono_mark
  have key (i : Fin g) (s : Fin 3) : X (a i + ((s : ℕ) - 1) * ρ) = a' i + ((s : ℕ) - 1) * ρ' :=
    hX (WithBot.some (WithTop.some (toLex (i, s))))
  refine ⟨X, hX ⊥, hX (WithBot.some ⊤), fun i => ⟨?_, ?_, ?_⟩⟩
  · simpa [← sub_eq_add_neg] using key i 0
  · simpa using key i 1
  · have := key i 2
    norm_num at this
    exact this

/-- **Discs with a row of holes are homeomorphic**, by a map which keeps the sides of the axis and
the order of the abscissae, and carries centres and circles to such. -/
theorem exists_homeomorph (h' : IsHoleRow R' ρ' a') :
    ∃ (X : ℝ ≃o ℝ) (e : holedDisc R ρ a ≃ₜ holedDisc R' ρ' a'), (∀ i, X (a i) = a' i) ∧ ∀ w,
      (e w : EuclideanSpace ℝ (Fin 2)) 0 = X ((w : EuclideanSpace ℝ (Fin 2)) 0) ∧
      SignType.sign ((e w : EuclideanSpace ℝ (Fin 2)) 1) =
        SignType.sign ((w : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ((e w : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (e w : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = R' ^ 2 ↔
        (w : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (w : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = R ^ 2) ∧
      ∀ i, (((e w : EuclideanSpace ℝ (Fin 2)) 0 - a' i) ^ 2 +
          (e w : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = ρ' ^ 2 ↔
        ((w : EuclideanSpace ℝ (Fin 2)) 0 - a i) ^ 2 + (w : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 =
          ρ ^ 2) := by
  obtain ⟨X, hl, hr, hX⟩ := h.exists_orderIso h'
  have key := (IsStretch.mk h.isRow h'.isRow hl hr fun x => by
    rw [h.holeEdge_eq_zero_iff, h'.holeEdge_eq_zero_iff]
    refine forall_congr' fun i => ?_
    rw [← (hX i).1, ← (hX i).2.2, X.le_iff_le, X.le_iff_le]).exists_homeomorph
  rw [h.row_eq, h'.row_eq] at key
  obtain ⟨e, he⟩ := key
  refine ⟨X, e, fun i => (hX i).2.1, fun w => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := he w
  refine ⟨h0, h1, ?_, fun i => ?_⟩
  · rw [← abs_eq_sqrt_iff (e w).2, ← abs_eq_sqrt_iff w.2, h0, h3]
  · rw [h.circle_iff, h'.circle_iff, h0, h2, ← (hX i).1, ← (hX i).2.2, X.le_iff_le, X.le_iff_le]

end IsHoleRow

end FurtherTheory.HandleCycles

end
