/-
The segments of a ladder in a quadrilateral with crossing diagonals meet only at common ends.
-/
import Canon.LinkPoly.FoamEvaluation.Ladder
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Geometry of ladders

If the diagonals from the lower left to the upper right and from the lower right to the upper left
corner of a quadrilateral cross inside both, the eight points of its ladder differ, lie in its
convex hull, and the eight segments meet only at common end points and meet a corner only at an
end point.  An affine change of coordinates reduces this to a quadrilateral with corners on the
axes.
-/

namespace GlFoam

namespace LadderGeometry

/-- Two segments on the two sides of a line do not meet. -/
theorem segment_disjoint_of_separated {P Q R S x : ℝ × ℝ} (α β : ℝ)
    (hPR : α * P.1 + β * P.2 < α * R.1 + β * R.2) (hPS : α * P.1 + β * P.2 < α * S.1 + β * S.2)
    (hQR : α * Q.1 + β * Q.2 < α * R.1 + β * R.2) (hQS : α * Q.1 + β * Q.2 < α * S.1 + β * S.2)
    (h : x ∈ segment ℝ P Q) (h' : x ∈ segment ℝ R S) : False := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  obtain ⟨a', b', ha', hb', hab', hx⟩ := h'
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have e : a * (α * P.1 + β * P.2) + b * (α * Q.1 + β * Q.2) =
      a' * (α * R.1 + β * R.2) + b' * (α * S.1 + β * S.2) := by
    linear_combination (-α) * h1 + (-β) * h2
  obtain rfl : a = 1 - b := by linarith
  obtain rfl : a' = 1 - b' := by linarith
  have mix : ∀ {c d U V W : ℝ}, 0 ≤ c → 0 ≤ d → c + d = 1 → U < W → V < W → c * U + d * V < W := by
    intro c d U V W hc hd hcd hU hV
    rcases hd.eq_or_lt with h | h
    · subst h
      obtain rfl : c = 1 := by linarith
      linarith
    · have hW : c * W + d * W = W := by rw [← add_mul, hcd, one_mul]
      linarith [mul_lt_mul_of_pos_left hV h, mul_le_mul_of_nonneg_left hU.le hc]
  have l1 := mix ha hb hab hPR hQR
  have l2 := mix ha hb hab hPS hQS
  have l3 := mix ha' hb' hab' (neg_lt_neg l1) (neg_lt_neg l2)
  linarith

/-- Two segments out of one point in different directions meet only there. -/
theorem segment_meet_of_turn {P Q R x : ℝ × ℝ}
    (hd : (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1) ≠ 0)
    (h : x ∈ segment ℝ P Q) (h' : x ∈ segment ℝ P R) : x = P := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  obtain ⟨a', b', ha', hb', hab', hx⟩ := h'
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  obtain rfl : a = 1 - b := by linarith
  obtain rfl : a' = 1 - b' := by linarith
  have e : b * ((Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)) = 0 := by
    linear_combination (-(R.2 - P.2)) * h1 + (R.1 - P.1) * h2
  obtain rfl : b = 0 := (mul_eq_zero.1 e).resolve_right hd
  simp

/-- A point of a segment at which a linear form takes its least value is the end at which the
form is smaller. -/
theorem eq_of_mem_segment_of_min {P Q V : ℝ × ℝ} (α β : ℝ)
    (hP : α * V.1 + β * V.2 ≤ α * P.1 + β * P.2)
    (hQ : α * V.1 + β * V.2 < α * Q.1 + β * Q.2) (h : V ∈ segment ℝ P Q) : V = P := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  obtain rfl : a = 1 - b := by linarith
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hP hQ
  have : b = 0 := by nlinarith
  subst this
  simp

/-- A point at which a linear form is less than at both ends is not on the segment. -/
theorem ne_of_lt_of_lt {P Q V : ℝ × ℝ} (α β : ℝ)
    (hP : α * V.1 + β * V.2 < α * P.1 + β * P.2)
    (hQ : α * V.1 + β * V.2 < α * Q.1 + β * Q.2) (h : V ∈ segment ℝ P Q) : False :=
  hP.ne (by rw [eq_of_mem_segment_of_min α β hP.le hQ h])

/-- The points of the ladder of the quadrilateral with corners `(-p, 0)`, `(0, -q)`, `(1 - p, 0)`
and `(0, 1 - q)`. -/
noncomputable def axisNode (p q : ℝ) : Fin 8 → ℝ × ℝ :=
  ladderNode (-p, 0) (0, -q) (1 - p, 0) (0, 1 - q)

/-- The eight points of the ladder of a quadrilateral with corners on the axes. -/
theorem axisNode_eq (p q : ℝ) : axisNode p q =
    ![(-p, 0), (0, -q), (1 - p, 0), (0, 1 - q), ((1 - 6 * p) / 8, (1 - 2 * q) / 8),
      ((1 - 2 * p) / 8, (1 - 6 * q) / 8), ((5 - 6 * p) / 8, (1 - 2 * q) / 8),
      ((1 - 2 * p) / 8, (5 - 6 * q) / 8)] := by
  funext i
  fin_cases i <;> simp [axisNode, ladderNode, ladderCentre, halfway, Prod.ext_iff] <;>
    constructor <;> ring

variable {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)

include hp hp' hq hq' in
/-- The eight points of the ladder on the axes differ. -/
theorem axisNode_injective : Function.Injective (axisNode p q) := by
  intro i j h
  rw [axisNode_eq] at h
  fin_cases i <;> fin_cases j <;> simp [Prod.ext_iff] at h <;>
    first
      | rfl
      | (exfalso; obtain ⟨h1, h2⟩ := h; linarith)
      | (exfalso; linarith)

include hp hp' hq hq' in
/-- Of two segments of the ladder on the axes, either a line separates them or they leave a
common end in different directions. -/
theorem axis_separated_or_turn (i j : Fin 8) (hij : i < j) :
    (∃ α β : ℝ, ∀ k l, (k = ladderSource i ∨ k = ladderTarget i) →
      (l = ladderSource j ∨ l = ladderTarget j) →
      α * (axisNode p q k).1 + β * (axisNode p q k).2 <
        α * (axisNode p q l).1 + β * (axisNode p q l).2) ∨
    ∃ P Q R : Fin 8, ((P, Q) = (ladderSource i, ladderTarget i) ∨
        (Q, P) = (ladderSource i, ladderTarget i)) ∧
      ((P, R) = (ladderSource j, ladderTarget j) ∨ (R, P) = (ladderSource j, ladderTarget j)) ∧
      ((axisNode p q Q).1 - (axisNode p q P).1) * ((axisNode p q R).2 - (axisNode p q P).2) -
        ((axisNode p q Q).2 - (axisNode p q P).2) * ((axisNode p q R).1 - (axisNode p q P).1) ≠ 0 :=
            by
  simp only [axisNode_eq]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | skip
  · refine Or.inl ⟨1, -1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · exact Or.inr ⟨4, 0, 7, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · refine Or.inl ⟨1, 0, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · exact Or.inr ⟨4, 0, 5, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · refine Or.inl ⟨1, 0, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨1, 0, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨1, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨0, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · exact Or.inr ⟨5, 1, 6, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · exact Or.inr ⟨5, 1, 4, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · refine Or.inl ⟨0, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨1, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨0, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨1, -1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · exact Or.inr ⟨4, 7, 5, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · exact Or.inr ⟨7, 4, 6, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · refine Or.inl ⟨1, 0, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · exact Or.inr ⟨7, 4, 3, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · exact Or.inr ⟨5, 6, 4, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · exact Or.inr ⟨6, 5, 7, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · exact Or.inr ⟨6, 5, 2, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · refine Or.inl ⟨0, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨1, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨1, 0, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · refine Or.inl ⟨0, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith
  · exact Or.inr ⟨6, 7, 2, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · exact Or.inr ⟨7, 6, 3, by decide, by decide, by
      simp; intro he; nlinarith⟩
  · refine Or.inl ⟨-1, 1, ?_⟩
    rintro k l (rfl | rfl) (rfl | rfl) <;> simp [ladderSource, ladderTarget] <;> linarith

include hp hp' hq hq' in
/-- The segments of the ladder on the axes meet only at common ends. -/
theorem axis_meet (i j : Fin 8) (hij : i ≠ j) (x : ℝ × ℝ)
    (hi : x ∈ segment ℝ (axisNode p q (ladderSource i)) (axisNode p q (ladderTarget i)))
    (hj : x ∈ segment ℝ (axisNode p q (ladderSource j)) (axisNode p q (ladderTarget j))) :
    (x = axisNode p q (ladderSource i) ∨ x = axisNode p q (ladderTarget i)) ∧
      (x = axisNode p q (ladderSource j) ∨ x = axisNode p q (ladderTarget j)) := by
  wlog hlt : i < j generalizing i j
  · exact (this j i hij.symm hj hi (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
  rcases axis_separated_or_turn hp hp' hq hq' i j hlt with ⟨α, β, h⟩ | ⟨P, Q, R, hP, hR, hd⟩
  · exact (segment_disjoint_of_separated α β (h _ _ (.inl rfl) (.inl rfl))
      (h _ _ (.inl rfl) (.inr rfl)) (h _ _ (.inr rfl) (.inl rfl))
      (h _ _ (.inr rfl) (.inr rfl)) hi hj).elim
  · have hi' : x ∈ segment ℝ (axisNode p q P) (axisNode p q Q) := by
      rcases hP with h | h <;> simp only [Prod.ext_iff] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact hi
      · exact by rwa [segment_symm]
    have hj' : x ∈ segment ℝ (axisNode p q P) (axisNode p q R) := by
      rcases hR with h | h <;> simp only [Prod.ext_iff] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact hj
      · exact by rwa [segment_symm]
    obtain rfl := segment_meet_of_turn hd hi' hj'
    simp only [Prod.ext_iff] at hP hR
    constructor
    · rcases hP with ⟨h, -⟩ | ⟨-, h⟩ <;> simp [h]
    · rcases hR with ⟨h, -⟩ | ⟨-, h⟩ <;> simp [h]

include hp hp' hq hq' in
/-- A segment of the ladder on the axes meets a corner only at an end. -/
theorem axis_corner (k i : Fin 8) (hk : k < 4)
    (h : axisNode p q k ∈ segment ℝ (axisNode p q (ladderSource i))
      (axisNode p q (ladderTarget i))) :
    axisNode p q k = axisNode p q (ladderSource i) ∨
      axisNode p q k = axisNode p q (ladderTarget i) := by
  simp only [axisNode_eq] at h ⊢
  fin_cases k <;> fin_cases i
  all_goals first
    | exact absurd hk (by decide)
    | skip
  · exact .inl rfl
  · exact (ne_of_lt_of_lt (1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]) h).elim
  · exact (ne_of_lt_of_lt (1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact .inl rfl
  · exact (ne_of_lt_of_lt (0) (1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]) h).elim
  · exact (ne_of_lt_of_lt (-1) (0) (by simp [ladderSource])
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (-1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (-1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (-1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (-1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (-1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact .inr rfl
  · exact (ne_of_lt_of_lt (-1) (0) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (-1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (-1) (by simp [ladderSource])
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (-1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (-1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (-1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (-1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact (ne_of_lt_of_lt (0) (-1) (by simp [ladderSource]; linarith)
      (by simp [ladderTarget]; linarith) h).elim
  · exact .inr rfl

/-- An affine map of the plane given by an origin and two vectors. -/
def frame (X u v : ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (X.1 + z.1 * u.1 + z.2 * v.1, X.2 + z.1 * u.2 + z.2 * v.2)

/-- An affine map carries a segment to a segment. -/
theorem frame_image_segment (X u v P Q : ℝ × ℝ) :
    frame X u v '' segment ℝ P Q = segment ℝ (frame X u v P) (frame X u v Q) := by
  ext x
  constructor
  · rintro ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    obtain rfl : a = 1 - b := by linarith
    simp only [frame, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    constructor <;> ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a • P + b • Q, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    obtain rfl : a = 1 - b := by linarith
    simp only [frame, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    constructor <;> ring

/-- An affine map with independent vectors is one-to-one. -/
theorem frame_injective (X : ℝ × ℝ) {u v : ℝ × ℝ} (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    Function.Injective (frame X u v) := by
  intro z w e
  simp only [frame, Prod.ext_iff] at e
  obtain ⟨e1, e2⟩ := e
  refine Prod.ext (mul_left_cancel₀ h ?_) (mul_left_cancel₀ h ?_)
  · linear_combination v.2 * e1 - v.1 * e2
  · linear_combination u.1 * e2 - u.2 * e1

variable {BL BR TR TL : ℝ × ℝ}

/-- A ladder in a quadrilateral with crossing diagonals is an affine image of one on the axes. -/
theorem exists_frame
    (hdet : (TR.1 - BL.1) * (TL.2 - BR.2) - (TR.2 - BL.2) * (TL.1 - BR.1) ≠ 0)
    (hX : (openSegment ℝ BL TR ∩ openSegment ℝ BR TL).Nonempty) :
    ∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ ∃ φ : ℝ × ℝ → ℝ × ℝ, Function.Injective φ ∧
      (∀ P Q, φ '' segment ℝ P Q = segment ℝ (φ P) (φ Q)) ∧
      ∀ k, ladderNode BL BR TR TL k = φ (axisNode p q k) := by
  obtain ⟨X, ⟨a, p, ha, hp, hap, hX1⟩, ⟨a', q, ha', hq, haq, hX2⟩⟩ := hX
  refine ⟨p, q, hp, by linarith, hq, by linarith, frame X (TR - BL) (TL - BR),
    frame_injective X (by simpa using hdet), frame_image_segment X _ _, fun k => ?_⟩
  obtain rfl : a = 1 - p := by linarith
  obtain rfl : a' = 1 - q := by linarith
  have h1 := congrArg Prod.fst hX1
  have h2 := congrArg Prod.snd hX1
  have h3 := congrArg Prod.fst hX2
  have h4 := congrArg Prod.snd hX2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3 h4
  fin_cases k <;>
    simp [axisNode, ladderNode, ladderCentre, halfway, frame, Prod.ext_iff] <;> constructor <;>
    linarith

end LadderGeometry

open LadderGeometry

variable {BL BR TR TL : ℝ × ℝ}

/-- The eight points of a ladder in a quadrilateral with crossing diagonals differ. -/
theorem ladderNode_injective
    (hdet : (TR.1 - BL.1) * (TL.2 - BR.2) - (TR.2 - BL.2) * (TL.1 - BR.1) ≠ 0)
    (hX : (openSegment ℝ BL TR ∩ openSegment ℝ BR TL).Nonempty) :
    Function.Injective (ladderNode BL BR TR TL) := by
  obtain ⟨p, q, hp, hp', hq, hq', φ, hφ, -, hn⟩ := exists_frame hdet hX
  intro i j h
  rw [hn, hn] at h
  exact axisNode_injective hp hp' hq hq' (hφ h)

/-- Two segments of a ladder meet at most in a common end. -/
theorem ladder_meet
    (hdet : (TR.1 - BL.1) * (TL.2 - BR.2) - (TR.2 - BL.2) * (TL.1 - BR.1) ≠ 0)
    (hX : (openSegment ℝ BL TR ∩ openSegment ℝ BR TL).Nonempty) {i j : Fin 8} (hij : i ≠ j) :
    segment ℝ (ladderNode BL BR TR TL (ladderSource i))
        (ladderNode BL BR TR TL (ladderTarget i)) ∩
      segment ℝ (ladderNode BL BR TR TL (ladderSource j))
        (ladderNode BL BR TR TL (ladderTarget j)) ⊆
      ({ladderNode BL BR TR TL (ladderSource i), ladderNode BL BR TR TL (ladderTarget i)} :
        Set (ℝ × ℝ)) ∩
      {ladderNode BL BR TR TL (ladderSource j), ladderNode BL BR TR TL (ladderTarget j)} := by
  obtain ⟨p, q, hp, hp', hq, hq', φ, hφ, hseg, hn⟩ := exists_frame hdet hX
  simp only [hn, ← hseg]
  rintro x ⟨⟨z, hz, rfl⟩, ⟨w, hw, hzw⟩⟩
  obtain rfl := hφ hzw
  obtain ⟨h1, h2⟩ := axis_meet hp hp' hq hq' i j hij w hz hw
  exact ⟨h1.imp (congrArg φ) (congrArg φ), h2.imp (congrArg φ) (congrArg φ)⟩

/-- A segment of a ladder contains a corner only as an end. -/
theorem ladder_corner
    (hdet : (TR.1 - BL.1) * (TL.2 - BR.2) - (TR.2 - BL.2) * (TL.1 - BR.1) ≠ 0)
    (hX : (openSegment ℝ BL TR ∩ openSegment ℝ BR TL).Nonempty) {k i : Fin 8} (hk : k < 4)
    (h : ladderNode BL BR TR TL k ∈ segment ℝ (ladderNode BL BR TR TL (ladderSource i))
      (ladderNode BL BR TR TL (ladderTarget i))) :
    ladderNode BL BR TR TL k ∈ ({ladderNode BL BR TR TL (ladderSource i),
      ladderNode BL BR TR TL (ladderTarget i)} : Set (ℝ × ℝ)) := by
  obtain ⟨p, q, hp, hp', hq, hq', φ, hφ, hseg, hn⟩ := exists_frame hdet hX
  simp only [hn, ← hseg] at h ⊢
  obtain ⟨z, hz, e⟩ := h
  obtain rfl := hφ e
  exact (axis_corner hp hp' hq hq' k i hk hz).imp (congrArg φ) (congrArg φ)

/-- The points of a ladder lie in the convex hull of its corners. -/
theorem ladderNode_mem_convexHull (k : Fin 8) :
    ladderNode BL BR TR TL k ∈ convexHull ℝ ({BL, BR, TR, TL} : Set (ℝ × ℝ)) := by
  set s : Set (ℝ × ℝ) := {BL, BR, TR, TL}
  have hc : Convex ℝ (convexHull ℝ s) := convex_convexHull ℝ s
  have m : ∀ {P}, P ∈ s → P ∈ convexHull ℝ s := fun h => subset_convexHull ℝ s h
  have half : ∀ {P Q}, P ∈ convexHull ℝ s → Q ∈ convexHull ℝ s →
      halfway P Q ∈ convexHull ℝ s := by
    intro P Q hP hQ
    refine hc.segment_subset hP hQ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp [halfway] <;> ring
  have hG : ladderCentre BL BR TR TL ∈ convexHull ℝ s := by
    have e : ladderCentre BL BR TR TL = halfway (halfway BL BR) (halfway TR TL) := by
      ext <;> simp [ladderCentre, halfway] <;> ring
    rw [e]
    exact half (half (m (by simp [s])) (m (by simp [s]))) (half (m (by simp [s])) (m (by simp [s])))
  fin_cases k
  · exact m (by simp [ladderNode, s])
  · exact m (by simp [ladderNode, s])
  · exact m (by simp [ladderNode, s])
  · exact m (by simp [ladderNode, s])
  · exact half (m (by simp [s])) hG
  · exact half (m (by simp [s])) hG
  · exact half (m (by simp [s])) hG
  · exact half (m (by simp [s])) hG

end GlFoam
