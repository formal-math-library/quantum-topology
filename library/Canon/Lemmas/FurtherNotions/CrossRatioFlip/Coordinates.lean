/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossRatioFlip.Lines
import Canon.Lemmas.FurtherNotions.CrossRatioFlip.Recut

/-!
# The cross-ratio coordinates of a framed local system

An edge of an ideal triangulation is the diagonal of the square formed by its two triangles. For a
framed local system with values in `PGL₂` there is a line at each corner of the square, and the
coordinate of the edge is the cross-ratio `r⁺` of these four lines, counted from an end of the edge
in the order given by the orientation of the surface. So Fock and Goncharov define the coordinates
of the moduli space of framed local systems. This file computes how they change when the diagonal
of a square is exchanged.

## Main definitions

* `FurtherNotions.CrossRatioFlip.HasCrossRatios`: a framed local system has given cross-ratio
  coordinates.

## Main statements

* `FurtherNotions.CrossRatioFlip.HasCrossRatios.eq_of_isMate`: the coordinates are determined.
* `FurtherNotions.CrossRatioFlip.hasCrossRatios_of_hasCoordinates`: they are the inverses of the edge
  functions.
* `FurtherNotions.CrossRatioFlip.HasCrossRatios.diagonalExchange`: their change under the exchange of a
  diagonal.
-/

open FockGoncharov Surface Surface.DiagonalExchange
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.CrossRatioFlip

universe u v

variable {K : Type v} [Field K] {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*}

/-- The framed local system `L` for `PGL₂` has the *cross-ratio coordinates* `x` in the
triangulation `T`. Let an edge be the side `i` of the face `f` and the side `l` of the face `g`. The
four corners of the square formed by the two faces are, counterclockwise from an end of the edge,
the vertex `i` of `f`, the vertex `l + 2` of `g` and the vertices `i + 1` and `i + 2` of `f`. The
coordinate of the edge is the cross-ratio of the lines at these corners, seen from the midpoint of
the edge. The lines at the ends of each side of the square and of the edge are different. -/
def HasCrossRatios (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (L : FramedLocalSystem K 2 P)
    (x : E → K) : Prop :=
  ∀ ⦃f g : F⦄ ⦃i l : Fin 3⦄, T.IsMate (f, i) (g, l) → ∃ G : Fin 4 → Flag K 2,
    IsCornerFlag T L f i (triangleMid i) (G 0) ∧
    IsCornerFlag T L g (l + 2) (triangleMid l) (G 1) ∧
    IsCornerFlag T L f (i + 1) (triangleMid i) (G 2) ∧
    IsCornerFlag T L f (i + 2) (triangleMid i) (G 3) ∧
    (∀ j, G j ≠ G (j + 1)) ∧ G 0 ≠ G 2 ∧ x (T.side f i) = crossRatio G

variable [CompactSpace M] [T2Space M] {T T' : IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L : FramedLocalSystem K 2 P} {x : E → K}

/-- The cross-ratio coordinates through the lines at the sides. -/
theorem hasCrossRatios_iff : HasCrossRatios T L x ↔ ∀ q r, T.IsMate q r →
    (flagAt T L q 0 ≠ flagAt T L q 1 ∧ flagAt T L q 1 ≠ flagAt T L q 2 ∧
      flagAt T L q 2 ≠ flagAt T L q 0) ∧ x (T.side q.1 q.2) =
        crossRatio ![flagAt T L q 0, flagAt T L r 2, flagAt T L q 1, flagAt T L q 2] := by
  constructor
  · rintro h ⟨f, i⟩ ⟨g, l⟩ hm
    obtain ⟨G, h0, h1, h2, h3, hne, h02, hx⟩ := h hm
    rw [flagAt_zero_eq (q := (f, i)) h0, flagAt_eq (q := (g, l)) h1,
      flagAt_eq (q := (f, i)) h2, flagAt_eq (q := (f, i)) h3]
    refine ⟨⟨h02, hne 2, hne 3⟩, hx.trans (congrArg crossRatio ?_)⟩
    funext j
    fin_cases j <;> rfl
  · intro h f g i l hm
    obtain ⟨⟨h1, h2, h3⟩, hx⟩ := h _ _ hm
    obtain ⟨⟨-, h2', h3'⟩, -⟩ := h _ _ hm.symm
    rw [← flagAt_mate hm] at h2'
    rw [flagAt_mate hm.symm] at h3'
    refine ⟨_, isCornerFlag_flagAt_zero T L (f, i), isCornerFlag_flagAt T L (g, l) 2,
      isCornerFlag_flagAt T L (f, i) 1, isCornerFlag_flagAt T L (f, i) 2, fun j => ?_, h1, hx⟩
    fin_cases j
    exacts [h2', h3', h2, h3]

/-- The coordinates are determined by the framed local system. -/
theorem HasCrossRatios.eq_of_isMate {y : E → K} (hx : HasCrossRatios T L x)
    (hy : HasCrossRatios T L y) {q r : F × Fin 3} (hm : T.IsMate q r) :
    x (T.side q.1 q.2) = y (T.side q.1 q.2) :=
  (hasCrossRatios_iff.1 hx _ _ hm).2.trans (hasCrossRatios_iff.1 hy _ _ hm).2.symm

/-- The cross-ratio coordinates are the inverses of the edge functions. -/
theorem hasCrossRatios_of_hasCoordinates {σ : E → F × Fin 3} {y : ChartIndex F E 2 → K}
    (h : HasCoordinates T σ L y) :
    HasCrossRatios T L fun e => (y (.inr (e, ⟨1, Finset.mem_Ioo.2 ⟨one_pos, one_lt_two⟩⟩)))⁻¹ := by
  have hσ : ∀ e, T.side (σ e).1 (σ e).2 = e := fun e => (h.2 e).1
  have key : ∀ q r, T.IsMate q r → q = σ (T.side q.1 q.2) →
      (y (.inr (T.side q.1 q.2, ⟨1, Finset.mem_Ioo.2 ⟨one_pos, one_lt_two⟩⟩)))⁻¹ =
        crossRatio ![flagAt T L q 0, flagAt T L r 2, flagAt T L q 1, flagAt T L q 2] := by
    intro q r hm hq
    obtain ⟨-, g, l, hgl, hne, G, h0, h1, h2, h3, hy⟩ := h.2 (T.side q.1 q.2)
    rw [← hq] at h0 h2 h3 hne
    obtain rfl : r = (g, l) := hm.unique ⟨hne.symm, hgl.symm⟩
    rw [flagAt_zero_eq h0, flagAt_eq (q := (g, l)) h1, flagAt_eq h2, flagAt_eq h3, hy,
      ← crossRatio_eq_inv]
    congr 1
    funext j
    fin_cases j <;> rfl
  refine hasCrossRatios_iff.2 fun q r hm => ⟨?_, ?_⟩
  · obtain ⟨G, hG, hgen, -⟩ := h.1 q.1
    have e : ∀ j, flagAt T L q j = classTransport L.localSystem
        (T.faceClass q.1 triangleCentre (triangleMid q.2)) • G (q.2 + j) := fun j =>
      flagAt_eq ((hG _).move _)
    have hi : Function.Injective fun j => flagAt T L q j := fun i j hij => by
      simp only [e] at hij
      exact add_left_cancel (injective_of_isGenericTriple hgen (smul_left_cancel _ hij))
    exact ⟨hi.ne (by decide), hi.ne (by decide), hi.ne (by decide)⟩
  · rcases IdealTriangulation.eq_or_eq_of_isMate hσ hm with h' | h'
    · exact key q r hm h'
    · show (y (.inr (T.side q.1 q.2, _)))⁻¹ = _
      rw [hm.2, key r q hm.symm h', crossRatio_rotate, flagAt_mate hm, flagAt_mate hm.symm]

/-! ### The square of an edge -/

/-- Neighbouring corners of a square have different lines, and so have the ends of its diagonal. -/
theorem HasCrossRatios.square (h : HasCrossRatios T L x) {q r : F × Fin 3} (hm : T.IsMate q r) :
    x (T.side q.1 q.2) =
        crossRatio ![flagAt T L q 0, flagAt T L r 2, flagAt T L q 1, flagAt T L q 2] ∧
      (flagAt T L q 0 ≠ flagAt T L r 2 ∧ flagAt T L r 2 ≠ flagAt T L q 1 ∧
        flagAt T L q 1 ≠ flagAt T L q 2 ∧ flagAt T L q 2 ≠ flagAt T L q 0) ∧
      flagAt T L q 0 ≠ flagAt T L q 1 := by
  obtain ⟨⟨h1, h2, h3⟩, hx⟩ := hasCrossRatios_iff.1 h _ _ hm
  obtain ⟨⟨-, h2', h3'⟩, -⟩ := hasCrossRatios_iff.1 h _ _ hm.symm
  rw [← flagAt_mate hm] at h2'
  rw [flagAt_mate hm.symm] at h3'
  exact ⟨hx, ⟨h2', h3', h2, h3⟩, h1⟩

/-- The two lines off the diagonal are different exactly when the cross-ratio is not `-1`. -/
theorem HasCrossRatios.opposite_ne_iff (h : HasCrossRatios T L x) {q r : F × Fin 3}
    (hm : T.IsMate q r) : flagAt T L r 2 ≠ flagAt T L q 2 ↔ x (T.side q.1 q.2) ≠ -1 := by
  obtain ⟨hX, ⟨-, h1, -, h3⟩, h0⟩ := h.square hm
  have h0' := bracket_eq_zero_iff.not.2 h0
  have h1' := bracket_eq_zero_iff.not.2 h1
  have h3' := bracket_eq_zero_iff.not.2 h3.symm
  rw [not_iff_not, eq_neg_iff_add_eq_zero, add_comm, hX, one_add_crossRatio h1 h3.symm,
    div_eq_zero_iff, or_iff_left (mul_ne_zero h3' h1'), mul_eq_zero, or_iff_right h0',
    bracket_eq_zero_iff]

/-- The side `q'` of a face of `T'` is the side `q` of a face of `T`. The line at the opposite
corner may have changed, and this multiplies the cross-ratio at the side by `w`. -/
def IsReplaced (T T' : IdealTriangulation ↥((P : Set M)ᶜ) F E) (L : FramedLocalSystem K 2 P)
    (q' q : F × Fin 3) (w : K) : Prop :=
  (flagAt T' L q' 0 = flagAt T L q 0 ∧ flagAt T' L q' 1 = flagAt T L q 1) ∧
    (flagAt T' L q' 1 ≠ flagAt T' L q' 2 ∧ flagAt T' L q' 2 ≠ flagAt T' L q' 0) ∧
    ∀ D, crossRatio ![flagAt T L q 0, D, flagAt T L q 1, flagAt T' L q' 2] =
      crossRatio ![flagAt T L q 0, D, flagAt T L q 1, flagAt T L q 2] * w

/-- The cross-ratio at an edge that both triangulations have. -/
theorem IsReplaced.crossRatio_eq {q' r' q r : F × Fin 3} {w z : K}
    (hq : IsReplaced T T' L q' q w) (hr : IsReplaced T T' L r' r z) (hm : T.IsMate q r) :
    crossRatio ![flagAt T' L q' 0, flagAt T' L r' 2, flagAt T' L q' 1, flagAt T' L q' 2] =
      crossRatio ![flagAt T L q 0, flagAt T L r 2, flagAt T L q 1, flagAt T L q 2] * w * z := by
  rw [hq.1.1, hq.1.2, hq.2.2, ← crossRatio_rotate, flagAt_mate hm, ← flagAt_mate hm.symm, hr.2.2,
    ← crossRatio_rotate, mul_right_comm]

section Replaced

variable {f g : F} {k l : Fin 3}

/-- The side after the new diagonal, which is the side before the old one. -/
theorem IsRecut.isReplaced_add_one (h : IsRecut T T' f k g l) (hx : HasCrossRatios T L x)
    (hm : T.IsMate (f, k) (g, l)) (hbd : flagAt T L (g, l) 2 ≠ flagAt T L (f, k) 2) :
    IsReplaced T T' L (f, k + 1) (f, k + 2) (1 + (x (T.side f k))⁻¹)⁻¹ := by
  obtain ⟨hX, ⟨h0, -, h2, -⟩, hac⟩ := hx.square hm
  obtain ⟨u, ⟨a0, a1, a2⟩, b0, b1, b2⟩ := h.flagAt_add_one (L := L)
  refine ⟨⟨a0.trans b0.symm, a1.trans b1.symm⟩, ⟨?_, ?_⟩, fun D => ?_⟩
  · rw [a1, a2]
    exact (MulAction.injective u).ne h0
  · rw [a2, a0]
    exact (MulAction.injective u).ne hbd
  · rw [b0, b1, b2, a2, hX]
    exact crossRatio_precede u D h0 h2 hac hbd

/-- The side before the new diagonal, which is the side after the old one. -/
theorem IsRecut.isReplaced_add_two (h : IsRecut T T' f k g l) (hx : HasCrossRatios T L x)
    (hm : T.IsMate (f, k) (g, l)) (hbd : flagAt T L (g, l) 2 ≠ flagAt T L (f, k) 2) :
    IsReplaced T T' L (f, k + 2) (g, l + 1) (1 + x (T.side f k)) := by
  obtain ⟨hX, ⟨-, h1, -, h3⟩, hac⟩ := hx.square hm
  obtain ⟨u, ⟨a0, a1, a2⟩, b0, b1, b2⟩ := h.flagAt_add_two (L := L) hm
  refine ⟨⟨a0.trans b0.symm, a1.trans b1.symm⟩, ⟨?_, ?_⟩, fun D => ?_⟩
  · rw [a1, a2]
    exact (MulAction.injective u).ne hbd
  · rw [a2, a0]
    exact (MulAction.injective u).ne h3
  · rw [b0, b1, b2, a2, hX]
    exact crossRatio_follow u D h1 h3.symm hac

/-- The sides of a face that is the same in both triangulations. -/
theorem isReplaced_of_faceMap_eq (h : ∀ x, T'.faceMap f x = T.faceMap f x)
    (hx : HasCrossRatios T L x) {r : F × Fin 3} (hm : T.IsMate (f, k) r) :
    IsReplaced T T' L (f, k) (f, k) 1 := by
  obtain ⟨-, ⟨-, -, h2, h3⟩, -⟩ := hx.square hm
  rw [IsReplaced, flagAt_congr h, flagAt_congr h, flagAt_congr h]
  exact ⟨⟨rfl, rfl⟩, ⟨h2, h3⟩, fun D => (mul_one _).symm⟩

/-- The new diagonal: its cross-ratio is the inverse of that of the old one. -/
theorem IsRecut.crossRatio_diag (h : IsRecut T T' f k g l) (h' : IsRecut T T' g l f k)
    (hx : HasCrossRatios T L x) (hm : T.IsMate (f, k) (g, l))
    (hbd : flagAt T L (g, l) 2 ≠ flagAt T L (f, k) 2) :
    (flagAt T' L (f, k) 0 ≠ flagAt T' L (f, k) 1 ∧ flagAt T' L (f, k) 1 ≠ flagAt T' L (f, k) 2 ∧
      flagAt T' L (f, k) 2 ≠ flagAt T' L (f, k) 0) ∧ (x (T.side f k))⁻¹ =
      crossRatio ![flagAt T' L (f, k) 0, flagAt T' L (g, l) 2, flagAt T' L (f, k) 1,
        flagAt T' L (f, k) 2] := by
  obtain ⟨hX, ⟨h0, -, -, h3⟩, -⟩ := hx.square hm
  obtain ⟨a0, a1, a2⟩ := h.flagAt_diag (L := L)
  obtain ⟨-, -, b2⟩ := h'.flagAt_diag (L := L)
  rw [a0, a1, a2, b2, hX, flagAt_mate hm.symm, crossRatio_shift (flagAt T L (f, k) 0)]
  exact ⟨⟨hbd, h3, h0⟩, rfl⟩

end Replaced

end FurtherNotions.CrossRatioFlip
