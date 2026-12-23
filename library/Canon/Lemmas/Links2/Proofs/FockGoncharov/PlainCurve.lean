/-
The function of the curves of a tropical point and its canonical function.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction.Models

/-!
# Plain functions of curves and the canonical map `I_X`

The proof of the duality of Fock and Goncharov uses the plain function of an integral tropical
point of the `X`-space, in which every hole that meets a curve is oriented as the boundary of the
surface.  The official canonical function `FockGoncharov.canonicalX` takes the orientations of the
point into account.

## Main statements

* `Published2.Links.FockGoncharov.plainCurve_eq_canonicalX_iff`: the two functions of a point are
  equal exactly when no sum of its coordinates around a hole is negative.
* `Published2.Links.FockGoncharov.canonicalX_eq_involution_plainCurve`: in general they differ by
  the involution of the reversed holes.
-/

open FockGoncharov FockGoncharov.TrivalentRibbonGraph ConjectureProofs.FGDuality

noncomputable section

namespace Published2.Links.FockGoncharov

variable {E : Type*} {K : Type*} [Field K]

/-- A matrix over the rational functions has positive entries or zeros, with a positive entry in
the upper left corner. -/
private def IsPositiveMatrix (x : E → K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  IsPositiveIn x (M 0 0) ∧ ∀ i j, M i j = 0 ∨ IsPositiveIn x (M i j)

variable {x : E → K} {M N : Matrix (Fin 2) (Fin 2) K}

private theorem IsPositiveMatrix.mul (hM : IsPositiveMatrix x M) (hN : IsPositiveMatrix x N) :
    IsPositiveMatrix x (M * N) := by
  have hadd : ∀ {a b : K}, (a = 0 ∨ IsPositiveIn x a) → (b = 0 ∨ IsPositiveIn x b) →
      a + b = 0 ∨ IsPositiveIn x (a + b) := by
    rintro a b (rfl | ha) (rfl | hb)
    · simp
    · simpa using Or.inr hb
    · simpa using Or.inr ha
    · exact Or.inr (ha.add hb)
  have hmul : ∀ {a b : K}, (a = 0 ∨ IsPositiveIn x a) → (b = 0 ∨ IsPositiveIn x b) →
      a * b = 0 ∨ IsPositiveIn x (a * b) := by
    rintro a b (rfl | ha) (rfl | hb)
    · simp
    · simp
    · simp
    · exact Or.inr (ha.mul hb)
  refine ⟨?_, fun i j => ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hmul (hM.2 0 1) (hN.2 1 0) with h | h
    · rw [h, add_zero]
      exact hM.1.mul hN.1
    · exact (hM.1.mul hN.1).add h
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact hadd (hmul (hM.2 i 0) (hN.2 0 j)) (hmul (hM.2 i 1) (hN.2 1 j))

private theorem IsPositiveMatrix.one : IsPositiveMatrix x 1 :=
  ⟨by simpa using IsPositiveIn.one, fun i j => by
    fin_cases i <;> fin_cases j <;> simp [IsPositiveIn.one]⟩

private theorem IsPositiveMatrix.list_prod {L : List (Matrix (Fin 2) (Fin 2) K)}
    (h : ∀ M ∈ L, IsPositiveMatrix x M) : IsPositiveMatrix x L.prod := by
  induction L with
  | nil => exact .one
  | cons M L ih =>
    rw [List.prod_cons]
    exact (h M (by simp)).mul (ih fun N hN => h N (by simp [hN]))

private theorem IsPositiveMatrix.pow (hM : IsPositiveMatrix x M) (k : ℕ) :
    IsPositiveMatrix x (M ^ k) := by
  induction k with
  | zero => simpa using IsPositiveMatrix.one
  | succ k ih => exact pow_succ M k ▸ ih.mul hM

private theorem IsPositiveMatrix.trace (hM : IsPositiveMatrix x M) : IsPositiveIn x M.trace := by
  rw [Matrix.trace_fin_two]
  rcases hM.2 1 1 with h | h
  · simpa [h] using hM.1
  · exact hM.1.add h

variable [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- The transport along a leaf is a positive matrix. -/
private theorem isPositiveMatrix_transport {a : E → K} (ha : ∀ e, IsPositiveIn x (a e))
    (s : (E × Bool) × ℤ) (n : ℕ) : IsPositiveMatrix x (l.transport a s n) := by
  refine .list_prod fun M hM => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
  set t := l.next^[i] s
  have hc : IsPositiveIn x (XTropicalPoint.cornerTerm Γ a t) := by
    unfold XTropicalPoint.cornerTerm
    split_ifs
    · exact (ha _).div ((ha _).mul (ha _))
    · exact (ha _).div ((ha _).mul (ha _))
  unfold XTropicalPoint.stepMatrix
  split_ifs
  · refine ⟨?_, fun i j => ?_⟩
    · simpa [XTropicalPoint.aCross, XTropicalPoint.aCorner, Matrix.mul_apply] using (ha _).mul hc
    · fin_cases i <;> fin_cases j <;>
        simp [XTropicalPoint.aCross, XTropicalPoint.aCorner, Matrix.mul_apply, (ha _).mul hc, ha,
          (ha _).inv]
  · rw [one_mul]
    refine ⟨?_, fun i j => ?_⟩
    · simpa [XTropicalPoint.aCorner] using IsPositiveIn.one
    · fin_cases i <;> fin_cases j <;> simp [XTropicalPoint.aCorner, IsPositiveIn.one, hc]

variable [Fintype E]

/-- The function of the curves of a tropical point is a quotient of two polynomials with positive
coefficients in the coordinates. -/
theorem isPositiveIn_curveValue {a : E → K} (ha : ∀ e, IsPositiveIn x (a e)) :
    IsPositiveIn x (l.curveValue a) := by
  classical
  refine (IsPositiveIn.prod fun p hp => ?_).mul (IsPositiveIn.prod fun p hp => ?_)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
    exact ((isPositiveMatrix_transport l ha _ _).pow _).trace
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
    simpa [XTropicalPoint.aCross, Matrix.mul_apply] using
      (isPositiveMatrix_transport l ha s (l.lastTime s)).1.mul (ha _)

/-- The official canonical function of a tropical point is the image of its plain function under
the involution of the holes whose orientation is opposite to that of the surface. -/
theorem canonicalX_eq_involution_plainCurve :
    canonicalX Γ l = decorationInvolution Γ l.reversedHoles (plainCurve Γ l.coord) :=
  canonicalX_eq_plainCurve Γ l

/-- **Plain functions and canonical functions.**  The plain function of a tropical point is its
official canonical function exactly when no sum of the coordinates of the point around a hole is
negative, so when no curve enters a hole that is oriented against the surface. -/
theorem plainCurve_eq_canonicalX_iff :
    plainCurve Γ l.coord = canonicalX Γ l ↔ ∀ p, 0 ≤ l.holeSum p := by
  constructor
  · intro h p
    have h1 : plainCurve Γ l.coord = l.curveValue coord := by
      rw [plainCurve, IXFlip.ofCoord_coord]
    have h0 : canonicalX Γ l ≠ 0 := by
      rw [← h, h1]
      exact (isPositiveIn_curveValue l fun e => .coord e).ne_zero_of_coord
    have hd := IsHomogeneous.finsupp_eq Γ
      (Finsupp.single (fun p => |l.holeSum p|) (canonicalX Γ l))
      (Finsupp.single l.holeSum (canonicalX Γ l)) (fun D => ?_) (fun D => ?_) (by simp)
    · have := congrFun (((Finsupp.single_eq_single_iff _ _ _ _).1 hd).resolve_right
        fun h => h0 h.1).1 p
      exact this ▸ abs_nonneg _
    · by_cases hD : D = fun p => |l.holeSum p|
      · subst hD
        rw [Finsupp.single_eq_same, ← h, h1]
        exact (isGraded_curveValue l).homogeneous
      · rw [Finsupp.single_eq_of_ne hD]
        exact .zero
    · by_cases hD : D = l.holeSum
      · subst hD
        rw [Finsupp.single_eq_same]
        exact (isGraded_canonicalX l).homogeneous
      · rw [Finsupp.single_eq_of_ne hD]
        exact .zero
  · intro h
    rw [canonicalX_eq_involution_plainCurve,
      show l.reversedHoles = ∅ from Finset.filter_eq_empty_iff.2 fun p _ => (h p).not_gt,
      decorationInvolution_empty_apply]

end Published2.Links.FockGoncharov
