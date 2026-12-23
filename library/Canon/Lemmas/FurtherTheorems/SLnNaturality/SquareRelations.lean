/-
The relations between the arc matrices of a square.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.ArcRelations
import Canon.Lemmas.QuantumMatrix.CommutingProduct

/-!
# The arc matrices of a square

In a square of two triangles whose monomials commute the arc matrices satisfy the relations of the
arc matrices of one triangle: an arc and its reverse are inverse, two consecutive arcs compose, and
the arcs to the next side form an upper triangular quantum matrix.  These relations are the same for
all four sides, whatever the position of the diagonal.

## Main results

* `FurtherTheorems.SLnNaturality.IsSquare.mul_reverse`: an arc and its reverse.
* `FurtherTheorems.SLnNaturality.IsSquare.mul_succ`: two consecutive arcs.
* `FurtherTheorems.SLnNaturality.IsSquare.mul_cyclic`: the arcs around the square.
* `FurtherTheorems.SLnNaturality.IsSquare.commute_opposite`: arcs at opposite corners.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle SLnSkein Surface Matrix

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {n : ℕ} {ω : Rˣ}
  {z₁ z₂ : (SmallVertex n → ℤ) → B} {k₁ k₂ : Fin 3}

/-- Two families of monomials of triangles that commute with each other. -/
structure IsSquare (n : ℕ) (ω : Rˣ) (z₁ z₂ : (SmallVertex n → ℤ) → B) : Prop where
  /-- The first triangle. -/
  left : IsQuiverFamily n ω z₁
  /-- The second triangle. -/
  right : IsQuiverFamily n ω z₂
  /-- The monomials of the two triangles commute. -/
  commute : ∀ a b, Commute (z₁ a) (z₂ b)

/-- The roles of the two triangles can be exchanged. -/
theorem IsSquare.symm (h : IsSquare n ω z₁ z₂) : IsSquare n ω z₂ z₁ :=
  ⟨h.right, h.left, fun a b => (h.commute b a).symm⟩

/-- Half a turn of the square exchanges the triangles. -/
theorem squareMatrix_add_two (z₁ z₂ : (SmallVertex n → ℤ) → B) (k₁ k₂ : Fin 3) (i j : Fin 4) :
    squareMatrix z₁ z₂ k₁ k₂ (i + 2) (j + 2) = squareMatrix z₂ z₁ k₂ k₁ i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The entries of an arc matrix are combinations of the monomials of the triangle. -/
theorem arcMatrix_mem_span_range (z : (SmallVertex n → ℤ) → B) (x y : Fin 3) (s t : Fin n) :
    arcMatrix z x y s t ∈ Submodule.span R (Set.range z) := by
  unfold arcMatrix
  split_ifs <;> exact transportSum_mem_span _ _ _ fun _ _ => ⟨_, rfl⟩

/-- The arcs of the two triangles commute. -/
theorem IsSquare.commute_arcMatrix (h : IsSquare n ω z₁ z₂) (x y x' y' : Fin 3)
    (s t s' t' : Fin n) :
    Commute (arcMatrix z₁ x y s t) (arcMatrix z₂ x' y' s' t') := by
  have h1 : ∀ b, Commute (arcMatrix z₁ x y s t) (z₂ b) := fun b =>
    Submodule.span_induction (p := fun u _ => Commute u (z₂ b))
      (by rintro _ ⟨a, rfl⟩; exact h.commute a b) (Commute.zero_left _)
      (fun _ _ _ _ hu hv => hu.add_left hv) (fun r _ _ hu => hu.smul_left r)
      (arcMatrix_mem_span_range (R := R) z₁ x y s t)
  exact Submodule.span_induction (p := fun u _ => Commute (arcMatrix z₁ x y s t) u)
    (by rintro _ ⟨b, rfl⟩; exact h1 b) (Commute.zero_right _)
    (fun _ _ _ _ hu hv => hu.add_right hv) (fun r _ _ hu => hu.smul_right r)
    (arcMatrix_mem_span_range (R := R) z₂ x' y' s' t')

/-- An arc that crosses the diagonal and its reverse. -/
theorem crossing_mul_reverse (h₁ : IsQuiverFamily n ω z₁) (h₂ : IsQuiverFamily n ω z₂) (hn : 0 < n)
    {x y : Fin 3} (hx : x ≠ k₁) (hy : y ≠ k₂) :
    arcMatrix z₁ x k₁ * arcMatrix z₂ k₂ y *
      ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
      (arcMatrix z₂ y k₂ * arcMatrix z₁ k₁ x) * wallMatrix B n (ω ^ n) = 1 := by
  have e1 := arcMatrix_mul_reverse h₁ hn hx
  have e2 := arcMatrix_mul_reverse h₂ hn hy.symm
  set J := wallMatrix B n (ω ^ n)
  rw [← Units.eq_mul_inv_iff_mul_eq, one_mul] at e2
  have e3 : ∀ A, arcMatrix z₂ k₂ y * (J⁻¹.val * (arcMatrix z₂ y k₂ * A)) = J⁻¹.val * A :=
    fun A => by simpa only [mul_assoc] using congrArg (· * A) e2
  rw [← e1]
  simp only [mul_assoc, e3]

/-- **An arc and its reverse** are inverse up to the wall matrix. -/
theorem IsSquare.mul_reverse (h : IsSquare n ω z₁ z₂) (hn : 0 < n) (k₁ k₂ : Fin 3) {i j : Fin 4}
    (hij : i ≠ j) : squareMatrix z₁ z₂ k₁ k₂ i j *
      ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
      squareMatrix z₁ z₂ k₁ k₂ j i * wallMatrix B n (ω ^ n) = 1 := by
  have ne1 : ∀ a : Fin 3, a + 1 ≠ a := by decide
  have ne2 : ∀ a : Fin 3, a + 2 ≠ a := by decide
  have ne3 : ∀ a : Fin 3, a + 1 ≠ a + 2 := by decide
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact arcMatrix_mul_reverse h.left hn (ne3 k₁)
  · exact crossing_mul_reverse h.left h.right hn (ne1 k₁) (ne1 k₂)
  · exact crossing_mul_reverse h.left h.right hn (ne1 k₁) (ne2 k₂)
  · exact arcMatrix_mul_reverse h.left hn (ne3 k₁).symm
  · exact absurd rfl hij
  · exact crossing_mul_reverse h.left h.right hn (ne2 k₁) (ne1 k₂)
  · exact crossing_mul_reverse h.left h.right hn (ne2 k₁) (ne2 k₂)
  · exact crossing_mul_reverse h.right h.left hn (ne1 k₂) (ne1 k₁)
  · exact crossing_mul_reverse h.right h.left hn (ne1 k₂) (ne2 k₁)
  · exact absurd rfl hij
  · exact arcMatrix_mul_reverse h.right hn (ne3 k₂)
  · exact crossing_mul_reverse h.right h.left hn (ne2 k₂) (ne1 k₁)
  · exact crossing_mul_reverse h.right h.left hn (ne2 k₂) (ne2 k₁)
  · exact arcMatrix_mul_reverse h.right hn (ne3 k₂).symm
  · exact absurd rfl hij

/-- **Two consecutive arcs** compose. -/
theorem IsSquare.mul_succ (h : IsSquare n ω z₁ z₂) (hn : 0 < n) (k₁ k₂ : Fin 3) (i : Fin 4) :
    squareMatrix z₁ z₂ k₁ k₂ i (i + 1) *
      ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
      squareMatrix z₁ z₂ k₁ k₂ (i + 1) (i + 2) = squareMatrix z₁ z₂ k₁ k₂ i (i + 2) := by
  have key : ∀ {z₁ z₂ : (SmallVertex n → ℤ) → B}, IsSquare n ω z₁ z₂ → ∀ k₁ k₂ : Fin 3,
      (squareMatrix z₁ z₂ k₁ k₂ 0 1 * ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
        squareMatrix z₁ z₂ k₁ k₂ 1 2 = squareMatrix z₁ z₂ k₁ k₂ 0 2) ∧
      (squareMatrix z₁ z₂ k₁ k₂ 1 2 * ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
        squareMatrix z₁ z₂ k₁ k₂ 2 3 = squareMatrix z₁ z₂ k₁ k₂ 1 3) := by
    intro z₁ z₂ h k₁ k₂
    have e1 := arcMatrix_mul_succ h.left hn (k₁ + 1)
    have e2 := arcMatrix_mul_succ h.right hn k₂
    rw [(SLnTriangle.fin_three_add k₁).1, (SLnTriangle.fin_three_add k₁).2.1] at e1
    constructor
    · show arcMatrix z₁ (k₁ + 1) (k₁ + 2) * _ * (arcMatrix z₁ (k₁ + 2) k₁ *
        arcMatrix z₂ k₂ (k₂ + 1)) = arcMatrix z₁ (k₁ + 1) k₁ * arcMatrix z₂ k₂ (k₂ + 1)
      rw [← mul_assoc, e1]
    · show arcMatrix z₁ (k₁ + 2) k₁ * arcMatrix z₂ k₂ (k₂ + 1) * _ *
        arcMatrix z₂ (k₂ + 1) (k₂ + 2) = arcMatrix z₁ (k₁ + 2) k₁ * arcMatrix z₂ k₂ (k₂ + 2)
      rw [mul_assoc (arcMatrix z₁ _ _), mul_assoc (arcMatrix z₁ _ _), e2]
  fin_cases i
  · exact (key h k₁ k₂).1
  · exact (key h k₁ k₂).2
  · exact (key h.symm k₂ k₁).1
  · exact (key h.symm k₂ k₁).2

/-- **The arcs around the square.** -/
theorem IsSquare.mul_cyclic (h : IsSquare n ω z₁ z₂) (hn : 0 < n) (k₁ k₂ : Fin 3) (i : Fin 4) :
    squareMatrix z₁ z₂ k₁ k₂ i (i + 1) *
      ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
      squareMatrix z₁ z₂ k₁ k₂ (i + 1) (i + 2) *
      ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
      (squareMatrix z₁ z₂ k₁ k₂ (i + 2) (i + 3) *
      ((wallMatrix B n (ω ^ n))⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
      squareMatrix z₁ z₂ k₁ k₂ (i + 3) i) * wallMatrix B n (ω ^ n) = 1 := by
  have h2 := h.mul_succ hn k₁ k₂ (i + 2)
  rw [show i + 2 + 1 = i + 3 by fin_cases i <;> rfl,
    show i + 2 + 2 = i by fin_cases i <;> rfl] at h2
  rw [h.mul_succ hn k₁ k₂ i, h2]
  exact h.mul_reverse hn k₁ k₂ (by fin_cases i <;> decide)

/-- The arcs to the next side form an upper triangular matrix. -/
theorem squareMatrix_succ_eq_zero (z₁ z₂ : (SmallVertex n → ℤ) → B) (k₁ k₂ : Fin 3) (i : Fin 4)
    {s t : Fin n} (h : t < s) : squareMatrix z₁ z₂ k₁ k₂ i (i + 1) s t = 0 := by
  have key : ∀ (z₁ z₂ : (SmallVertex n → ℤ) → B) (k₁ k₂ : Fin 3),
      squareMatrix z₁ z₂ k₁ k₂ 0 1 s t = 0 ∧ squareMatrix z₁ z₂ k₁ k₂ 1 2 s t = 0 := by
    intro z₁ z₂ k₁ k₂
    have e1 := arcMatrix_succ_eq_zero z₁ (k₁ + 1) h
    rw [(SLnTriangle.fin_three_add k₁).1] at e1
    refine ⟨e1, ?_⟩
    show (arcMatrix z₁ (k₁ + 2) k₁ * arcMatrix z₂ k₂ (k₂ + 1)) s t = 0
    rw [mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rcases lt_or_ge u s with hu | hu
    · have e2 := arcMatrix_succ_eq_zero z₁ (k₁ + 2) hu
      rw [(SLnTriangle.fin_three_add k₁).2.2.1] at e2
      rw [e2, zero_mul]
    · rw [arcMatrix_succ_eq_zero z₂ k₂ (lt_of_lt_of_le h hu), mul_zero]
  fin_cases i
  · exact (key z₁ z₂ k₁ k₂).1
  · exact (key z₁ z₂ k₁ k₂).2
  · exact (key z₂ z₁ k₂ k₁).1
  · exact (key z₂ z₁ k₂ k₁).2

/-- **The arcs to the next side** form a quantum matrix. -/
theorem IsSquare.isQMatrix (h : IsSquare n ω z₁ z₂) (hn : 0 < n) (k₁ k₂ : Fin 3) (i : Fin 4) :
    QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹ (squareMatrix z₁ z₂ k₁ k₂ i (i + 1)) := by
  have key : ∀ {z₁ z₂ : (SmallVertex n → ℤ) → B}, IsSquare n ω z₁ z₂ → ∀ k₁ k₂ : Fin 3,
      QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹ (squareMatrix z₁ z₂ k₁ k₂ 0 1) ∧
      QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹ (squareMatrix z₁ z₂ k₁ k₂ 1 2) := by
    intro z₁ z₂ h k₁ k₂
    have e1 := isQMatrix_arcMatrix_succ h.left hn (k₁ + 1)
    have e2 := isQMatrix_arcMatrix_succ h.left hn (k₁ + 2)
    rw [(SLnTriangle.fin_three_add k₁).1] at e1
    rw [(SLnTriangle.fin_three_add k₁).2.2.1] at e2
    exact ⟨e1, e2.mul_of_commute (isQMatrix_arcMatrix_succ h.right hn k₂)
      (h.commute_arcMatrix _ _ _ _)⟩
  fin_cases i
  · exact (key h k₁ k₂).1
  · exact (key h k₁ k₂).2
  · exact (key h.symm k₂ k₁).1
  · exact (key h.symm k₂ k₁).2

/-- **Arcs at opposite corners** commute. -/
theorem IsSquare.commute_opposite (h : IsSquare n ω z₁ z₂) (hn : 0 < n) (k₁ k₂ : Fin 3) (i : Fin 4)
    (s t s' t' : Fin n) : Commute (squareMatrix z₁ z₂ k₁ k₂ i (i + 1) s t)
      (squareMatrix z₁ z₂ k₁ k₂ (i + 2) (i + 3) s' t') := by
  have key : ∀ {z₁ z₂ : (SmallVertex n → ℤ) → B}, IsSquare n ω z₁ z₂ → ∀ (k₁ k₂ : Fin 3)
      (s t s' t' : Fin n), Commute (squareMatrix z₁ z₂ k₁ k₂ 0 1 s t)
        (squareMatrix z₁ z₂ k₁ k₂ 2 3 s' t') ∧ Commute (squareMatrix z₁ z₂ k₁ k₂ 1 2 s t)
        (squareMatrix z₁ z₂ k₁ k₂ 3 0 s' t') := by
    intro z₁ z₂ h k₁ k₂ s t s' t'
    exact ⟨h.commute_arcMatrix _ _ _ _ _ _ _ _,
      commute_crossing_arcs h.left h.right hn h.commute_arcMatrix k₁ k₂ s t s' t'⟩
  fin_cases i
  · exact (key h k₁ k₂ s t s' t').1
  · exact (key h k₁ k₂ s t s' t').2
  · exact (key h k₁ k₂ s' t' s t).1.symm
  · exact (key h k₁ k₂ s' t' s t).2.symm

end FurtherTheorems.SLnNaturality
