import Canon.Lemmas.GeometricCanonicalBasis.LineIdempotent
import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.Ring.RingNF

/-!
# Degeneration of decompositions of a filtered module

Let `ρ : J → ℕ` sort the members of a basis into blocks. The blocks from a number on span a
filtration. Multiplying the entry in place `(p, q)` of a block triangular matrix by
`t ^ (ρ p - ρ q)` is compatible with products. So it deforms every decomposition that splits the
filtration into the decomposition by the blocks.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {J R S : Type*} [CommRing R] [CommRing S] {ρ : J → ℕ} {t : R} {M M' : Matrix J J R} {m : ℕ}

/-- The degeneration of a block triangular matrix with parameter `t`. -/
def scaleMatrix (ρ : J → ℕ) (t : R) (M : Matrix J J R) : Matrix J J R :=
  .of fun p q => t ^ (ρ p - ρ q) * M p q

/-- With parameter one a matrix does not change. -/
theorem scaleMatrix_one (M : Matrix J J R) : scaleMatrix ρ 1 M = M := by
  ext p q
  simp [scaleMatrix]

/-- Scaling the blocks commutes with ring homomorphisms. -/
theorem map_scaleMatrix (φ : R →+* S) :
    (scaleMatrix ρ t M).map φ = scaleMatrix ρ (φ t) (M.map φ) := by
  ext p q
  simp [scaleMatrix]

/-- For block triangular matrices scaling the blocks is multiplicative. -/
theorem scaleMatrix_mul [Fintype J] (hM : ∀ p q, ρ p < ρ q → M p q = 0)
    (hM' : ∀ p q, ρ p < ρ q → M' p q = 0) :
    scaleMatrix ρ t (M * M') = scaleMatrix ρ t M * scaleMatrix ρ t M' := by
  ext p q
  simp only [scaleMatrix, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases lt_or_ge (ρ p) (ρ r) with h | h
  · simp [hM p r h]
  · rcases lt_or_ge (ρ r) (ρ q) with h' | h'
    · simp [hM' r q h']
    · rw [show ρ p - ρ q = (ρ p - ρ r) + (ρ r - ρ q) by omega, pow_add]
      ring

/-- Scaling the blocks of the projection to a line gives the projection to a line. -/
theorem IsLine.scale [Fintype J] (h : IsLine M) {s : ℕ}
    (h₀ : ∀ p q, ρ p < s ∨ s < ρ q → M p q = 0) : IsLine (scaleMatrix ρ t M) := by
  refine ⟨fun a a' b b' => ?_, ?_⟩
  · have e := h.1 a a' b b'
    simp only [scaleMatrix, Matrix.of_apply]
    by_cases h₁ : ρ a < s
    · simp [h₀ a _ (.inl h₁)]
    by_cases h₂ : ρ a' < s
    · simp [h₀ a' _ (.inl h₂)]
    by_cases h₃ : s < ρ b
    · simp [h₀ _ b (.inr h₃)]
    by_cases h₄ : s < ρ b'
    · simp [h₀ _ b' (.inr h₄)]
    calc t ^ (ρ a - ρ b) * M a b * (t ^ (ρ a' - ρ b') * M a' b') =
          t ^ ((ρ a - ρ b) + (ρ a' - ρ b')) * (M a b * M a' b') := by ring
      _ = t ^ ((ρ a - ρ b') + (ρ a' - ρ b)) * (M a b' * M a' b) := by
          rw [e, show (ρ a - ρ b) + (ρ a' - ρ b') = (ρ a - ρ b') + (ρ a' - ρ b) by omega]
      _ = _ := by ring
  · rw [← h.2]
    simp [Matrix.trace, scaleMatrix]

variable [Fintype J] [DecidableEq J]

/-- The projections `e s` of a decomposition that splits the filtration by the blocks from a number
on: the summands from this number on span the same submodule. -/
structure SplitsBlocks (ρ : J → ℕ) (e : Fin m → Matrix J J R) : Prop where
  complete : CompleteOrthogonalIdempotents e
  eq_zero (s : Fin m) (p q : J) : ρ p < s ∨ s < ρ q → e s p q = 0

/-- The projection to a block. -/
def blockProjection (ρ : J → ℕ) (s : ℕ) : Matrix J J R :=
  .diagonal fun j => if ρ j = s then 1 else 0

omit [Fintype J] in
/-- A ring homomorphism takes the projection to a block to the projection to this block. -/
theorem map_blockProjection (φ : R →+* S) (s : ℕ) :
    (blockProjection ρ s : Matrix J J R).map φ = blockProjection ρ s := by
  rw [blockProjection, Matrix.diagonal_map (map_zero φ)]
  congr 1
  ext j
  split_ifs <;> simp_all

/-- The projections to the blocks split the filtration by the blocks. -/
theorem splitsBlocks_blockProjection (hρ : ∀ j, ρ j < m) :
    SplitsBlocks ρ fun s : Fin m => (blockProjection ρ s : Matrix J J R) where
  complete := {
    idem s := by
      rw [IsIdempotentElem, blockProjection, Matrix.diagonal_mul_diagonal]
      congr 1
      ext j
      split_ifs <;> simp
    ortho s s' h := by
      simp only [blockProjection]
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
      congr 1
      ext j
      split_ifs with h₁ h₂
      · exact absurd (Fin.ext (h₁.symm.trans h₂)) h
      all_goals simp
    complete := by
      simp only [blockProjection]
      rw [← Matrix.diagonal_one]
      ext p q
      rw [Matrix.sum_apply]
      by_cases h : p = q
      · subst h
        simp only [Matrix.diagonal_apply_eq]
        rw [Finset.sum_eq_single ⟨ρ p, hρ p⟩] <;> simp +contextual [Fin.ext_iff, eq_comm]
      · simp [h] }
  eq_zero s p q h := by
    rw [blockProjection, Matrix.diagonal_apply]
    split_ifs <;> grind

namespace SplitsBlocks

variable {e : Fin m → Matrix J J R} (h : SplitsBlocks ρ e)

include h

/-- The projections of a splitting are block triangular. -/
theorem eq_zero_of_lt (s : Fin m) (p q : J) (hpq : ρ p < ρ q) : e s p q = 0 :=
  h.eq_zero s p q (by omega)

/-- The projection with the number of an empty block is zero. -/
theorem eq_zero_of_forall_ne (s : Fin m) (hs : ∀ j, ρ j ≠ s) : e s = 0 := by
  ext p q
  rw [← (h.complete.idem s).eq, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases lt_or_gt_of_ne (hs j) with hj | hj
  · rw [h.eq_zero s j q (.inl hj), mul_zero]
  · rw [h.eq_zero s p j (.inr hj), zero_mul]

/-- Scaling the blocks takes splittings to splittings. -/
theorem scale (t : R) : SplitsBlocks ρ fun s => scaleMatrix ρ t (e s) where
  complete := {
    idem s := by
      rw [IsIdempotentElem, ← scaleMatrix_mul (h.eq_zero_of_lt s) (h.eq_zero_of_lt s),
        (h.complete.idem s).eq]
    ortho s s' hs := by
      change scaleMatrix ρ t (e s) * scaleMatrix ρ t (e s') = 0
      rw [← scaleMatrix_mul (h.eq_zero_of_lt s) (h.eq_zero_of_lt s'), h.complete.ortho hs]
      ext
      simp [scaleMatrix]
    complete := by
      ext p q
      have e := congrFun (congrFun h.complete.complete p) q
      rw [Matrix.sum_apply] at e ⊢
      simp only [scaleMatrix, Matrix.of_apply]
      rw [← Finset.mul_sum, e]
      by_cases hpq : p = q
      · simp [hpq]
      · simp [hpq] }
  eq_zero s p q hpq := by
    simp [scaleMatrix, h.eq_zero s p q hpq]

/-- With parameter zero a splitting becomes the one by the projections to the blocks. -/
theorem scaleMatrix_zero (s : Fin m) :
    scaleMatrix ρ 0 (e s) = blockProjection ρ s := by
  ext p q
  rw [scaleMatrix, Matrix.of_apply, blockProjection,
    Matrix.diagonal_apply]
  have key := congrFun (congrFun h.complete.complete p) q
  rw [Matrix.sum_apply, Matrix.one_apply] at key
  by_cases hp : ρ p = s
  · by_cases hq : ρ q = s
    · rw [Finset.sum_eq_single s (fun r _ hr => h.eq_zero r p q (by grind))
        (fun hs => absurd (Finset.mem_univ s) hs)] at key
      rw [key]
      simp [hp, hq]
    · have hne : p ≠ q := fun hpq => hq (hpq ▸ hp)
      rw [if_neg hne]
      rcases lt_or_gt_of_ne hq with hlt | hlt
      · rw [zero_pow (by omega), zero_mul]
      · rw [h.eq_zero s p q (.inr hlt), mul_zero]
  · rw [if_neg hp, ite_self]
    rcases lt_or_gt_of_ne hp with hlt | hlt
    · rw [h.eq_zero s p q (.inl hlt), mul_zero]
    · rcases le_or_gt (ρ q) s with hq | hq
      · rw [zero_pow (by omega), zero_mul]
      · rw [h.eq_zero s p q (.inr hq), mul_zero]

end SplitsBlocks

end ComparisonTheorems.GeometricCanonicalBasis
