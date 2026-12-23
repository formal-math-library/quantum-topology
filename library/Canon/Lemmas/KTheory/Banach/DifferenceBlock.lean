/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.RelativeClass

/-!
# An idempotent that represents the difference of two idempotents

For idempotents `p` and `q` the block `W diag(p, 1 - q) W`, with `W` the symmetry built from `q`,
is an idempotent equivalent to `p ⊕ (1 - q)`, commutes with maps of algebras and is `diag(1, 0)`
when `p = q`.  So it represents `[p] - [q] + [1]` and differs from `diag(1, 0)` only where `p`
differs from `q`.

## Main results

* `KTheory.differenceBlock`: the idempotent.
* `KTheory.idemClass_differenceBlock`: its class.
* `KTheory.idemClass_zero`: the class of a zero matrix is zero.
-/

open Matrix

namespace KTheory

variable {G : Type*} [Group G] {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {σ : G →* (R →ₐ[ℂ] R)} {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℂ}

/-- The symmetry with the blocks `q` and `1 - q`. -/
def symmetryBlock (q : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks q (1 - q) (1 - q) q

/-- The idempotent `W diag(p, 1 - q) W` of a pair of idempotents. -/
def differenceBlock (p q : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  symmetryBlock q * fromBlocks p 0 0 (1 - q) * symmetryBlock q

omit [Algebra ℂ R] in
/-- The symmetry is its own inverse. -/
theorem symmetryBlock_mul_self {q : Matrix ι ι R} (hq : IsIdempotentElem q) :
    symmetryBlock q * symmetryBlock q = 1 := by
  rw [symmetryBlock, fromBlocks_multiply, hq.eq, hq.one_sub.eq, hq.mul_one_sub_self,
    hq.one_sub_mul_self, add_sub_cancel, sub_add_cancel, add_zero, fromBlocks_one]

/-- The symmetry of an intertwiner is an intertwiner. -/
theorem intertwines_symmetryBlock {q : Matrix ι ι R} (hq : Intertwines σ ρ ρ q) :
    Intertwines σ (blockRep ρ ρ) (blockRep ρ ρ) (symmetryBlock q) :=
  hq.fromBlocks hq.one_sub hq.one_sub hq

omit [Algebra ℂ R] in
/-- The block is idempotent. -/
theorem isIdempotentElem_differenceBlock {p q : Matrix ι ι R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : IsIdempotentElem (differenceBlock p q) := by
  have hd := isIdempotentElem_fromBlocks hp hq.one_sub
  rw [IsIdempotentElem, differenceBlock]
  calc symmetryBlock q * fromBlocks p 0 0 (1 - q) * symmetryBlock q *
        (symmetryBlock q * fromBlocks p 0 0 (1 - q) * symmetryBlock q)
      = symmetryBlock q * (fromBlocks p 0 0 (1 - q) * (symmetryBlock q * symmetryBlock q) *
          fromBlocks p 0 0 (1 - q)) * symmetryBlock q := by simp only [Matrix.mul_assoc]
    _ = symmetryBlock q * fromBlocks p 0 0 (1 - q) * symmetryBlock q := by
        rw [symmetryBlock_mul_self hq, Matrix.mul_one, hd.eq]

/-- The block of intertwiners is an intertwiner. -/
theorem intertwines_differenceBlock {p q : Matrix ι ι R} (hp : Intertwines σ ρ ρ p)
    (hq : Intertwines σ ρ ρ q) :
    Intertwines σ (blockRep ρ ρ) (blockRep ρ ρ) (differenceBlock p q) :=
  ((intertwines_symmetryBlock hq).mul
    (hp.fromBlocks intertwines_zero intertwines_zero hq.one_sub)).mul
    (intertwines_symmetryBlock hq)

omit [Algebra ℂ R] in
/-- For equal idempotents the block is `diag(1, 0)`. -/
theorem differenceBlock_self {q : Matrix ι ι R} (hq : IsIdempotentElem q) :
    differenceBlock q q = fromBlocks 1 0 0 0 := by
  rw [differenceBlock, symmetryBlock, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hq.eq, hq.one_sub.eq, hq.mul_one_sub_self,
    hq.one_sub_mul_self, add_sub_cancel]

/-- A map of algebras takes the block to the block of the images. -/
theorem map_differenceBlock (f : R →ₐ[ℂ] S) (p q : Matrix ι ι R) :
    (differenceBlock p q).map f = differenceBlock (p.map f) (q.map f) := by
  have h : (1 - q).map f = 1 - q.map f := by
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]
  simp only [differenceBlock, symmetryBlock, Matrix.map_mul, fromBlocks_map, h,
    Matrix.map_zero _ (map_zero f)]

variable [TopologicalSpace G]

/-- The class of a zero matrix is zero. -/
theorem idemClass_zero (hρ : Continuous ρ) :
    idemClass σ ρ hρ (0 : Matrix ι ι R) IsIdempotentElem.zero intertwines_zero = 0 := by
  have h := idemClass_fromBlocks (σ := σ) hρ hρ (IsIdempotentElem.zero (M₀ := Matrix ι ι R))
    (IsIdempotentElem.zero (M₀ := Matrix ι ι R)) intertwines_zero intertwines_zero
  have h' := idemClass_congr (continuous_blockRep hρ hρ) hρ
    (isIdempotentElem_fromBlocks (IsIdempotentElem.zero (M₀ := Matrix ι ι R))
      (IsIdempotentElem.zero (M₀ := Matrix ι ι R)))
    IsIdempotentElem.zero
    (Intertwines.fromBlocks intertwines_zero intertwines_zero intertwines_zero intertwines_zero)
    intertwines_zero
    (idemEquiv_fromBlocks_zero (σ := σ) (π := ρ) IsIdempotentElem.zero intertwines_zero)
  exact left_eq_add.1 (h'.symm.trans h)

/-- The class of the block is `[p] - [q] + [1]`. -/
theorem idemClass_differenceBlock (hρ : Continuous ρ) {p q : Matrix ι ι R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hpq : Intertwines σ ρ ρ p)
    (hqq : Intertwines σ ρ ρ q) :
    idemClass σ (blockRep ρ ρ) (continuous_blockRep hρ hρ) (differenceBlock p q)
        (isIdempotentElem_differenceBlock hp hq) (intertwines_differenceBlock hpq hqq) =
      idemClass σ ρ hρ p hp hpq - idemClass σ ρ hρ q hq hqq +
        idemClass σ ρ hρ 1 IsIdempotentElem.one intertwines_one := by
  have hd : Intertwines σ (blockRep ρ ρ) (blockRep ρ ρ) (fromBlocks p 0 0 (1 - q)) :=
    hpq.fromBlocks intertwines_zero intertwines_zero hqq.one_sub
  have hW := symmetryBlock_mul_self hq
  have hequiv : IdemEquiv σ (blockRep ρ ρ) (fromBlocks p 0 0 (1 - q)) (blockRep ρ ρ)
      (differenceBlock p q) :=
    IdemEquiv.of_conj (intertwines_symmetryBlock hqq) (intertwines_symmetryBlock hqq) hW hW
      (isIdempotentElem_fromBlocks hp hq.one_sub) hd
      (by rw [differenceBlock, Matrix.mul_assoc, hW, Matrix.mul_one])
  have h1 : idemClass σ ρ hρ 1 IsIdempotentElem.one intertwines_one =
      idemClass σ ρ hρ q hq hqq + idemClass σ ρ hρ (1 - q) hq.one_sub hqq.one_sub := by
    rw [← idemClass_fromBlocks hρ hρ hq hq.one_sub hqq hqq.one_sub]
    exact (idemClass_congr _ _ _ _ _ _ (idemEquiv_add_complement hq hqq)).symm
  rw [← idemClass_congr (continuous_blockRep hρ hρ) (continuous_blockRep hρ hρ)
    (isIdempotentElem_fromBlocks hp hq.one_sub)
    (isIdempotentElem_differenceBlock hp hq) hd (intertwines_differenceBlock hpq hqq) hequiv,
    idemClass_fromBlocks hρ hρ hp hq.one_sub hpq hqq.one_sub, h1]
  abel

end KTheory
