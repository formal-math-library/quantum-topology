import Canon.Lemmas.Links.Proofs.Polynomial.HasseDerivative
import Canon.Lemmas.NumberTheory.Roth.Hasse
import Canon.Lemmas.SUnitEquation.Index
import Canon.Published.Heights.PolynomialIndex
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The index of a polynomial along a product of hyperplanes

The auxiliary polynomials of the Subspace Theorem vanish to high order along a product of
hyperplanes. The order is measured by the index `Published.Heights.index`. The predicate
`SUnitEquation.IndexGE` says of a polynomial with integer coefficients that its index is at least a
real number `θ`, without a definition of the index. This file proves that it says so.

A derivative in a block of variables counts with the inverse of the weight of the block, and the
weights are positive in the theory. With weight zero the two definitions differ, as `SUnitEquation`
lets such derivatives count zero and the index lets them count `∞`. This is without effect when the
polynomial does not contain the variables of the block, as is the case when the weights are the
degrees of the polynomial in the blocks.

## Main results

* `Published.Links.PolynomialIndex.indexGE_iff`: the two notions agree.
* `Published.Links.PolynomialIndex.exists_ne`: they differ for a block of weight zero.
-/

noncomputable section

namespace Published.Links.PolynomialIndex

open MvPolynomial Published.Heights SUnitEquation

open scoped ENNReal NNReal

variable {m : ℕ} {ι K : Type*} [Fintype ι] [Field K]

/-- The weighted order of a multi-index that vanishes in the blocks with weight zero. -/
theorem weightedOrder_eq {d : Fin m → ℕ} {I : Fin m × ι →₀ ℕ}
    (hI : ∀ h, d h = 0 → ∑ j, I (h, j) = 0) :
    weightedOrder (fun h => (d h : ℝ≥0)) I =
      ENNReal.ofReal (∑ h, ((∑ j, I (h, j) : ℕ) : ℝ) / d h) := by
  rw [weightedOrder, ENNReal.ofReal_sum_of_nonneg fun h _ => by positivity]
  refine Finset.sum_congr rfl fun h _ => ?_
  rcases Nat.eq_zero_or_pos (d h) with hd | hd
  · rw [hI h hd]
    simp
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hd), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.coe_natCast]

/-- A Hasse derivative vanishes when it has positive order in a block of variables that the
polynomial does not contain. -/
theorem hasseDeriv_eq_zero {P : MvPolynomial (Fin m × ι) ℤ} {h : Fin m}
    (hP : ∀ γ ∈ P.support, ∀ j, γ (h, j) = 0) {I : Fin m × ι →₀ ℕ} (hI : ∑ j, I (h, j) ≠ 0) :
    hasseDeriv I P = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, I (h, j) ≠ 0 := by
    by_contra! hc
    exact hI (Finset.sum_eq_zero fun j _ => hc j)
  ext L
  rw [coeff_hasseDeriv, coeff_zero]
  refine mul_eq_zero_of_right _ (notMem_support_iff.1 fun hL => hj ?_)
  have := hP _ hL j
  rw [Finsupp.add_apply] at this
  omega

/-- **The index is at least `θ`.** For a polynomial `P` with integer coefficients, weights `d h` and
hyperplanes `∑ j, b h j * y j = 0`, the predicate `SUnitEquation.IndexGE` says that the index
`Published.Heights.index` of `P` is at least `θ`. Here `P` must not contain the variables of the
blocks with weight zero; this is no condition when all weights are positive. -/
theorem indexGE_iff [DecidableEq ι] {P : MvPolynomial (Fin m × ι) ℤ} {d : Fin m → ℕ}
    (hP : ∀ h, d h = 0 → ∀ γ ∈ P.support, ∀ j, γ (h, j) = 0) (b : Fin m → ι → K) (θ : ℝ) :
    IndexGE P d b θ ↔ ENNReal.ofReal θ ≤ index (fun h => (d h : ℝ≥0))
      (fun h => dotProductEquiv K ι (b h)) (map (Int.castRingHom K) P) := by
  have heval : ∀ (I : Fin m × ι →₀ ℕ) (y : Fin m × ι → K),
      eval y (Published.Polynomial.mvHasseDeriv I (map (Int.castRingHom K) P)) =
        aeval y (hasseDeriv I P) := fun I y => by
    rw [← Polynomial.hasseDeriv_eq_mvHasseDeriv, ← map_hasseDeriv, eval_map]
    rfl
  have hmem : ∀ y : Fin m × ι → K, y ∈ hyperplaneProduct (fun h => dotProductEquiv K ι (b h)) ↔
      ∀ h, ∑ j, b h j * y (h, j) = 0 := fun y => Iff.rfl
  have hzero : ∀ (I : Fin m × ι →₀ ℕ) (y : Fin m × ι → K), aeval y (hasseDeriv I P) ≠ 0 →
      ∀ h, d h = 0 → ∑ j, I (h, j) = 0 := fun I y hy h hd => by
    by_contra hI
    rw [hasseDeriv_eq_zero (hP h hd) hI, map_zero] at hy
    exact hy rfl
  simp only [index, le_iInf_iff, heval, hmem]
  constructor
  · rintro h I ⟨y, hy, hne⟩
    rw [weightedOrder_eq (hzero I y hne)]
    exact ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt => hne (h I hlt y hy))
  · intro h I hlt y hy
    by_contra hne
    have := h I ⟨y, hy, hne⟩
    rw [weightedOrder_eq (hzero I y hne), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this.not_gt hlt

/-- With weight zero the two notions differ: the polynomial `X` in one variable vanishes at the
origin, its derivative does not, and the weighted order of the derivative is `∞` for the index and
zero for `SUnitEquation.IndexGE`. -/
theorem exists_ne : ∃ (P : MvPolynomial (Fin 1 × Fin 1) ℤ) (d : Fin 1 → ℕ) (b : Fin 1 → Fin 1 → ℚ),
    ENNReal.ofReal 1 ≤ index (fun h => (d h : ℝ≥0)) (fun h => dotProductEquiv ℚ (Fin 1) (b h))
      (map (Int.castRingHom ℚ) P) ∧ ¬ IndexGE P d b 1 := by
  refine ⟨X (0, 0), 0, 1, le_iInf₂ fun I => ?_, fun h => ?_⟩
  · rintro ⟨y, hy, hne⟩
    have h0 : y (0, 0) = 0 := by simpa [dotProduct] using hy 0
    have hI : I (0, 0) ≠ 0 := by
      intro hI
      obtain rfl : I = 0 := Finsupp.ext fun i => by rwa [Subsingleton.elim i (0, 0)]
      rw [← Polynomial.hasseDeriv_eq_mvHasseDeriv, hasseDeriv_zero, map_X, eval_X] at hne
      exact hne h0
    have htop : ((I (0, 0) : ℕ) : ℝ≥0∞) / 0 = ⊤ := ENNReal.div_zero (by exact_mod_cast hI)
    simp [weightedOrder, htop]
  · have := h (Finsupp.single (0, 0) 1) (by simp) 0 (by simp)
    rw [X, hasseDeriv_monomial] at this
    simp at this

end Published.Links.PolynomialIndex
