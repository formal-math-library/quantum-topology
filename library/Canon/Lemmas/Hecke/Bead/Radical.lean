import Canon.Lemmas.Hecke.Bead.LimitTrace

/-!
# The radical of the trace on each level

For a Markov functional on the union of the tower with the parameter of the path model, the
elements of a level that are orthogonal to the level form the kernel of the path representation:
a two-sided ideal closed under the star, equal to the null space of `x* x`, compatible with the
tower.

## Main results

* `HeckeAlgebraB.Bead.radical_iff`: the radical is the kernel.
* `HeckeAlgebraB.Bead.null_iff`: the null space is the kernel.
* `HeckeAlgebraB.Bead.rep_conjStar_eq_zero_iff`: the kernel is closed under the star.
-/

open scoped Matrix

namespace HeckeAlgebraB

namespace Bead

variable {l k n : ℕ} [NeZero l]

/-- The kernel of the path representation is closed under the star operation. -/
theorem rep_conjStar_eq_zero_iff (hl : 3 ≤ l) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    rep hl k n (conjStar hl n x) = 0 ↔ rep hl k n x = 0 := by
  rw [rep_starAnti, Matrix.conjTranspose_eq_zero]

variable {Tr : Limit ℂ (root l - 1) (root l) →ₗ[ℂ] ℂ}

/-- **The radical of a level is the kernel of the path representation.** -/
theorem radical_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit ℂ (root l - 1) (root l), Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (root l - 1) (root l) (n + 1)),
      Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem (root l) (Fin.last n))) =
        (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) * Tr (toLimit _ _ (n + 1) x))
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    (∀ y, Tr (toLimit _ _ n x * toLimit _ _ n y) = 0) ↔ rep hl k n x = 0 := by
  simp only [← map_mul, trace_eq_of_markov hl hk hkl h1 h2 h3]
  exact trace_mul_eq_zero_iff hl hk hkl x

/-- **The null space of a level is the kernel of the path representation.** -/
theorem null_iff (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit ℂ (root l - 1) (root l), Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (root l - 1) (root l) (n + 1)),
      Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem (root l) (Fin.last n))) =
        (root l - root l ^ k) / ((1 + root l) * (1 - root l ^ k)) * Tr (toLimit _ _ (n + 1) x))
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    Tr (toLimit _ _ n (conjStar hl n x) * toLimit _ _ n x) = 0 ↔ rep hl k n x = 0 := by
  rw [← map_mul, trace_eq_of_markov hl hk hkl h1 h2 h3]
  exact trace_starAnti_mul_self_eq_zero_iff hl hk hkl x

end Bead

end HeckeAlgebraB
