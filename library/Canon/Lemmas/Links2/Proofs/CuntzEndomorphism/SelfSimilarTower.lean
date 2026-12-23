/-
The self-similar tower of a Cuntz family: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.Subfactor.SelfSimilarTower
import Canon.Published2.CuntzEndomorphism.JonesProjection
import Canon.Published2.CuntzEndomorphism.LeftInverse

/-!
# The self-similar tower of a Cuntz family

The diagonal embedding and the projections of the tower of algebras built from a Cuntz family in the
proofs are the official canonical endomorphism and the official Jones projections.  The average of a
functional over the diagonal matrix entries is its composite with the official left inverse of the
endomorphism.

## Main results

* `Published2.Links.SelfSimilarTower.diag_eq_endomorphism`
* `Published2.Links.SelfSimilarTower.jones_succ_eq_jonesProjection`
* `Published2.Links.SelfSimilarTower.avg_eq_comp_leftInverse`
-/

open Subfactor.SelfSimilar

namespace Published2.Links.SelfSimilarTower

variable {B : Type*} [Ring B] [StarRing B] {n : ℕ} {v : Fin n → B}

/-- **The diagonal embedding** of the proofs is the official canonical endomorphism, for every Cuntz
family in a star algebra over any commutative ring. -/
theorem diag_eq_endomorphism (R : Type*) [CommRing R] [Algebra R B] (hv : IsCuntzFamily v) (x : B) :
    diag v x = hv.endomorphism R x :=
  rfl

variable [Algebra ℂ B]

/-- **The projections** of the proofs with the numbers `1, 2, …` are the official Jones projections
with the numbers `0, 1, …`, for every Cuntz family in a complex star algebra.  In the proofs the
projection with the number `0` is zero. -/
theorem jones_succ_eq_jonesProjection (hv : IsCuntzFamily v) (k : ℕ) :
    jones v (k + 1) = hv.jonesProjection k := by
  induction k with
  | zero => simp [jones, pair, IsCuntzFamily.jonesProjection]
  | succ k ih =>
    rw [IsCuntzFamily.jonesProjection, Function.iterate_succ_apply', jones, ih]
    rfl

/-- **The average of a functional** over the diagonal matrix entries in the proofs is its composite
with the official left inverse of the canonical endomorphism, for every finite family and every
functional. -/
theorem avg_eq_comp_leftInverse (v : Fin n → B) (φ : B →ₗ[ℂ] ℂ) :
    avg v φ = φ ∘ₗ CuntzEndomorphism.leftInverse v := by
  ext x
  simp [avg_apply, CuntzEndomorphism.leftInverse]

end Published2.Links.SelfSimilarTower
