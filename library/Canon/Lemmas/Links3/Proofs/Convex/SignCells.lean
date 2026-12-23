import Canon.Lemmas.LowDimensionalTopology.Tower.SegmentWalks
import Canon.Lemmas.LowDimensionalTopology.Tower.SignCells
import Canon.Published2.Arrangement.Covectors

/-!
# Cells and sides of affine functions

Affine functions on a real vector space cut it into cells. The signs `LowDimensionalTopology.Tower.IsCellOf`
of the cells that meet a set are the official covectors of the functions on this set. The functions
`LowDimensionalTopology.Tower.oppositeSigns` that separate two points form the official separation set of the
sign vectors of the points, and two points lie in one closed cell, `LowDimensionalTopology.Tower.SameSigns`,
exactly when this set is empty.

## Main results

* `isCellOf_iff`: the cells that meet a set.
* `oppositeSigns_eq`: the functions that separate two points.
* `sameSigns_iff`: two points in one closed cell.
-/

open LowDimensionalTopology Published2.Arrangement

namespace Published3.Links.SignCells

/-- **The cells that meet a set are its covectors.** -/
theorem isCellOf_iff {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ι → E →ᵃ[ℝ] ℝ) (X : Set E) (σ : ι → SignType) :
    Tower.IsCellOf φ X σ ↔ σ ∈ covectors φ X :=
  Iff.rfl

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] (φ : ι → E →ᵃ[ℝ] ℝ)

/-- Two points have opposite signs if the product of the values is negative. -/
theorem mul_neg_iff_mem_separationSet {a b : E} {i : ι} :
    φ i a * φ i b < 0 ↔ i ∈ separationSet (signVector φ a) (signVector φ b) := by
  change _ ↔ SignType.sign (φ i a) ≠ 0 ∧ SignType.sign (φ i b) = -SignType.sign (φ i a)
  rw [← sign_eq_neg_one_iff, sign_mul]
  generalize SignType.sign (φ i a) = s
  generalize SignType.sign (φ i b) = t
  decide +revert

/-- **The functions that separate two points form the separation set** of their sign vectors. -/
theorem oppositeSigns_eq [Fintype ι] (a b : E) :
    (Tower.oppositeSigns φ a b : Set ι) = separationSet (signVector φ a) (signVector φ b) :=
  Set.ext fun _ => Tower.mem_oppositeSigns.trans (mul_neg_iff_mem_separationSet φ)

/-- **Two points lie in one closed cell if no function separates them.** -/
theorem sameSigns_iff (a b : E) :
    Tower.SameSigns φ a b ↔ separationSet (signVector φ a) (signVector φ b) = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, ← mul_neg_iff_mem_separationSet, not_lt]
  rfl

end Published3.Links.SignCells
