import Canon.Lemmas.SixJ.Integrand
import Canon.Published.SixJ.RacahSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Racah's sum along the multiples of six labels

`SixJ.racahSum T Q k` is Racah's sum for the face sums `k T` and the quadrilateral sums `k Q`. Its
summation runs from `k T₃` to `k Q₀`, so it is meant for sums in increasing order. In
`Published.SixJ.racahSum` the sums may have any order.

## Main results

* `Published.Links.RacahSum.racahSum_eq`: the two agree if `T₃` is the largest face sum and `Q₀` is
  the smallest quadrilateral sum.
* `Published.Links.RacahSum.racahSum_sort`: every value of `Published.SixJ.racahSum`, by sorting.
* `Published.Links.RacahSum.exists_racahSum_ne`: the order matters.
-/

namespace Published.Links.RacahSum

open Finset Nat

variable {T : Fin 4 → ℕ} {Q : Fin 3 → ℕ}

/-- **Racah's sums agree.** If `T₃` is the largest of the face sums `T` and `Q₀` the smallest of the
quadrilateral sums `Q`, then `SixJ.racahSum T Q k` is `Published.SixJ.racahSum` for the face sums
`k T` and the quadrilateral sums `k Q`. -/
theorem racahSum_eq (hT : ∀ a, T a ≤ T 3) (hQ : ∀ b, Q 0 ≤ Q b) (k : ℕ) :
    _root_.SixJ.racahSum T Q k =
      (Published.SixJ.racahSum (fun a => k * T a) fun b => k * Q b : ℚ) := by
  have h₁ : univ.sup (fun a => k * T a) = k * T 3 :=
    le_antisymm (Finset.sup_le fun a _ => Nat.mul_le_mul_left k (hT a))
      (le_sup (f := fun a => k * T a) (mem_univ 3))
  have h₂ : univ.inf' univ_nonempty (fun b => k * Q b) = k * Q 0 :=
    le_antisymm (inf'_le _ (mem_univ 0)) (le_inf' _ _ fun b _ => Nat.mul_le_mul_left k (hQ b))
  rw [Published.SixJ.racahSum, h₁, h₂, _root_.SixJ.racahSum]
  push_cast
  rfl

/-- `Published.SixJ.racahSum` does not depend on the order of the face sums and of the quadrilateral
sums. -/
theorem racahSum_perm (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 3)) :
    Published.SixJ.racahSum (T ∘ σ) (Q ∘ τ) = Published.SixJ.racahSum T Q := by
  have h₁ : univ.sup (T ∘ σ) = univ.sup T :=
    (sup_map univ σ.toEmbedding T).symm.trans (by rw [map_univ_equiv])
  have h₂ : univ.inf' univ_nonempty (Q ∘ τ) = univ.inf' univ_nonempty Q :=
    le_antisymm (le_inf' _ _ fun b _ => (inf'_le _ (mem_univ (τ.symm b))).trans (by simp))
      (le_inf' _ _ fun b _ => inf'_le _ (mem_univ (τ b)))
  rw [Published.SixJ.racahSum, h₁, h₂]
  exact sum_congr rfl fun z _ => by
    rw [← Equiv.prod_comp σ fun a => (z - T a)!, ← Equiv.prod_comp τ fun b => (Q b - z)!]
    rfl

variable (T Q)

/-- For arbitrary face sums `T` and quadrilateral sums `Q`, the value of `Published.SixJ.racahSum`
is that of `SixJ.racahSum` for the sums in increasing order. -/
theorem racahSum_sort (k : ℕ) :
    _root_.SixJ.racahSum (T ∘ Tuple.sort T) (Q ∘ Tuple.sort Q) k =
      (Published.SixJ.racahSum (fun a => k * T a) fun b => k * Q b : ℚ) := by
  rw [racahSum_eq (fun a => Tuple.monotone_sort T (Fin.le_last a))
    fun b => Tuple.monotone_sort Q (Fin.zero_le b)]
  exact congrArg _ (racahSum_perm (T := fun a => k * T a) (Q := fun b => k * Q b) _ _)

/-- The order of the sums cannot be left out. -/
theorem exists_racahSum_ne : ∃ (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ) (k : ℕ),
    _root_.SixJ.racahSum T Q k ≠
      (Published.SixJ.racahSum (fun a => k * T a) fun b => k * Q b : ℚ) := by
  refine ⟨![1, 0, 0, 0], fun _ => 0, 1, ?_⟩
  have h : Published.SixJ.racahSum (fun a => 1 * ![1, 0, 0, 0] a) (fun _ => 1 * 0) = 0 := by
    decide +kernel
  rw [h]
  simp [_root_.SixJ.racahSum, Fin.prod_univ_four]

end Published.Links.RacahSum
