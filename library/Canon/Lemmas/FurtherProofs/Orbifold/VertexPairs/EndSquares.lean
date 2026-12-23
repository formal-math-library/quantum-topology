/-
Squares of differentials modulo two at the ends of a four-orbifold.
-/
import Canon.Lemmas.Algebra.CommutingSquares
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.DifferentialSquare

/-!
# Squares of differentials at the ends of a four-orbifold

The sum of the differentials of the ends of a four-orbifold kills the numbers of solutions over it,
and so does the sum of their squares, modulo two.  At each end the square is diagonal.  If it is
zero at all ends but one, and the number of solutions with given limits is odd, then the entry of
the square at the last end for its limit is zero.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.differential_mul_self_apply_self`: the entry at
  one end.
* `FurtherProofs.Orbifold.ModTwoSlice.differential_mul_self_of_forall_exists`: slices whose
  generators are all limits of this kind.
-/

open Function Matrix

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open Bordism (endSign)

/-- **The square of the differential at one end.**  If it is diagonal, and zero at the other ends,
then its entry is zero for the limit of an odd number of solutions. -/
theorem EndFunction.differential_mul_self_apply_self {κ : Type*} [Fintype κ] {N : κ → ModTwoSlice}
    {ε : κ → ℝ} {f : EndFunction N} (hf : boundary ε f = 0) {i : κ}
    (hi : ((N i).differential * (N i).differential).IsDiag)
    (h : ∀ k ≠ i, (N k).differential * (N k).differential = 0) {x : ∀ k, (N k).Generator}
    (hx : f x ≠ 0) : ((N i).differential * (N i).differential) (x i) (x i) = 0 := by
  classical
  let d (k : κ) : Matrix (N k).Generator (N k).Generator (ZMod 2) :=
    if 0 < ε k then (N k).differential else (N k).differentialᵀ
  have hd (k : κ) : d k * d k = if 0 < ε k then (N k).differential * (N k).differential else
      ((N k).differential * (N k).differential)ᵀ := by
    by_cases hk : 0 < ε k <;> simp [d, hk]
  have h1 (y : ∀ k, (N k).Generator) : ∑ k, ∑ s, d k s (y k) * f (update y k s) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (congrFun hf y)
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (finsum_eq_sum_of_fintype _).symm
    by_cases hk : 0 < ε k <;> simp [d, hk]
  have h2 := sum_mul_self_update_eq_zero d h1 x
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hd, h k hk]) (by simp),
    Finset.sum_eq_single (x i) (fun s _ hs => ?_) (by simp), update_eq_self, hd] at h2
  · by_cases hk : 0 < ε i <;> simpa [hk, hx] using h2
  · rw [hd]
    by_cases hk : 0 < ε i <;> simp [hk, hi hs, hi hs.symm]

/-- **The square of the differential** is zero if each generator of the slice is a limit of an odd
number of solutions over a four-orbifold, at whose other ends the squares are zero. -/
theorem differential_mul_self_of_forall_exists {A : ModTwoSlice}
    (hA : A.datum.cylinder.IsRegularUpTo A.datum.perturbation 2)
    (h : ∀ s : A.Generator, ∃ (κ : Type) (_ : Fintype κ) (K : κ → ModTwoSlice)
      (f : EndFunction (Sum.elim (fun _ : Unit => A) K)),
        EndFunction.boundary (endSign Unit κ) f = 0 ∧
          (∀ k, (K k).differential * (K k).differential = 0) ∧ ∃ x, x (.inl ()) = s ∧ f x ≠ 0) :
    A.differential * A.differential = 0 := by
  ext s t
  rcases eq_or_ne s t with rfl | hst
  · obtain ⟨κ, _, K, f, hf, hK, x, rfl, hx⟩ := h s
    exact f.differential_mul_self_apply_self hf (i := .inl ())
      (fun _ _ => A.differential_mul_self_apply hA)
      (Sum.rec (fun _ hk => (hk rfl).elim) fun k _ => hK k) hx
  · exact A.differential_mul_self_apply hA hst

end FurtherProofs.Orbifold.ModTwoSlice
