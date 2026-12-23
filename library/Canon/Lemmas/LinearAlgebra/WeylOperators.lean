/-
Operators with the commutation relations of multiplication and differentiation.
-/
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Locally nilpotent derivatives

Let `T i` and `X i` be endomorphisms of a module with `X i (T j v) = T j (X i v) + δᵢⱼ v`, the
`T i` commuting and the `X i` locally nilpotent, as for multiplication by and differentiation in
the variables of a polynomial ring.  If positive integers are invertible on the module and the
images of the `T i` span it, then it is zero: a polynomial ring has the constants outside these
images.  This is the surjectivity half of Kashiwara's equivalence.

## Main results

* `Submodule.eq_top_of_weyl`: one pair of operators, relative to a stable submodule.
* `Submodule.eq_top_of_weyl_family`: finitely many pairs.
-/

namespace Submodule

variable {R M : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]

/-- A submodule stable under `T` and under a locally nilpotent `X` with `X T - T X = 1` is
everything once it spans with the image of `T`. -/
theorem eq_top_of_weyl {T X : M →ₗ[R] M} (hc : ∀ v, X (T v) = T (X v) + v)
    (hX : ∀ v, ∃ n, X^[n] v = 0) {N : Submodule R M} (hTN : ∀ v ∈ N, T v ∈ N)
    (hXN : ∀ v ∈ N, X v ∈ N) (htop : N ⊔ LinearMap.range T = ⊤) : N = ⊤ := by
  -- a class killed by `X` modulo `N` lies in `N`
  have hker : ∀ u, X u ∈ N → u ∈ N := by
    intro u hu
    obtain ⟨y, hy, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.1 (htop ▸ mem_top : u ∈ N ⊔ LinearMap.range T)
    have hlow : ∀ k : ℕ, T (X^[k + 1] w) + ((k + 1 : ℕ) : R) • X^[k] w ∈ N := by
      intro k
      induction k with
      | zero =>
        rw [map_add, hc, N.add_mem_iff_right (hXN y hy)] at hu
        simpa using hu
      | succ k ih =>
        have h := hXN _ ih
        rw [map_add, hc, map_smul, ← Function.iterate_succ_apply' X,
          ← Function.iterate_succ_apply' X] at h
        rw [Nat.cast_succ (k + 1), add_smul, one_smul, add_comm _ (X^[k + 1] w), ← add_assoc]
        exact h
    obtain ⟨n, hn⟩ := hX w
    have hdesc : ∀ j, X^[n - j] w ∈ N := by
      intro j
      induction j with
      | zero => rw [Nat.sub_zero, hn]; exact N.zero_mem
      | succ j ih =>
        rcases lt_or_ge j n with hj | hj
        · have e : n - j = n - (j + 1) + 1 := by omega
          have h := hlow (n - (j + 1))
          rw [← e, N.add_mem_iff_right (hTN _ ih), N.smul_mem_iff (Nat.cast_ne_zero.2 (by omega))]
            at h
          exact h
        · rwa [show n - (j + 1) = n - j by omega]
    have hw : w ∈ N := by simpa using hdesc n
    exact N.add_mem hy (hTN w hw)
  refine eq_top_iff'.2 fun v => ?_
  obtain ⟨n, hn⟩ := hX v
  induction n generalizing v with
  | zero => simp only [Function.iterate_zero, id_eq] at hn; exact hn ▸ N.zero_mem
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    exact hker v (ih (X v) hn)

/-- **The images of commuting raising operators do not span.**  If a submodule is stable under
all the operators and spans with the images of the `T i`, `i ∈ s`, then it is everything. -/
theorem eq_top_of_weyl_family {ι : Type*} [DecidableEq ι] {T X : ι → M →ₗ[R] M}
    (hc : ∀ i v, X i (T i v) = T i (X i v) + v)
    (hXT : ∀ i j, i ≠ j → ∀ v, X i (T j v) = T j (X i v))
    (hTT : ∀ i j v, T i (T j v) = T j (T i v)) (hX : ∀ i v, ∃ n, (X i)^[n] v = 0) (s : Finset ι)
    {N : Submodule R M} (hTN : ∀ i ∈ s, ∀ v ∈ N, T i v ∈ N) (hXN : ∀ i ∈ s, ∀ v ∈ N, X i v ∈ N)
    (htop : N ⊔ s.sup (fun i => LinearMap.range (T i)) = ⊤) : N = ⊤ := by
  induction s using Finset.induction_on generalizing N with
  | empty => simpa using htop
  | @insert a s ha ih =>
    refine eq_top_of_weyl (hc a) (hX a) (hTN a (Finset.mem_insert_self a s))
      (hXN a (Finset.mem_insert_self a s)) (ih (fun i hi v hv => ?_) (fun i hi v hv => ?_) ?_)
    · obtain ⟨y, hy, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.1 hv
      rw [map_add, hTT i a w]
      exact add_mem (le_sup_left (b := LinearMap.range (T a))
        (hTN i (Finset.mem_insert_of_mem hi) y hy))
        (le_sup_right (a := N) (LinearMap.mem_range_self _ _))
    · obtain ⟨y, hy, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.1 hv
      rw [map_add, hXT i a (fun e => ha (e ▸ hi)) w]
      exact add_mem (le_sup_left (b := LinearMap.range (T a))
        (hXN i (Finset.mem_insert_of_mem hi) y hy))
        (le_sup_right (a := N) (LinearMap.mem_range_self _ _))
    · rwa [Finset.sup_insert, ← sup_assoc] at htop

end Submodule
