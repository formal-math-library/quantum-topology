import Canon.RepresentationTheory.PolynomialInvariants
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Polynomial functions as diagonals of multilinear forms

A polynomial function is a sum of diagonals of multilinear forms of different degrees, and over an
infinite field each of them is as invariant as the sum.

## Main results

* `FurtherTheory.KostantSection.exists_sum_multilinearMap_eq`: the forms.
* `FurtherTheory.KostantSection.multilinearMap_comp_eq_of_sum`: their invariance.
-/

noncomputable section

open Module

namespace FurtherTheory.KostantSection

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **Polynomial functions are sums of diagonals of multilinear forms.** -/
theorem exists_sum_multilinearMap_eq {q : V → k} (hq : q ∈ polynomialFunctions k V) :
    ∃ (N : ℕ) (f : ∀ n : Fin N, MultilinearMap k (fun _ : Fin n ↦ V) k),
      ∀ z, q z = ∑ n, f n fun _ ↦ z := by
  let D (n : ℕ) : Submodule k (V → k) :=
    { carrier := {P | ∃ f : MultilinearMap k (fun _ : Fin n ↦ V) k, ∀ z, P z = f fun _ ↦ z}
      add_mem' := fun {P P'} ⟨f, hf⟩ ⟨f', hf'⟩ ↦ ⟨f + f', fun z ↦ by simp [hf, hf']⟩
      zero_mem' := ⟨0, fun z ↦ rfl⟩
      smul_mem' := fun c P ⟨f, hf⟩ ↦ ⟨c • f, fun z ↦ by simp [hf]⟩ }
  have hD : q ∈ ⨆ n, D n := by
    rw [polynomialFunctions, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hq
    refine Submodule.span_le.2 (fun P hP ↦ ?_) hq
    suffices ∃ n, P ∈ D n from Submodule.mem_iSup_of_mem this.choose this.choose_spec
    induction hP using Submonoid.closure_induction_left with
    | one => exact ⟨0, MultilinearMap.constOfIsEmpty k _ 1, fun z ↦ rfl⟩
    | mul_left l hl P _ h =>
      obtain ⟨l, rfl⟩ := hl
      obtain ⟨n, f, hf⟩ := h
      exact ⟨n + 1, LinearMap.uncurryLeft (M := fun _ ↦ V) (l.smulRight f), fun z ↦ by
        rw [Pi.mul_apply, hf, LinearMap.uncurryLeft_apply]; rfl⟩
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hD
  choose f hf using hg
  refine ⟨g.support.sup id + 1, fun n ↦ f n, fun z ↦ ?_⟩
  rw [Finsupp.sum, Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun n ↦ f n fun _ ↦ z)]
  refine (Finset.sum_congr rfl fun n _ ↦ hf n z).trans (Finset.sum_subset (fun n hn ↦ ?_) ?_)
  · exact Finset.mem_range_succ_iff.2 (Finset.le_sup (f := id) hn)
  · intro n _ hn
    rw [← hf, Finsupp.notMem_support_iff.1 hn, Pi.zero_apply]

/-- **The diagonals are as invariant as their sum.** -/
theorem multilinearMap_comp_eq_of_sum [Infinite k] {N : ℕ}
    {f : ∀ n : Fin N, MultilinearMap k (fun _ : Fin n ↦ V) k} {s : V →ₗ[k] V}
    (h : ∀ z, ∑ n, f n (fun _ ↦ s z) = ∑ n, f n fun _ ↦ z) (n : Fin N) (z : V) :
    f n (fun _ ↦ s z) = f n fun _ ↦ z := by
  let p : Polynomial k := ∑ n : Fin N, Polynomial.monomial n (f n (fun _ ↦ s z) - f n fun _ ↦ z)
  have hp : p = 0 := Polynomial.funext fun c ↦ by
    have hc := h (c • z)
    simp only [map_smul] at hc
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_zero]
    have hsmul (n : Fin N) (z : V) : f n (fun _ ↦ c • z) = c ^ (n : ℕ) * f n fun _ ↦ z := by
      simpa using (f n).map_smul_univ (fun _ ↦ c) fun _ ↦ z
    simp only [hsmul] at hc
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hc
    rw [← hc]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have h' := congrArg (fun p ↦ p.coeff n) hp
  simpa [p, Polynomial.coeff_monomial, Fin.val_inj, sub_eq_zero] using h'

end FurtherTheory.KostantSection
