import Canon.Lemmas.JonesRep.SpectralFilter
import Canon.Lemmas.JonesRep.TorusLift
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The spectral decomposition of a unitary element

A unitary element `g` of a finite-dimensional C⋆-algebra, such as a product of matrix algebras
with their operator norms, is annihilated by a polynomial with simple roots
(`aeval_prod_toFinset_eq_zero`: for a normal element `b`, `b * (b * y) = 0` implies
`b * y = 0`), so it has a spectral decomposition `g = ∑ μ j • Q j` with orthogonal idempotents
and scalars of modulus one (`exists_spectral_of_unitary`). This is the form in which
`Canon.Lemmas.JonesRep.TorusLift` takes a unitary element.
-/

namespace JonesRep

open Polynomial NormedSpace

section CStar

variable {𝔸 : Type*} [NormedRing 𝔸] [StarRing 𝔸] [CStarRing 𝔸]

/-- A normal element `b` of a C⋆-algebra that kills `b * y` kills `y`. -/
theorem mul_eq_zero_of_mul_mul_eq_zero {b y : 𝔸} (hb : star b * b = b * star b)
    (h : b * (b * y) = 0) : b * y = 0 := by
  have h1 : star b * (b * y) = 0 := by
    rw [← CStarRing.star_mul_self_eq_zero_iff, star_mul, star_star, mul_assoc,
      ← mul_assoc b (star b), ← hb, mul_assoc (star b) b, h, mul_zero, mul_zero]
  rw [← CStarRing.star_mul_self_eq_zero_iff, star_mul, mul_assoc, h1, mul_zero]

variable [NormedAlgebra ℂ 𝔸] [StarModule ℂ 𝔸] {g : 𝔸}

omit [CStarRing 𝔸] in
/-- For a unitary element `g`, the elements `g - c` are normal. -/
theorem star_aeval_X_sub_C_mul (hg : star g * g = 1) (hg' : g * star g = 1) (c : ℂ) :
    star (aeval g (X - C c)) * aeval g (X - C c) =
      aeval g (X - C c) * star (aeval g (X - C c)) := by
  simp only [map_sub, aeval_X, aeval_C, star_sub, Algebra.algebraMap_eq_smul_one, star_smul,
    star_one, sub_mul, mul_sub, hg, hg', smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- **A unitary element is annihilated by a polynomial without multiple roots.** If a product
of linear factors annihilates a unitary element of a C⋆-algebra, then so does the product of
its distinct factors. -/
theorem aeval_prod_toFinset_eq_zero (hg : star g * g = 1) (hg' : g * star g = 1)
    (s : Multiset ℂ) (h : aeval g (s.map fun c => X - C c).prod = 0) :
    aeval g (∏ c ∈ s.toFinset, (X - C c)) = 0 := by
  have key : ∀ s : Multiset ℂ, ∀ z : 𝔸, aeval g (s.map fun c => X - C c).prod * z = 0 →
      aeval g (∏ c ∈ s.toFinset, (X - C c)) * z = 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro z hz; simpa using hz
    | cons a s ih =>
      intro z hz
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, mul_assoc] at hz
      have h1 := ih _ hz
      rw [Multiset.toFinset_cons]
      by_cases ha : a ∈ s.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        rw [← Finset.mul_prod_erase _ _ ha, map_mul, mul_assoc] at h1 ⊢
        rw [← mul_assoc (aeval g (∏ x ∈ s.toFinset.erase a, (X - C x))), ← map_mul, mul_comm,
          map_mul, mul_assoc] at h1
        exact mul_eq_zero_of_mul_mul_eq_zero (star_aeval_X_sub_C_mul hg hg' a) h1
      · rw [Finset.prod_insert ha, mul_comm, map_mul, mul_assoc]
        exact h1
  have := key s 1 (by rw [mul_one]; exact h)
  rwa [mul_one] at this

open Classical in
/-- **The spectral decomposition of a unitary element** of a finite-dimensional C⋆-algebra:
orthogonal idempotents `Q j` with sum `1` and scalars `μ j` of modulus one with
`g = ∑ μ j • Q j`. -/
theorem exists_spectral_of_unitary [FiniteDimensional ℂ 𝔸] [Nontrivial 𝔸] (hg : star g * g = 1)
    (hg' : g * star g = 1) :
    ∃ (s : Finset ℂ) (μ : s → ℂ) (Q : s → 𝔸), (∀ j k, Q j * Q k = if j = k then Q j else 0) ∧
      ∑ j, Q j = 1 ∧ (∀ j, ‖μ j‖ = 1) ∧ g = ∑ j, μ j • Q j := by
  have hint : IsIntegral ℂ g := Algebra.IsIntegral.isIntegral g
  have hsplit := (IsAlgClosed.splits (minpoly ℂ g)).eq_prod_roots_of_monic (minpoly.monic hint)
  have h0 : aeval g (∏ c ∈ (minpoly ℂ g).roots.toFinset, (X - C c)) = 0 :=
    aeval_prod_toFinset_eq_zero hg hg' _ (by rw [← hsplit]; exact minpoly.aeval ℂ g)
  set s := (minpoly ℂ g).roots.toFinset with hs
  have hne : Nonempty s := by
    by_contra hemp
    rw [Finset.nonempty_coe_sort, Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.prod_empty, map_one] at h0
    exact one_ne_zero h0
  rw [← Finset.prod_coe_sort s] at h0
  obtain ⟨hQ, hsum, hS⟩ := spectral_of_aeval_eq_zero (μ := fun j : s => (j : ℂ))
    Subtype.val_injective h0
  obtain ⟨Q, hQdef⟩ : ∃ Q : s → 𝔸,
      ∀ j, aeval g (Lagrange.basis Finset.univ (fun j : s => (j : ℂ)) j) = Q j := ⟨_, fun _ => rfl⟩
  simp only [hQdef] at hQ hsum hS
  refine ⟨s, fun j => if Q j = 0 then 1 else (j : ℂ), Q, hQ, hsum, fun j => ?_, ?_⟩
  · beta_reduce
    by_cases hj : Q j = 0
    · rw [if_pos hj, norm_one]
    · rw [if_neg hj]
      -- an eigenvalue of a unitary element has modulus one
      have h1 : g * Q j = (j : ℂ) • Q j := mul_spectral hQ hS j
      have h2 : star (g * Q j) * (g * Q j) = star (Q j) * Q j := by
        rw [star_mul, mul_assoc, ← mul_assoc (star g), hg, one_mul]
      rw [h1, star_smul, smul_mul_smul_comm] at h2
      have h3 : (star (j : ℂ) * (j : ℂ) - 1) • (star (Q j) * Q j) = 0 := by
        rw [sub_smul, h2, one_smul, sub_self]
      have h4 : star (Q j) * Q j ≠ 0 := fun h => hj (CStarRing.star_mul_self_eq_zero_iff _ |>.1 h)
      have h5 : star (j : ℂ) * (j : ℂ) = 1 :=
        sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h4)
      rw [Complex.star_def, Complex.conj_mul'] at h5
      have h6 : ‖(j : ℂ)‖ ^ 2 = 1 := by exact_mod_cast h5
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h6
  · conv_lhs => rw [hS]
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    by_cases hj : Q j = 0
    · rw [hj, smul_zero, smul_zero]
    · rw [if_neg hj]

end CStar

end JonesRep
