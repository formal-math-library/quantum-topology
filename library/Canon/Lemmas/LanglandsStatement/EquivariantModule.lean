import Canon.Lemmas.LanglandsStatement.MonodromicExt
import Mathlib.LinearAlgebra.Lagrange

/-!
# Modules equivariant for a one-parameter group

Let a one-parameter group act on an affine scheme. Along the action map a module equivariant for the
multiplicative group embeds into Laurent polynomials with values in a vector space, the Euler
element going to `t d/dt`; so it is spanned by eigenvectors of the Euler element with integral
eigenvalues. For the additive group it embeds into polynomials, the generating vector field going
to `d/du`; so the vector field is locally nilpotent.

## Main results

* `Monodromic.isMonodromic_of_laurent`: the multiplicative group.
* `Monodromic.exists_pow_smul_eq_zero_of_polynomial`: the additive group.
-/

noncomputable section

universe u v

open Polynomial

namespace Monodromic

variable {k : Type v} [Field k] [CharZero k] {A : Type u} [Ring A] [Algebra k A] {E : A}
  {M : Type*} [AddCommGroup M] [Module A M] {M' : Type*} [AddCommGroup M'] [Module k M']

omit [CharZero k] in
/-- The coefficients of a polynomial in the Euler element applied to a vector. -/
theorem coeff_aeval_smul (ι : M →+ (ℤ →₀ M'))
    (hk : ∀ (a : k) (m : M) (c : ℤ), ι (algebraMap k A a • m) c = a • ι m c)
    (hE : ∀ (m : M) (c : ℤ), ι (E • m) c = (c : k) • ι m c) (f : k[X]) (m : M) (c : ℤ) :
    ι (aeval E f • m) c = f.eval (c : k) • ι m c := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_smul, Finsupp.add_apply, eval_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, eval_monomial, mul_smul, hk, mul_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hE, ih, smul_smul, pow_succ']

/-- A module that embeds into Laurent polynomials, the Euler element acting as `t d/dt`, is
monodromic. -/
theorem isMonodromic_of_laurent (ι : M →+ (ℤ →₀ M')) (hι : Function.Injective ι)
    (hk : ∀ (a : k) (m : M) (c : ℤ), ι (algebraMap k A a • m) c = a • ι m c)
    (hE : ∀ (m : M) (c : ℤ), ι (E • m) c = (c : k) • ι m c) : IsMonodromic k E M := by
  classical
  intro m
  let s := (ι m).support
  let p : ℤ → M := fun c => aeval E (Lagrange.basis s (fun d : ℤ => (d : k)) c) • m
  have hp : ∀ c ∈ s, ι (p c) = Finsupp.single c (ι m c) := fun c hc => Finsupp.ext fun d => by
    rw [coeff_aeval_smul ι hk hE]
    by_cases hd : d ∈ s
    · rcases eq_or_ne d c with rfl | hdc
      · rw [Lagrange.eval_basis_self Int.cast_injective.injOn hd, one_smul, Finsupp.single_eq_same]
      · rw [Lagrange.eval_basis_of_ne hdc.symm hd, zero_smul, Finsupp.single_eq_of_ne hdc]
    · rw [Finsupp.notMem_support_iff.1 hd, smul_zero,
        Finsupp.single_eq_of_ne (show d ≠ c from fun h => hd (h ▸ hc))]
  have hm : ∑ c ∈ s, p c = m := hι <| by
    rw [map_sum, Finset.sum_congr rfl hp]
    exact (ι m).sum_single
  rw [← hm]
  refine sum_mem fun c hc => AddSubmonoid.subset_closure ⟨(c : k), hι (Finsupp.ext fun d => ?_)⟩
  rw [hE, hk, hp c hc]
  rcases eq_or_ne d c with rfl | hdc
  · rfl
  · rw [Finsupp.single_eq_of_ne hdc, smul_zero, smul_zero]

omit [CharZero k] [Algebra k A] in
/-- A module that embeds into polynomials, an element acting as `d/du`, is killed vector by vector
by powers of that element. -/
theorem exists_pow_smul_eq_zero_of_polynomial {v : A} (ι : M →+ (ℕ →₀ M'))
    (hι : Function.Injective ι) (hv : ∀ (m : M) (c : ℕ), ι (v • m) c = (c + 1 : k) • ι m (c + 1))
    (m : M) : ∃ a : ℕ, v ^ a • m = 0 := by
  classical
  refine ⟨(ι m).support.sup id + 1, hι (Finsupp.ext fun c => ?_)⟩
  have key : ∀ a c, ∃ r : k, ι (v ^ a • m) c = r • ι m (c + a) := by
    intro a
    induction a with
    | zero => exact fun c => ⟨1, by simp⟩
    | succ a ih =>
      intro c
      obtain ⟨r, hr⟩ := ih (c + 1)
      exact ⟨(c + 1 : k) * r, by
        rw [pow_succ', mul_smul, hv, hr, smul_smul, show c + 1 + a = c + (a + 1) by omega]⟩
  obtain ⟨r, hr⟩ := key ((ι m).support.sup id + 1) c
  rw [hr, map_zero, Finsupp.notMem_support_iff.1 fun h => ?_, smul_zero, Finsupp.zero_apply]
  have := Finset.le_sup (f := id) h
  simp only [id] at this
  omega

end Monodromic
