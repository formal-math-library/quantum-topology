import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Elements with zero differential

That an element of a ring has zero absolute differential passes along maps of rings, from the
factors to a finite product, and back along étale faithfully flat maps.  It does not pass back
along all faithfully flat maps: over `𝔽₂[t]` it holds of `t` once `t` has a square root.

## Main results

* `FurtherTheory.ZeroDifferential.map_eq_zero`, `FurtherTheory.ZeroDifferential.eq_zero_of_etale`,
  `FurtherTheory.ZeroDifferential.eq_zero_of_bijective`.
* `FurtherTheory.ZeroDifferential.X_ne_zero`, `FurtherTheory.ZeroDifferential.squareRoot_eq_zero`.
-/

universe u

open Polynomial
open scoped TensorProduct KaehlerDifferential

namespace FurtherTheory.ZeroDifferential

variable {R S : Type u} [CommRing R] [CommRing S] {c : R}

/-- Maps of rings preserve elements with zero differential. -/
theorem map_eq_zero (f : R →+* S) (hc : KaehlerDifferential.D ℤ R c = 0) :
    KaehlerDifferential.D ℤ S (f c) = 0 := by
  algebraize [f]
  exact (KaehlerDifferential.map_D ℤ ℤ R S c).symm.trans (by rw [hc, map_zero])

/-- If an element has zero differential in a formally étale algebra, its differential becomes zero
after base change. -/
theorem one_tmul_eq_zero [Algebra R S] [Algebra.FormallyEtale R S]
    (hc : KaehlerDifferential.D ℤ S (algebraMap R S c) = 0) :
    (1 : S) ⊗ₜ[R] KaehlerDifferential.D ℤ R c = 0 := by
  rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, hc, map_zero]

/-- Étale faithfully flat maps of rings reflect elements with zero differential. -/
theorem eq_zero_of_etale {f : R →+* S} (hf : f.Etale) (hff : f.FaithfullyFlat)
    (hc : KaehlerDifferential.D ℤ S (f c) = 0) : KaehlerDifferential.D ℤ R c = 0 := by
  algebraize [f]
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) _
    ((one_tmul_eq_zero hc).trans (map_zero _).symm)

/-- An element of a finite product of rings has zero differential once its components have. -/
theorem eq_zero_of_bijective {n : ℕ} {S : Fin n → Type u} [∀ i, CommRing (S i)]
    (g : ∀ i, R →+* S i) (hg : Function.Bijective fun r i => g i r)
    (hc : ∀ i, KaehlerDifferential.D ℤ (S i) (g i c) = 0) : KaehlerDifferential.D ℤ R c = 0 := by
  let := fun i => (g i).toAlgebra
  let e : R ≃ₐ[R] (∀ i, S i) := AlgEquiv.ofBijective (Algebra.ofId R _) hg
  have := (Algebra.FormallyEtale.pi_iff S).1 (Algebra.FormallyEtale.of_equiv e)
  have h : KaehlerDifferential.D ℤ R c ⊗ₜ[R] (1 : ∀ i, S i) = 0 :=
    (TensorProduct.piRight R R _ S).injective (funext fun i =>
      (congrArg (TensorProduct.comm R (S i) _) (one_tmul_eq_zero (hc i))).trans (map_zero _))
  simpa using congrArg (TensorProduct.rid R _ ∘ LinearMap.lTensor _ e.symm.toLinearMap) h

/-- Squares have zero differential in characteristic two. -/
theorem mul_self_eq_zero [CharP R 2] (x : R) : KaehlerDifferential.D ℤ R (x * x) = 0 := by
  rw [Derivation.leibniz, ← two_smul R, CharTwo.two_eq_zero, zero_smul]

/-- The variable has nonzero differential in `𝔽₂[t]`. -/
theorem X_ne_zero : KaehlerDifferential.D ℤ (ZMod 2)[X] X ≠ 0 := fun h => by
  have h' := (derivative'.restrictScalars ℤ).liftKaehlerDifferential_comp_D (X : (ZMod 2)[X])
  rw [h, map_zero] at h'
  simp at h'

/-- The algebra `𝔽₂[t]` with a square root of `t` adjoined. -/
abbrev SquareRoot : Type := AdjoinRoot (X ^ 2 - C (X : (ZMod 2)[X]))

instance : Nontrivial SquareRoot := AdjoinRoot.nontrivial _ (by simp [degree_X_pow_sub_C])

instance : Module.FaithfullyFlat (ZMod 2)[X] SquareRoot := by
  have := (monic_X_pow_sub_C (X : (ZMod 2)[X]) two_ne_zero).free_adjoinRoot
  infer_instance

/-- The variable has zero differential once it has a square root. -/
theorem squareRoot_eq_zero :
    KaehlerDifferential.D ℤ SquareRoot (algebraMap (ZMod 2)[X] SquareRoot X) = 0 := by
  have := charP_of_injective_algebraMap (algebraMap (ZMod 2) SquareRoot).injective 2
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C (X : (ZMod 2)[X]))
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact (congrArg _ (h.symm.trans (pow_two _))).trans (mul_self_eq_zero _)

end FurtherTheory.ZeroDifferential
