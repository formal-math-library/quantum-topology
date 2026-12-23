/-
Azumaya algebras from dual operators.
-/
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Azumaya algebras from dual operators

An algebra `R` over a commutative ring `S ⊆ R` is Azumaya as soon as there are finitely many
`u k` and operators `r ↦ ∑ i, c k i * r * e k i` with values in `S` such that every `r` is the sum
of the `u k` with these values as coefficients.

## Main results

* `FurtherProofs.QuiverAzumaya.isAzumaya_of_dualOperators`.
-/

open scoped TensorProduct

open MulOpposite

namespace FurtherProofs.QuiverAzumaya

variable {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- **Azumaya algebras from dual operators.** -/
theorem isAzumaya_of_dualOperators (hinj : Function.Injective (algebraMap S R)) (u : κ → R)
    (c e : κ → ι → R) (h₁ : ∀ k r, ∃ s, ∑ i, c k i * r * e k i = algebraMap S R s)
    (h₂ : ∀ r, ∑ k, (∑ i, c k i * r * e k i) * u k = r) : IsAzumaya S R := by
  choose o ho using h₁
  let O : R →ₗ[S] κ → S :=
    { toFun := fun r k => o k r
      map_add' := fun r r' => funext fun k => hinj (by
        simp only [Pi.add_apply, map_add, ← ho, mul_add, add_mul, Finset.sum_add_distrib])
      map_smul' := fun s r => funext fun k => hinj (by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← ho, RingHom.id_apply,
          mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, ← Algebra.smul_def]) }
  let U : (κ → S) →ₗ[S] R := Fintype.linearCombination S u
  have hUO : U ∘ₗ O = LinearMap.id := LinearMap.ext fun r => by
    change ∑ k, o k r • u k = r
    simpa only [ho, ← Algebra.smul_def] using h₂ r
  have hproj : Module.Projective S R := Module.Projective.of_split O U hUO
  have hfin : Module.Finite S R :=
    Module.Finite.of_surjective U fun r => ⟨O r, LinearMap.congr_fun hUO r⟩
  have hfaith : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).2 hinj
  -- the inverse of `a ⊗ b ↦ (r ↦ a * r * b)`
  let Θ : Module.End S R →ₗ[S] R ⊗[S] Rᵐᵒᵖ :=
    ∑ k, ∑ i, (TensorProduct.mk S R Rᵐᵒᵖ).flip (op (u k)) ∘ₗ LinearMap.mulRight S (e k i) ∘ₗ
      LinearMap.applyₗ (c k i)
  have hΘ : Θ ∘ₗ (AlgHom.mulLeftRight S R).toLinearMap = LinearMap.id := by
    refine TensorProduct.ext' fun a b => ?_
    have e₁ : ∀ k, ∑ i, (a * c k i * b.unop * e k i) ⊗ₜ[S] op (u k) =
        a ⊗ₜ[S] op (o k b.unop • u k) := fun k => by
      rw [← TensorProduct.sum_tmul, op_smul, ← TensorProduct.smul_tmul, Algebra.smul_def,
        Algebra.commutes, ← ho, Finset.mul_sum]
      simp only [mul_assoc]
    have e₂ : Θ (AlgHom.mulLeftRight S R (a ⊗ₜ b)) =
        ∑ k, ∑ i, (a * c k i * b.unop * e k i) ⊗ₜ[S] op (u k) := by
      simp [Θ, LinearMap.sum_apply]
    refine e₂.trans ?_
    rw [Finset.sum_congr rfl fun k _ => e₁ k, ← TensorProduct.tmul_sum, ← Finset.op_sum]
    exact congrArg (fun r => a ⊗ₜ[S] op r) (LinearMap.congr_fun hUO b.unop)
  refine { hproj, hfin, hfaith with bij := ⟨?_, fun φ => ?_⟩ }
  · exact Function.LeftInverse.injective (g := Θ) fun t => LinearMap.congr_fun hΘ t
  · refine ⟨∑ k, ∑ i, (c k i) ⊗ₜ[S] op (e k i * φ (u k)), LinearMap.ext fun r => ?_⟩
    have e₃ := congrArg φ (LinearMap.congr_fun hUO r)
    change φ (∑ k, o k r • u k) = φ r at e₃
    rw [← e₃, map_sum]
    simp only [map_sum, LinearMap.sum_apply, AlgHom.mulLeftRight_apply, unop_op, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, ← ho, Finset.sum_mul]
    simp only [mul_assoc]

end FurtherProofs.QuiverAzumaya
