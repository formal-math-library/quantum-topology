/-
Derivations of an enveloping algebra along a homomorphism.
-/
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Derivations of an enveloping algebra

Let `φ` be a homomorphism from the enveloping algebra of a Lie algebra `L` to an algebra `M`.  A
derivation along `φ` is a linear map `D` with `D (a * b) = D a * φ b + φ a * D b`.  It may be
prescribed on `L` by any cocycle, and it is determined by its values on `L`.

## Main results

* `FurtherTheorems.EtingofKazhdan.exists_env_derivation`: existence.
* `FurtherTheorems.EtingofKazhdan.env_derivation_ext`: uniqueness.
-/

open UniversalEnvelopingAlgebra (ι)

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [Ring M] [Algebra K M]
  (φ : UniversalEnvelopingAlgebra K L →ₐ[K] M)

/-- A cocycle of a Lie algebra extends to a derivation of the enveloping algebra along `φ`. -/
theorem exists_env_derivation (c : L →ₗ[K] M)
    (hc : ∀ x y, c ⁅x, y⁆ = ⁅φ (ι K x), c y⁆ - ⁅φ (ι K y), c x⁆) :
    ∃ D : UniversalEnvelopingAlgebra K L →ₗ[K] M,
      (∀ a b, D (a * b) = D a * φ b + φ a * D b) ∧ ∀ x, D (ι K x) = c x := by
  let f : L →ₗ⁅K⁆ TrivSqZeroExt M M :=
    { toFun := fun x => .inl (φ (ι K x)) + .inr (c x)
      map_add' := fun x y => by
        ext <;> simp [-UniversalEnvelopingAlgebra.ι_apply]
      map_smul' := fun r x => by
        ext <;> simp [-UniversalEnvelopingAlgebra.ι_apply]
      map_lie' := fun {x y} => by
        ext
        · simp [-UniversalEnvelopingAlgebra.ι_apply, Ring.lie_def]
        · simp [-UniversalEnvelopingAlgebra.ι_apply, Ring.lie_def, hc]
          abel }
  obtain ⟨F, hF⟩ : ∃ F : UniversalEnvelopingAlgebra K L →ₐ[K] TrivSqZeroExt M M,
      ∀ x, F (ι K x) = f x :=
    ⟨UniversalEnvelopingAlgebra.lift K f, UniversalEnvelopingAlgebra.lift_ι_apply K f⟩
  have h1 : ∀ a, (F a).fst = φ a := AlgHom.congr_fun
    (φ₁ := (TrivSqZeroExt.fstHom K M M).comp F) (φ₂ := φ)
    (UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext K L fun x => by
      rw [AlgHom.comp_apply, hF]
      simp [f, -UniversalEnvelopingAlgebra.ι_apply])
  refine ⟨{
    toFun := fun a => (F a).snd
    map_add' := fun a b => by simp
    map_smul' := fun r a => by simp }, fun a b => ?_, fun x => ?_⟩
  · change (F (a * b)).snd = (F a).snd * φ b + φ a * (F b).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, h1, h1, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, add_comm]
  · change (F (ι K x)).snd = c x
    rw [hF]
    simp [f, -UniversalEnvelopingAlgebra.ι_apply]

variable {φ}

/-- Derivations of the enveloping algebra along `φ` that agree on the Lie algebra are equal. -/
theorem env_derivation_ext {D D' : UniversalEnvelopingAlgebra K L →ₗ[K] M}
    (hD : ∀ a b, D (a * b) = D a * φ b + φ a * D b)
    (hD' : ∀ a b, D' (a * b) = D' a * φ b + φ a * D' b) (h : ∀ x, D (ι K x) = D' (ι K x)) :
    D = D' := by
  have h1 : D 1 = 0 := by
    have := hD 1 1
    rwa [mul_one, map_one φ, mul_one, one_mul, left_eq_add] at this
  have h1' : D' 1 = 0 := by
    have := hD' 1 1
    rwa [mul_one, map_one φ, mul_one, one_mul, left_eq_add] at this
  refine LinearMap.ext fun a => ?_
  induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction with
  | hr r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, h1']
  | hι x => exact h x
  | hmul a b ha hb => rw [hD, hD', ha, hb]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

end FurtherTheorems.EtingofKazhdan
