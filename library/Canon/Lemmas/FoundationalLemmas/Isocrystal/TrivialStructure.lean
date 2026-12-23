import Canon.Lemmas.FoundationalLemmas.Isocrystal.Groups
import Canon.Lemmas.FoundationalLemmas.Isocrystal.KottwitzSet
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# What the axioms of a `G`-isocrystal force on simple representations

A `G`-isocrystal gives `σ ⊗ 1` on every trivial representation, and on a character of order two
of a constant group functor it gives a Frobenius whose value squares to one.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

variable {p k} {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}

/-- Two Frobenius-semilinear maps on `L ⊗ V` that agree on every `1 ⊗ v` are equal. -/
theorem frob_ext {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    {f g : (K(p, k) ⊗[(FixedField p k)] V) ≃ᶠˡ[p, k] (K(p, k) ⊗[(FixedField p k)] V)}
    (h : ∀ v : V, f (1 ⊗ₜ v) = g (1 ⊗ₜ v)) : f = g := by
  refine LinearEquiv.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a v =>
    have hav : (a ⊗ₜ[(FixedField p k)] v : K(p, k) ⊗[(FixedField p k)] V) = a • (1 ⊗ₜ v) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [hav, map_smulₛₗ, map_smulₛₗ, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Every `G`-isocrystal is `σ ⊗ 1` on a trivial representation: it fixes every `1 ⊗ v`. -/
theorem frob_trivial (N : WittVector.GIsocrystal p k G) (V : Type) [AddCommGroup V] [Module
    (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] (v : V) :
    N.frob (trivialRepresentation (FixedField p k) G V) (1 ⊗ₜ v) = 1 ⊗ₜ v := by
  have h := N.natural (trivialRepresentation (FixedField p k) G (FixedField p k))
      (trivialRepresentation (FixedField p k) G V)
    (LinearMap.toSpanSingleton (FixedField p k) V v) (fun _ _ _ => rfl) (1 ⊗ₜ 1)
  rw [N.unit _ fun _ => rfl, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply,
    one_smul] at h
  exact h

/-- The Frobenius of every `G`-isocrystal on a trivial representation is `σ ⊗ 1`. -/
theorem frob_trivial_eq (N : WittVector.GIsocrystal p k G) (V : Type) [AddCommGroup V]
    [Module (FixedField p k) V] [FiniteDimensional (FixedField p k) V] :
    N.frob (trivialRepresentation (FixedField p k) G V) =
      WittVector.FractionRing.frobeniusBaseChange p k V := by
  refine frob_ext fun v => ?_
  rw [frob_trivial N V v]
  change _ = φ(p, k) 1 ⊗ₜ v
  rw [map_one]

/-- On a character with values `±1` of a constant group functor the Frobenius of a `G`-isocrystal
takes `1 ⊗ 1` to `a ⊗ 1` with `a * a = 1`: the tensor square of the character is trivial. -/
theorem frob_sign_sq {Γ : Type} [Group Γ] (r : Γ →* Module.End (FixedField p k) (FixedField p k))
    (hr : ∀ g, r g 1 * r g 1 = 1)
    (N : WittVector.GIsocrystal p k (constant (FixedField p k) Γ)) (a : K(p, k))
    (ha : N.frob (ofAbstract (FixedField p k) r) (1 ⊗ₜ 1) = a ⊗ₜ 1) : a * a = 1 := by
  have h := N.tensor (ofAbstract (FixedField p k) r) (ofAbstract (FixedField p k) r)
    (trivialRepresentation (FixedField p k) _ ((FixedField p k) ⊗[(FixedField p k)]
      (FixedField p k))) (fun R g v w => ?_) 1 1
  · rw [frob_trivial N, ha, AlgebraTensorModule.distribBaseChange_tmul] at h
    have h' := congrArg ((TensorProduct.rid K(p, k) K(p, k)).toLinearMap ∘ₗ
      TensorProduct.map (AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)).toLinearMap
        (AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)).toLinearMap) h
    simpa using h'.symm
  · change AlgebraTensorModule.distribBaseChange (FixedField p k) R (FixedField p k) (FixedField p
      k) (1 ⊗ₜ (v ⊗ₜ w)) =
      ((r g).baseChange R (1 ⊗ₜ v)) ⊗ₜ ((r g).baseChange R (1 ⊗ₜ w))
    rw [AlgebraTensorModule.distribBaseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul]
    have e : ∀ x : (FixedField p k), r g x = r g 1 • x := fun x => by
      conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul]
      rw [smul_eq_mul, smul_eq_mul, mul_comm]
    rw [e v, e w, tmul_smul, tmul_smul, ← smul_tmul', tmul_smul, smul_smul, hr, one_smul]

end FoundationalLemmas.Isocrystal
