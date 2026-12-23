/-
Actions of gl_d on a commutative algebra are commuting actions by derivations.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction

/-!
# Algebras with an action of `𝔤𝔩_d` by derivations

A module algebra over the enveloping algebras of the Lie algebras `𝔤𝔩_(d v)` of the vertices is an
algebra on which these Lie algebras act by derivations that commute for different vertices.

## Main result

* `QuantumGroup.GlModuleAlgebra.exists_equiv_derivations`
-/

noncomputable section

namespace QuantumGroup

open SourceTargetQuiver ReductiveDatum TensorProduct

section ReductiveDatum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The derivations by which the Lie algebra acts on a module algebra. -/
def actionDerivations (σ : Bialgebra.ModuleAlgebra ℂ (G.envelopingAlgebra ℂ) A) :
    G.lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ A A where
  toFun x := Derivation.mk' (σ.act (envelopingAlgebra.ι _ ℂ x)) fun a b => by
    rw [σ.act_mul, envelopingAlgebra.comul_ι, TensorProduct.add_tmul]
    simp [add_comm, mul_comm b]
  map_add' x y := Derivation.ext fun a => by
    simp [← envelopingAlgebra.ιLinear_apply]
  map_smul' c x := Derivation.ext fun a => by
    simp [← envelopingAlgebra.ιLinear_apply]
  map_lie' {x y} := Derivation.ext fun a => by
    have h : envelopingAlgebra.ι G ℂ ⁅x, y⁆ =
        envelopingAlgebra.ι G ℂ x * envelopingAlgebra.ι G ℂ y -
          envelopingAlgebra.ι G ℂ y * envelopingAlgebra.ι G ℂ x :=
      (UniversalEnvelopingAlgebra.ι ℂ).map_lie x y
    simp [Derivation.commutator_apply, h]

/-- The module algebra structures over an enveloping algebra are the actions of the Lie algebra by
derivations. -/
def moduleAlgebraEquiv : Bialgebra.ModuleAlgebra ℂ (G.envelopingAlgebra ℂ) A ≃
    (G.lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ A A) where
  toFun := actionDerivations
  invFun := derivationModuleAlgebra G
  left_inv σ := by
    have h : derivationAct G (actionDerivations σ) = σ.act := AlgHom.ext fun u => by
      induction u using envelopingAlgebra_induction G with
      | hr r => rw [AlgHom.commutes, AlgHom.commutes]
      | hι x => exact LinearMap.ext (derivationAct_ι G _ x)
      | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
      | hadd a b ha hb => rw [map_add, map_add, ha, hb]
    obtain ⟨s, _, _⟩ := σ
    exact (Bialgebra.ModuleAlgebra.mk.injEq ..).mpr h
  right_inv φ := LieHom.ext fun x => Derivation.ext (derivationAct_ι G φ x)

end ReductiveDatum

universe u v

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]

/-- **Actions by derivations.**  On a commutative algebra the `U(𝔤𝔩_d)`-module algebra structures
are the actions of the Lie algebras `𝔤𝔩_(d v)` by derivations in which those of different vertices
commute. -/
theorem GlModuleAlgebra.exists_equiv_derivations :
    ∃ e : GlModuleAlgebra d A ≃
        {D : ∀ v, (gl (d v)).lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ A A //
          ∀ v w, v ≠ w → ∀ x y, ⁅D v x, D w y⁆ = 0},
      ∀ σ v x a, (e σ).1 v x a = (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) a := by
  classical
  refine ⟨⟨fun σ => ⟨fun v => moduleAlgebraEquiv (σ.atVertex v), fun v w h x y =>
      Derivation.ext fun a => ?_⟩,
    fun D => ⟨fun v => moduleAlgebraEquiv.symm (D.1 v), fun v w h =>
      QuiverFrobenius.commute_derivationAct _ _ (D.2 v w h)⟩, fun σ => ?_, fun D => ?_⟩,
    fun _ _ _ _ => rfl⟩
  · exact sub_eq_zero.2 (LinearMap.congr_fun (σ.commute v w h (envelopingAlgebra.ι _ ℂ x)
      (envelopingAlgebra.ι _ ℂ y)) a)
  · exact (mk.injEq ..).mpr (funext fun v => moduleAlgebraEquiv.symm_apply_apply (σ.atVertex v))
  · exact Subtype.ext (funext fun v => moduleAlgebraEquiv.apply_symm_apply (D.1 v))

end QuantumGroup
