/-
The natural action of gl_d on functions is the derivative of the change of basis.
-/
import Canon.Models.FurtherNotions.QuantumQuiver.ChangeOfBasis
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The derivative of the change of basis

The group `GL_d` acts by change of basis on the representations of the double of a quiver, and so on
their functions.  The natural action of the Lie algebra `𝔤𝔩_d` is the derivative of this action.

## Main definitions

* `QuantumGroup.IsDerivativeAlong`: the derivatives along one-parameter groups.

## Main results

* `QuantumGroup.isNaturalAction_iff_isDerivativeAlong`
-/

noncomputable section

namespace QuantumGroup

open SourceTargetQuiver ReductiveDatum TensorProduct FurtherNotions

universe u v

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

/-- `D` is the derivative at `t = 0` of the action of `exp (t B)`, at the vertex `w`, on functions:
`g f` has the value `f (g⁻¹ • X)` at `X`. -/
def IsDerivativeAlong (w : Q.I₀) (B : Matrix (Fin (d w)) (Fin (d w)) ℂ)
    (D : QuiverCoordinateRing ℂ Q d →ₗ[ℂ] QuiverCoordinateRing ℂ Q d) : Prop :=
  ∀ f X, HasDerivAt
    (fun t : ℂ => value (changeOfBasis (Function.update 1 w (expGL (t • B)))⁻¹ X) f)
    (value X (D f)) 0

omit [DecidableEq Q.I₀] in
/-- Each element of `𝔤𝔩_(d w)` acts as a derivation. -/
theorem GlModuleAlgebra.act_ι_mul {Z : Type*} [Ring Z] [Algebra ℂ Z] (σ : GlModuleAlgebra d Z) (w : Q.I₀)
    (u : (gl (d w)).lieAlgebra ℂ) (a b : Z) :
    (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ u) (a * b) =
      (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ u) a * b +
        a * (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ u) b := by
  rw [(σ.atVertex w).act_mul, envelopingAlgebra.comul_ι, TensorProduct.add_tmul]
  simp

omit [DecidableEq Q.I₀] in
/-- A derivation that agrees with the action of `u` on the coordinates is this action. -/
theorem GlModuleAlgebra.act_eq_derivation (σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)) (w : Q.I₀)
    (u : (gl (d w)).lieAlgebra ℂ)
    (D : Derivation ℂ (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ))
    (h : ∀ x i j, (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ u)
      (QuiverCoordinateRing.gen ℂ Q d x i j) = D (MvPolynomial.X ⟨x, (i, j)⟩))
    (f : QuiverCoordinateRing ℂ Q d) :
    (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ u) f = D f := by
  have h0 : ∀ c : ℂ, (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ u)
      (algebraMap ℂ (QuiverCoordinateRing ℂ Q d) c) = 0 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, (σ.atVertex w).act_one,
      envelopingAlgebra.counit_ι, zero_smul, smul_zero]
  induction f using MvPolynomial.induction_on with
  | C a => exact (h0 a).trans (Derivation.map_algebraMap D a).symm
  | add p q hp hq =>
    exact (map_add _ p q).trans ((congrArg₂ (· + ·) hp hq).trans (map_add D p q).symm)
  | mul_X p e hp =>
    refine (σ.act_ι_mul w u p (QuiverCoordinateRing.gen ℂ Q d e.1 e.2.1 e.2.2)).trans ?_
    rw [hp, h]
    refine Eq.trans ?_ (D.leibniz p (MvPolynomial.X e)).symm
    exact (add_comm _ _).trans (congrArg (p * D (MvPolynomial.X e) + ·) (mul_comm _ _))

/-- The element of `GL_d` that is `exp (t B)` at the vertex `w`. -/
theorem update_expGL (w : Q.I₀) (B : Matrix (Fin (d w)) (Fin (d w)) ℂ) (t : ℂ) :
    (Function.update 1 w (expGL (t • B)) : ∀ v, Matrix.GeneralLinearGroup (Fin (d v)) ℂ) =
      fun v => expGL (t • QuiverFrobenius.actingFamily w B v) := by
  funext v
  rcases eq_or_ne v w with rfl | h
  · simp [QuiverFrobenius.actingFamily, QuiverFrobenius.vertexMatrix_self]
  · simp [QuiverFrobenius.actingFamily, QuiverFrobenius.vertexMatrix_of_ne h, h, expGL_zero]

/-- The derivative along `exp (t B)` is the derivation of `B`, and nothing else. -/
theorem isDerivativeAlong_iff (w : Q.I₀) (B : Matrix (Fin (d w)) (Fin (d w)) ℂ)
    (D : QuiverCoordinateRing ℂ Q d →ₗ[ℂ] QuiverCoordinateRing ℂ Q d) :
    IsDerivativeAlong w B D ↔
      ∀ f, D f = QuiverFrobenius.familyDerivation (QuiverFrobenius.actingFamily w B) f := by
  have h : ∀ f X, HasDerivAt
      (fun t : ℂ => value (changeOfBasis (Function.update 1 w (expGL (t • B)))⁻¹ X) f)
      (value X (QuiverFrobenius.familyDerivation (QuiverFrobenius.actingFamily w B) f)) 0 := by
    intro f X
    simp only [update_expGL]
    exact hasDerivAt_value _ X f
  refine ⟨fun hD f => ?_, fun hD f X => by rw [hD]; exact h f X⟩
  exact MvPolynomial.funext fun x =>
    (hD f fun y i j => x ⟨y, (i, j)⟩).unique (h f fun y i j => x ⟨y, (i, j)⟩)

/-- **The action of the group.** On `O(M_fr(Q, d))` an action is natural exactly when it is the
derivative of the action of `GL_d` by change of basis: `h_μ`, `e_p` and `f_p` at the vertex `w` act
as the one-parameter groups of the diagonal matrix of `μ` and of the matrix units `(p, p + 1)` and
`(p + 1, p)`. -/
theorem isNaturalAction_iff_isDerivativeAlong
    (σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)) :
    IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ ↔ ∀ w : Q.I₀,
      (∀ μ : (Fin (d w) → ℤ) →+ ℤ,
        IsDerivativeAlong w (Matrix.diagonal fun i => (μ (Pi.single i 1) : ℂ))
          ((σ.atVertex w).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d w)) ℂ μ)))) ∧
        ∀ (p : Fin (d w - 1)) (i j : Fin (d w)), (i : ℕ) = p → (j : ℕ) = p + 1 →
          IsDerivativeAlong w (Matrix.single i j 1)
              ((σ.atVertex w).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl (d w)) ℂ p))) ∧
            IsDerivativeAlong w (Matrix.single j i 1)
              ((σ.atVertex w).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl (d w)) ℂ p))) := by
  have key : ∀ (w : Q.I₀) (u : (gl (d w)).lieAlgebra ℂ) (B : Matrix (Fin (d w)) (Fin (d w)) ℂ),
      QuiverFrobenius.lieVectorRep (d w) u = B →
      (IsDerivativeAlong w B ((σ.atVertex w).act (envelopingAlgebra.ι _ ℂ u)) ↔
        ∀ x i j, (σ.atVertex w).act (envelopingAlgebra.ι _ ℂ u)
          (QuiverCoordinateRing.gen ℂ Q d x i j) =
            QuiverFrobenius.naturalDerivation w u (MvPolynomial.X ⟨x, (i, j)⟩)) := by
    rintro w u _ rfl
    rw [isDerivativeAlong_iff]
    exact ⟨fun h x i j => h _, fun h f => σ.act_eq_derivation w u _ h f⟩
  constructor
  · refine fun hσ w => ⟨fun μ => (key w _ _ (QuiverFrobenius.lieVectorRep_h (d w) μ)).2
      fun x i j => (hσ.act_h w x i j μ).trans
        (QuiverFrobenius.naturalDerivation_h w x i j μ).symm, ?_⟩
    rintro p ⟨i, hi⟩ ⟨j, hj⟩ rfl rfl
    exact ⟨(key w _ _ (QuiverFrobenius.lieVectorRep_e (d w) p)).2 fun x i j =>
        (hσ.act_e w x i j p).trans (QuiverFrobenius.naturalDerivation_e w x i j p).symm,
      (key w _ _ (QuiverFrobenius.lieVectorRep_f (d w) p)).2 fun x i j =>
        (hσ.act_f w x i j p).trans (QuiverFrobenius.naturalDerivation_f w x i j p).symm⟩
  · intro h
    exact ⟨fun w x i j μ => ((key w _ _ (QuiverFrobenius.lieVectorRep_h (d w) μ)).1
          ((h w).1 μ) x i j).trans (QuiverFrobenius.naturalDerivation_h w x i j μ),
      fun w x i j p => ((key w _ _ (QuiverFrobenius.lieVectorRep_e (d w) p)).1
          ((h w).2 p _ _ rfl rfl).1 x i j).trans (QuiverFrobenius.naturalDerivation_e w x i j p),
      fun w x i j p => ((key w _ _ (QuiverFrobenius.lieVectorRep_f (d w) p)).1
          ((h w).2 p _ _ rfl rfl).2 x i j).trans (QuiverFrobenius.naturalDerivation_f w x i j p)⟩

end QuantumGroup
