import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.Poisson.PlaneBracket
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hamiltonian actions as actions of a group scheme

A Hamiltonian action of a complex algebraic group asks its complex points to preserve the bracket
and the comoment map.  By Cartier's theorem the group is reduced, so this is the condition on the
group scheme: the coaction is a map of Poisson algebras, and the comoment map is one of comodules.
-/

open TensorProduct HopfAlgebra PoissonPlane

namespace HamiltonianAction

variable {G : ComplexAlgebraicGroup}

/-- The coaction `Φ` of the group scheme `G` on its Lie algebra is the adjoint one: for the
universal point `g`, the derivative of a function `f` in the direction `Ad_g ξ` is that of
`x ↦ f (g x g⁻¹)` in the direction `ξ`. -/
def IsAdjointCoaction (Φ : G.LieAlg →ₗ[ℂ] G.LieAlg ⊗[ℂ] G.functions) : Prop :=
  ∀ (ξ : G.LieAlg) (f : G.functions), TensorProduct.lid ℂ G.functions
      (((PointDerivation.toForm ℂ G.functions).flip f).rTensor G.functions (Φ ξ)) =
    TensorProduct.lid ℂ G.functions ((PointDerivation.toForm ℂ G.functions ξ).rTensor
      G.functions (conjugationCoaction ℂ G.functions f))

/-- Contraction with a linear form and with a complex point. -/
theorem apply_lid_rTensor {V : Type*} [AddCommGroup V] [Module ℂ V] (g : G.Point) (l : V →ₗ[ℂ] ℂ)
    (z : V ⊗[ℂ] G.functions) : g (TensorProduct.lid ℂ G.functions (l.rTensor G.functions z)) =
      l (TensorProduct.rid ℂ V (g.toLinearMap.lTensor V z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mul_comm]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- A coaction on the Lie algebra is the adjoint one exactly when the complex points act by the
adjoint action. -/
theorem isAdjointCoaction_iff {Φ : G.LieAlg →ₗ[ℂ] G.LieAlg ⊗[ℂ] G.functions} :
    IsAdjointCoaction Φ ↔ ∀ (g : G.Point) (ξ : G.LieAlg),
      TensorProduct.rid ℂ G.LieAlg (g.toLinearMap.lTensor G.LieAlg (Φ ξ)) =
        PointDerivation.adjoint g ξ := by
  have h (g : G.Point) (ξ : G.LieAlg) (f : G.functions) :
      g (TensorProduct.lid ℂ G.functions ((PointDerivation.toForm ℂ G.functions ξ).rTensor
        G.functions (conjugationCoaction ℂ G.functions f))) =
      PointDerivation.toForm ℂ G.functions (PointDerivation.adjoint g ξ) f := by
    rw [apply_lid_rTensor, rid_lTensor_conjugationCoaction, PointDerivation.adjoint_apply]
  constructor
  · intro hΦ g ξ
    refine PointDerivation.ext fun f => ?_
    rw [← h, ← hΦ, apply_lid_rTensor, LinearMap.flip_apply]
  · intro hΦ ξ f
    refine (TensorProduct.lid ℂ G.functions).symm.injective (tensor_ext_of_points fun g => ?_)
    have h1 (v : G.functions) : TensorProduct.rid ℂ ℂ (g.toLinearMap.lTensor ℂ
        ((TensorProduct.lid ℂ G.functions).symm v)) = g v := by simp
    rw [h1, h1, h, apply_lid_rTensor, hΦ, LinearMap.flip_apply]

variable (G) in
/-- The group scheme has exactly one adjoint coaction. -/
theorem existsUnique_isAdjointCoaction :
    ∃! Φ : G.LieAlg →ₗ[ℂ] G.LieAlg ⊗[ℂ] G.functions, IsAdjointCoaction Φ := by
  obtain ⟨Φ, hΦ, -⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
  refine ⟨Φ, isAdjointCoaction_iff.2 hΦ, fun Ψ hΨ => LinearMap.ext fun ξ =>
    tensor_ext_of_points fun g => ?_⟩
  rw [isAdjointCoaction_iff.1 hΨ, hΦ]

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- A coaction and a comoment map are a Hamiltonian action of the complex algebraic group `G`
exactly when the group scheme acts by them: the coaction `A → A ⊗ ℂ[G]` is a map of Poisson
algebras, where `ℂ[G]` has the bracket zero, and the comoment map is a map of Lie algebras and of
comodules, for the adjoint coaction `Φ`, that generates the infinitesimal action. -/
theorem exists_coaction_eq_iff {P : PoissonAlgebra ℂ A}
    {Φ : G.LieAlg →ₗ[ℂ] G.LieAlg ⊗[ℂ] G.functions} (hΦ : IsAdjointCoaction Φ)
    (ρ : RightComodule ℂ G.functions A) (μ : G.LieAlg →ₗ[ℂ] A) :
    (∃ a : HamiltonianAction P G, a.coaction = ρ ∧ a.comoment = μ) ↔
      (ρ.coact 1 = 1 ∧ (∀ x y, ρ.coact (x * y) = ρ.coact x * ρ.coact y) ∧
        ∀ x y, ρ.coact (P.bracket x y) =
          (P.tensorProduct (zeroBracket ℂ G.functions)).bracket (ρ.coact x) (ρ.coact y)) ∧
      (∀ ξ η, μ ⁅ξ, η⁆ = P.bracket (μ ξ) (μ η)) ∧ (∀ ξ, ρ.coact (μ ξ) = μ.rTensor _ (Φ ξ)) ∧
        ∀ ξ x, P.bracket (μ ξ) x = ρ.formAction (PointDerivation.toForm ℂ G.functions ξ) x := by
  have h1 (g : G.Point) (z w : A ⊗[ℂ] G.functions) : TensorProduct.rid ℂ A
      (g.toLinearMap.lTensor A ((P.tensorProduct (zeroBracket ℂ G.functions)).bracket z w)) =
      P.bracket (TensorProduct.rid ℂ A (g.toLinearMap.lTensor A z))
        (TensorProduct.rid ℂ A (g.toLinearMap.lTensor A w)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul c d =>
        simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
          zeroBracket_apply, smul_smul, mul_comm]
  have h2 (g : G.Point) (z : G.LieAlg ⊗[ℂ] G.functions) : TensorProduct.rid ℂ A
      (g.toLinearMap.lTensor A (μ.rTensor _ z)) =
      μ (TensorProduct.rid ℂ _ (g.toLinearMap.lTensor _ z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    refine ⟨⟨a.coact_one, a.coact_mul, fun x y => tensor_ext_of_points fun g => ?_⟩,
      a.comoment_lie, fun ξ => tensor_ext_of_points fun g => ?_, a.bracket_comoment⟩
    · rw [h1]
      exact a.act_bracket g x y
    · rw [h2, isAdjointCoaction_iff.1 hΦ]
      exact a.comoment_adjoint g ξ
  · rintro ⟨⟨h3, h4, h5⟩, h6, h7, h8⟩
    refine ⟨⟨ρ, h3, h4, fun g x y => ?_, μ, h6, fun g ξ => ?_, h8⟩, rfl, rfl⟩
    · rw [RightComodule.formAction_apply, h5, h1]
      rfl
    · rw [RightComodule.formAction_apply, h7, h2, isAdjointCoaction_iff.1 hΦ]

end HamiltonianAction
