/-
The operators of gauge transformed tensors.
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor
import Canon.Lemmas.Lie.TrigonometricRMatrix.Equivalence
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Tensor

/-!
# Gauge transformations of solutions

A scalar, a change of scale, an automorphism and a gauge `exp (u ad a)` by an element that
annihilates the values of a solution act on the operator of the second leg by conjugation and one
more factor, and keep the equation of a unitary kernel.

## Main definitions

* `LieAlgebra.gaugeTransform`: the transformed tensor.

## Main results

* `LieAlgebra.killingContract_gaugeTransform`: its operator.
* `LieAlgebra.loopEquation_gaugeTransform`: its equation.
-/

noncomputable section

open TensorProduct Module Filter Topology

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

omit [FiniteDimensional ℂ g] in
/-- The operator of the second leg for the Killing form. -/
theorem tensorOperator_comm_eq_killingContract (t : g ⊗[ℂ] g) :
    LinearMap.BilinForm.tensorOperator (killingForm ℂ g) (TensorProduct.comm ℂ g g t) =
      killingContract ℂ g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    ext x
    rw [TensorProduct.comm_tmul, LinearMap.BilinForm.tensorOperator_tmul, killingContract_tmul,
      LieModule.traceForm_comm]

omit [FiniteDimensional ℂ g] in
/-- The operator of the images of a tensor under automorphisms. -/
theorem killingContract_map_lieEquiv (σ φ : g ≃ₗ⁅ℂ⁆ g) (t : g ⊗[ℂ] g) (x : g) :
    killingContract ℂ g (TensorProduct.map (φ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g) t) x =
      φ (killingContract ℂ g t (σ.symm x)) := by
  change _ = (φ : g →ₗ[ℂ] g) _
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul p q =>
    rw [TensorProduct.map_tmul, killingContract_tmul, killingContract_tmul, map_smul]
    congr 1
    rw [← killingForm_of_equiv_apply σ (σ.symm x) q, LieEquiv.apply_symm_apply]
    rfl

/-- The exponentials of `ad a` commute with the operator of a tensor that `a` annihilates. -/
theorem killingContract_comm_expAdjoint {a : g} {φ : ℂ → g ≃ₗ⁅ℂ⁆ g}
    (hφ : ∀ u, (φ u : g →ₗ[ℂ] g) = expAdjoint a u) {t : g ⊗[ℂ] g} (ht : ⁅a, t⁆ = 0) (v : ℂ)
    (x : g) : killingContract ℂ g t (φ v x) = φ v (killingContract ℂ g t x) := by
  have h := killingContract_map_lieEquiv (φ v) (φ v) t (φ v x)
  rwa [hφ, map_expAdjoint_eq_self a ht, LieEquiv.symm_apply_apply] at h

/-- A scalar, a change of scale, an automorphism and a family of gauges applied to a tensor valued
function. -/
def gaugeTransform (c μ : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g) (φ : ℂ → g ≃ₗ⁅ℂ⁆ g) (r : ℂ → g ⊗[ℂ] g) (u : ℂ) :
    g ⊗[ℂ] g :=
  c • TensorProduct.map ((φ u).trans σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g) (r (μ * u))

omit [FiniteDimensional ℂ g] in
/-- The operator of a transformed tensor. -/
theorem killingContract_gaugeTransform (c μ : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g) (φ : ℂ → g ≃ₗ⁅ℂ⁆ g)
    (r : ℂ → g ⊗[ℂ] g) (u : ℂ) (x : g) :
    killingContract ℂ g (gaugeTransform c μ σ φ r u) x =
      c • σ (φ u (killingContract ℂ g (r (μ * u)) (σ.symm x))) := by
  rw [gaugeTransform, map_smul, LinearMap.smul_apply, killingContract_map_lieEquiv]
  rfl

omit [FiniteDimensional ℂ g] in
/-- A scaled and gauged change of a tensor keeps the equation of a unitary kernel. -/
theorem loopEquation_gaugeTransform (c μ : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g) {φ : ℂ → g ≃ₗ⁅ℂ⁆ g}
    (hadd : ∀ u v x, φ (u + v) x = φ u (φ v x)) (hφ0 : ∀ x, φ 0 x = x)
    {r : ℂ → g ⊗[ℂ] g} {x y : ℂ}
    (hcomm : ∀ z ∈ ({μ * (x + y), μ * (-y), μ * y} : Set ℂ), ∀ v w,
      killingContract ℂ g (r z) (φ v w) = φ v (killingContract ℂ g (r z) w))
    (h : BelavinDrinfeld.LoopEquation (fun u => killingContract ℂ g (r u)) (μ * x) (μ * y)) :
    BelavinDrinfeld.LoopEquation (fun u => killingContract ℂ g (gaugeTransform c μ σ φ r u))
      x y := by
  intro η ζ
  simp only [killingContract_gaugeTransform]
  set η' := σ.symm η with hη'
  set ζ' := σ.symm ζ with hζ'
  have h' := congrArg (fun w => (c * c) • σ (φ x w)) (h η' (φ y ζ'))
  simp only [← mul_add, ← mul_neg] at h'
  have hs : ∀ (s : ℂ) (w : g), σ (s • w) = s • σ w := fun s w =>
    map_smul (σ : g →ₗ[ℂ] g) s w
  have hp : ∀ (s : ℂ) (u : ℂ) (w : g), φ u (s • w) = s • φ u w := fun s u w =>
    map_smul (φ u : g →ₗ[ℂ] g) s w
  have hk : ∀ (u : ℂ) (s : ℂ) (w : g),
      killingContract ℂ g (r u) (s • w) = s • killingContract ℂ g (r u) w :=
    fun u s w => map_smul _ s w
  have hσ0 : σ (0 : g) = 0 := map_zero (σ : g →ₗ[ℂ] g)
  have hφ00 : φ x (0 : g) = 0 := map_zero (φ x : g →ₗ[ℂ] g)
  have hσa : ∀ v w : g, σ (v + w) = σ v + σ w := map_add (σ : g →ₗ[ℂ] g)
  have hσb : ∀ v w : g, σ (v - w) = σ v - σ w := map_sub (σ : g →ₗ[ℂ] g)
  have hφa : ∀ v w : g, φ x (v + w) = φ x v + φ x w := map_add (φ x : g →ₗ[ℂ] g)
  have hφb : ∀ v w : g, φ x (v - w) = φ x v - φ x w := map_sub (φ x : g →ₗ[ℂ] g)
  rw [hφb, hσb, smul_sub, hφa, hσa, smul_add, hφ00, hσ0, smul_zero] at h'
  have c1 : ∀ w, killingContract ℂ g (r (μ * (x + y))) (φ y w) =
      φ y (killingContract ℂ g (r (μ * (x + y))) w) := hcomm _ (Set.mem_insert _ _) y
  have c2 : ∀ w, killingContract ℂ g (r (μ * -y)) (φ y w) =
      φ y (killingContract ℂ g (r (μ * -y)) w) :=
    hcomm _ (by simp) y
  -- the three terms
  have e1 : ⁅c • σ (φ x (killingContract ℂ g (r (μ * x)) η')),
      c • σ (φ (x + y) (killingContract ℂ g (r (μ * (x + y))) ζ'))⁆ =
      (c * c) • σ (φ x ⁅killingContract ℂ g (r (μ * x)) η',
        killingContract ℂ g (r (μ * (x + y))) (φ y ζ')⁆) := by
    rw [smul_lie, lie_smul, smul_smul, hadd, c1, LieEquiv.map_lie (φ x), LieEquiv.map_lie σ]
  have e2 : c • σ (φ x (killingContract ℂ g (r (μ * x))
      (σ.symm ⁅c • σ (φ y (killingContract ℂ g (r (μ * y)) ζ')), η⁆))) =
      (c * c) • σ (φ x (killingContract ℂ g (r (μ * x))
        ⁅φ y (killingContract ℂ g (r (μ * y)) ζ'), η'⁆)) := by
    rw [LieEquiv.map_lie σ.symm, ← hη',
      show σ.symm (c • σ (φ y (killingContract ℂ g (r (μ * y)) ζ'))) =
        c • φ y (killingContract ℂ g (r (μ * y)) ζ') by
          rw [← hs, LieEquiv.symm_apply_apply],
      smul_lie, hk, hp, hs, smul_smul]
  have e3 : c • σ (φ (x + y) (killingContract ℂ g (r (μ * (x + y)))
      (σ.symm ⁅c • σ (φ (-y) (killingContract ℂ g (r (μ * -y)) η')), ζ⁆))) =
      (c * c) • σ (φ x (killingContract ℂ g (r (μ * (x + y)))
        ⁅killingContract ℂ g (r (μ * -y)) η', φ y ζ'⁆)) := by
    rw [LieEquiv.map_lie σ.symm, ← hζ',
      show σ.symm (c • σ (φ (-y) (killingContract ℂ g (r (μ * -y)) η'))) =
        c • φ (-y) (killingContract ℂ g (r (μ * -y)) η') by
          rw [← hs, LieEquiv.symm_apply_apply],
      smul_lie, hk, hp, hs, smul_smul, hadd, ← c1, LieEquiv.map_lie (φ y), ← hadd y,
      add_neg_cancel, hφ0]
  rw [e1, e2, e3]
  have e4 : killingContract ℂ g (r (μ * y)) (φ y ζ') = φ y (killingContract ℂ g (r (μ * y)) ζ') →
      (c * c) • σ (φ x (killingContract ℂ g (r (μ * x))
        ⁅φ y (killingContract ℂ g (r (μ * y)) ζ'), η'⁆)) =
      (c * c) • σ (φ x (killingContract ℂ g (r (μ * x))
        ⁅killingContract ℂ g (r (μ * y)) (φ y ζ'), η'⁆)) := fun e => by rw [e]
  rw [e4 (hcomm _ (by simp) y ζ')]
  exact h'

end LieAlgebra
