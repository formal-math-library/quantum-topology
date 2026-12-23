/-
Automorphisms of a field act on the points and on the Lie algebra of a group over it.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.RepresentationTheory.PolynomialInvariants
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Twisting by automorphisms of the field

Let `G = Spec H` be a group over `k` and `Ω` a field over `k`.  An automorphism of `Ω` over `k`
acts on the points of `G` in `Ω` and on the Lie algebra of `G` over `Ω`, through the values at the
functions of `H`.  The adjoint action, the bracket and the invariant functions are carried along.

## Main definitions

* `CurveTorsor.twist`, `CurveTorsor.twistPoint`, `CurveTorsor.twistLie`: the actions on linear
  forms, points and point derivations.

## Main results

* `CurveTorsor.twistLie_adjoint`, `CurveTorsor.twistLie_lie`: they are compatible.
* `CurveTorsor.twist_mem_polynomialInvariantFunctions`: invariant functions are permuted.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Module

namespace CurveTorsor

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {Ω : Type*} [Field Ω]
  [Algebra k Ω]

/-- A linear form over `Ω` is determined by its values on `H`. -/
theorem form_ext {φ ψ : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω)}
    (h : ∀ a : H, φ.ofConv (1 ⊗ₜ a) = ψ.ofConv (1 ⊗ₜ a)) : φ = ψ :=
  WithConv.ofConv_injective (TensorProduct.AlgebraTensorModule.ext fun c a ↦ by
    rw [← mul_one c, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul, h])

/-- The restriction of a linear form to `H`. -/
def restrict (φ : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω)) : WithConv (H →ₗ[k] Ω) :=
  toConv (φ.ofConv.restrictScalars k ∘ₗ TensorProduct.mk k Ω H 1)

@[simp]
theorem restrict_apply (φ : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω)) (a : H) :
    (restrict φ).ofConv a = φ.ofConv (1 ⊗ₜ a) :=
  rfl

/-- Restriction to `H` preserves the convolution product. -/
theorem restrict_mul (φ ψ : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω)) :
    restrict (φ * ψ) = restrict φ * restrict ψ := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
  rw [restrict_apply, LinearMap.convMul_apply, LinearMap.convMul_apply, comul_tmul]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [tmul_add, map_add, map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y => simp [CommSemiring.comul_apply]

/-- **The action of an automorphism of `Ω` on linear forms.** -/
def twist (σ : Ω ≃ₐ[k] Ω) (φ : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω)) : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω) :=
  toConv (LinearMap.liftBaseChange Ω (σ.toLinearMap ∘ₗ (restrict φ).ofConv))

@[simp]
theorem twist_apply (σ : Ω ≃ₐ[k] Ω) (φ : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω)) (a : H) :
    (twist σ φ).ofConv (1 ⊗ₜ a) = σ (φ.ofConv (1 ⊗ₜ a)) := by
  simp [twist]

/-- The action on linear forms is multiplicative. -/
theorem twist_mul (σ : Ω ≃ₐ[k] Ω) (φ ψ : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω)) :
    twist σ (φ * ψ) = twist σ φ * twist σ ψ := by
  refine form_ext fun a ↦ ?_
  have h (χ : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω)) :
      (restrict (twist σ χ)).ofConv = σ.toLinearMap ∘ₗ (restrict χ).ofConv :=
    LinearMap.ext fun a ↦ twist_apply σ χ a
  rw [twist_apply, ← restrict_apply, ← restrict_apply, restrict_mul, restrict_mul,
    LinearMap.convMul_apply, LinearMap.convMul_apply, h, h]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- **The action of an automorphism of `Ω` on the points.** -/
def twistPoint (σ : Ω ≃ₐ[k] Ω) (g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) :
    WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) :=
  toConv (Algebra.TensorProduct.lift (AlgHom.id Ω Ω) (σ.toAlgHom.comp
    ((g.ofConv.restrictScalars k).comp Algebra.TensorProduct.includeRight))
    fun _ _ ↦ Commute.all _ _)

@[simp]
theorem twistPoint_apply (σ : Ω ≃ₐ[k] Ω) (g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) (a : H) :
    (twistPoint σ g).ofConv (1 ⊗ₜ a) = σ (g.ofConv (1 ⊗ₜ a)) := by
  simp [twistPoint]

/-- A point over `Ω` is determined by its values on `H`. -/
theorem point_ext {g h : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)}
    (H0 : ∀ a : H, g.ofConv (1 ⊗ₜ a) = h.ofConv (1 ⊗ₜ a)) : g = h :=
  WithConv.ofConv_injective (Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    (AlgHom.ext H0))

/-- The linear form of a twisted point. -/
theorem toLinearMap_twistPoint (σ : Ω ≃ₐ[k] Ω) (g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) :
    toConv (twistPoint σ g).ofConv.toLinearMap = twist σ (toConv g.ofConv.toLinearMap) :=
  form_ext fun a ↦ by simp

/-- The action on points is multiplicative. -/
theorem twistPoint_mul (σ : Ω ≃ₐ[k] Ω) (g h : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) :
    twistPoint σ (g * h) = twistPoint σ g * twistPoint σ h := by
  have h1 := toLinearMap_twistPoint σ (g * h)
  have h2 := toConv_toLinearMap_mul g.ofConv h.ofConv
  have h3 := toConv_toLinearMap_mul (twistPoint σ g).ofConv (twistPoint σ h).ofConv
  rw [toConv_ofConv, toConv_ofConv] at h2 h3
  rw [← h2, twist_mul, ← toLinearMap_twistPoint, ← toLinearMap_twistPoint, h3] at h1
  exact point_ext fun a ↦ LinearMap.congr_fun (congrArg ofConv h1) (1 ⊗ₜ a)

/-- The action of `Ω` on points, as a homomorphism. -/
def twistHom (σ : Ω ≃ₐ[k] Ω) : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) →* WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) :=
  MonoidHom.mk' (twistPoint σ) (twistPoint_mul σ)

@[simp]
theorem twistHom_apply (σ : Ω ≃ₐ[k] Ω) (g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) :
    twistHom σ g = twistPoint σ g :=
  rfl

/-- The actions of two automorphisms on points compose. -/
theorem twistPoint_twistPoint (σ τ : Ω ≃ₐ[k] Ω) (g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) :
    twistPoint σ (twistPoint τ g) = twistPoint (σ * τ) g :=
  point_ext fun a ↦ by simp

/-- **The action of an automorphism of `Ω` on the Lie algebra.** -/
def twistLie (σ : Ω ≃ₐ[k] Ω) (ξ : PointDerivation Ω (Ω ⊗[k] H)) :
    PointDerivation Ω (Ω ⊗[k] H) :=
  .mk (twist σ (toConv (PointDerivation.toForm Ω _ ξ))).ofConv fun a b ↦ by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add]; ring
    | tmul c x =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, map_add]; ring
      | tmul d y =>
        have h (c : Ω) (x : H) : c ⊗ₜ[k] x = c • (1 ⊗ₜ[k] x) := by simp [smul_tmul']
        have h1 : (1 : Ω) ⊗ₜ[k] (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) := by simp
        rw [h c, h d, smul_mul_smul_comm, map_smul, map_smul, map_smul, map_smul, map_smul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, twist_apply, twist_apply, twist_apply,
          ofConv_toConv, h1, PointDerivation.toForm_mul]
        simp [counit_tmul, Algebra.smul_def]
        ring

@[simp]
theorem toForm_twistLie (σ : Ω ≃ₐ[k] Ω) (ξ : PointDerivation Ω (Ω ⊗[k] H)) (a : H) :
    PointDerivation.toForm Ω _ (twistLie σ ξ) (1 ⊗ₜ a) =
      σ (PointDerivation.toForm Ω _ ξ (1 ⊗ₜ a)) :=
  twist_apply σ (toConv (PointDerivation.toForm Ω _ ξ)) a

/-- A point derivation over `Ω` is determined by its values on `H`. -/
theorem lie_ext {ξ η : PointDerivation Ω (Ω ⊗[k] H)}
    (h : ∀ a : H, PointDerivation.toForm Ω _ ξ (1 ⊗ₜ a) =
      PointDerivation.toForm Ω _ η (1 ⊗ₜ a)) : ξ = η :=
  PointDerivation.ext fun a ↦ LinearMap.congr_fun (congrArg ofConv
    (form_ext (φ := toConv (PointDerivation.toForm Ω _ ξ))
      (ψ := toConv (PointDerivation.toForm Ω _ η)) h)) a

/-- The action on the Lie algebra is additive. -/
theorem twistLie_add (σ : Ω ≃ₐ[k] Ω) (ξ η : PointDerivation Ω (Ω ⊗[k] H)) :
    twistLie σ (ξ + η) = twistLie σ ξ + twistLie σ η :=
  lie_ext fun a ↦ by simp

/-- The action on the Lie algebra is semilinear. -/
theorem twistLie_smul (σ : Ω ≃ₐ[k] Ω) (c : Ω) (ξ : PointDerivation Ω (Ω ⊗[k] H)) :
    twistLie σ (c • ξ) = σ c • twistLie σ ξ :=
  lie_ext fun a ↦ by simp

/-- The actions of two automorphisms on the Lie algebra compose. -/
theorem twistLie_twistLie (σ τ : Ω ≃ₐ[k] Ω) (ξ : PointDerivation Ω (Ω ⊗[k] H)) :
    twistLie σ (twistLie τ ξ) = twistLie (σ * τ) ξ :=
  lie_ext fun a ↦ by simp

/-- The action on the Lie algebra, on linear forms. -/
theorem toConv_toForm_twistLie (σ : Ω ≃ₐ[k] Ω) (ξ : PointDerivation Ω (Ω ⊗[k] H)) :
    toConv (PointDerivation.toForm Ω _ (twistLie σ ξ)) =
      twist σ (toConv (PointDerivation.toForm Ω _ ξ)) :=
  form_ext fun a ↦ by simp

/-- The action of an automorphism of the field preserves the adjoint action. -/
theorem twistLie_adjoint (σ : Ω ≃ₐ[k] Ω) (g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω))
    (ξ : PointDerivation Ω (Ω ⊗[k] H)) :
    twistLie σ (PointDerivation.adjoint g.ofConv ξ) =
      PointDerivation.adjoint (twistPoint σ g).ofConv (twistLie σ ξ) := by
  have h1 : twist σ (toConv (pointInv g.ofConv).toLinearMap) =
      toConv (pointInv (twistPoint σ g).ofConv).toLinearMap :=
    (toLinearMap_twistPoint σ g⁻¹).symm.trans
      (congrArg (fun u ↦ toConv u.ofConv.toLinearMap) (map_inv (twistHom σ) g))
  have h : toConv (PointDerivation.toForm Ω _ (twistLie σ (PointDerivation.adjoint g.ofConv ξ))) =
      toConv (PointDerivation.toForm Ω _
        (PointDerivation.adjoint (twistPoint σ g).ofConv (twistLie σ ξ))) := by
    rw [toConv_toForm_twistLie, PointDerivation.toConv_toForm_adjoint,
      PointDerivation.toConv_toForm_adjoint, twist_mul, twist_mul, toConv_toForm_twistLie,
      toLinearMap_twistPoint, h1]
  exact PointDerivation.ext fun a ↦ LinearMap.congr_fun (congrArg ofConv h) a

/-- The action of an automorphism of the field preserves the bracket. -/
theorem twistLie_lie (σ : Ω ≃ₐ[k] Ω) (ξ η : PointDerivation Ω (Ω ⊗[k] H)) :
    twistLie σ ⁅ξ, η⁆ = ⁅twistLie σ ξ, twistLie σ η⁆ := by
  refine lie_ext fun a ↦ ?_
  rw [toForm_twistLie, PointDerivation.toForm_lie, PointDerivation.toForm_lie, map_sub,
    toConv_toForm_twistLie, toConv_toForm_twistLie, ← twist_mul, ← twist_mul]
  exact congrArg₂ _ (twist_apply σ _ a).symm (twist_apply σ _ a).symm

/-- **The action of an automorphism of the field permutes the invariant functions.** -/
theorem twist_mem_polynomialInvariantFunctions (σ : Ω ≃ₐ[k] Ω)
    {F : PointDerivation Ω (Ω ⊗[k] H) → Ω}
    (hF : F ∈ (lieAdjointRepresentation Ω (Ω ⊗[k] H)).polynomialInvariantFunctions) :
    (fun ξ ↦ σ.symm (F (twistLie σ ξ))) ∈
      (lieAdjointRepresentation Ω (Ω ⊗[k] H)).polynomialInvariantFunctions := by
  refine ⟨?_, fun g ξ ↦ ?_⟩
  · have h1 : F ∈ polynomialFunctions Ω (PointDerivation Ω (Ω ⊗[k] H)) := hF.1
    clear hF
    induction h1 using Algebra.adjoin_induction with
    | mem F hF =>
      obtain ⟨l, rfl⟩ := hF
      refine Algebra.subset_adjoin ⟨
        { toFun := fun ξ ↦ σ.symm (l (twistLie σ ξ))
          map_add' := fun ξ η ↦ by rw [twistLie_add, map_add, map_add]
          map_smul' := fun c ξ ↦ by
            rw [twistLie_smul, map_smul, smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply]
            rfl }, rfl⟩
    | algebraMap c => exact algebraMap_mem _ (σ.symm c)
    | add F G _ _ hF hG =>
      simp only [Pi.add_apply, map_add]
      exact add_mem hF hG
    | mul F G _ _ hF hG =>
      simp only [Pi.mul_apply, map_mul]
      exact mul_mem hF hG
  · beta_reduce
    rw [lieAdjointRepresentation_apply, twistLie_adjoint]
    exact congrArg _ (hF.2 (twistPoint σ g) (twistLie σ ξ))

end CurveTorsor
