import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.LegDerivation
import Canon.Lemmas.Hopf.PointTranslation
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Products of matrix coefficients of the adjoint representation

A linear form `l` on the Lie algebra `𝔤` of `G` turns the members of the tensor power `𝔤^{⊗ α}` into
functions on `G^α`: the tensor product of vectors `v a` becomes `g ↦ ∏ a, l (Ad (g a) (v a))`.  The
derivatives along a factor act on the vector of this factor.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.legOperator a x`: the action of `x` on the factor `a`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_tensorFunction`: the functions.
-/

noncomputable section

open HopfAlgebra Module TensorProduct WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- The matrix coefficients of the adjoint representation. -/
theorem exists_adjointCoefficient (l : Module.Dual ℂ G.LieAlg) :
    ∃ c : G.LieAlg →ₗ[ℂ] G.functions,
      (∀ (g : PointGroup G) v, g.ofConv (c v) = l (lieAdjointRepresentation ℂ G.functions g v)) ∧
      ∀ x v, PointDerivation.toForm ℂ G.functions x (c v) = l ⁅x, v⁆ := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
  have h : ∀ (φ : G.functions →ₗ[ℂ] ℂ) v,
      φ (TensorProduct.lid ℂ G.functions (l.rTensor G.functions (Φ v))) =
        l (TensorProduct.rid ℂ _ (φ.lTensor _ (Φ v))) := fun φ v ↦ by
    induction Φ v using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul ξ f => simp [mul_comm]
  refine ⟨(TensorProduct.lid ℂ G.functions).toLinearMap ∘ₗ l.rTensor G.functions ∘ₗ Φ,
    fun g v ↦ ?_, fun x v ↦ ?_⟩
  · exact (h g.ofConv.toLinearMap v).trans (congrArg l (hΦ g.ofConv v))
  · exact (h _ v).trans (congrArg l (hΦ' x v))

variable {α : Type} [DecidableEq α]

/-- The action of the Lie algebra on a factor of its tensor power. -/
def legOperator (a : α) : G.LieAlg →ₗ[ℂ] Module.End ℂ (⨂[ℂ] _ : α, G.LieAlg) :=
  (PiTensorProduct.mapMultilinear ℂ (fun _ : α ↦ G.LieAlg) fun _ ↦ G.LieAlg).toLinearMap
    (fun _ ↦ LinearMap.id) a ∘ₗ (LieAlgebra.ad ℂ G.LieAlg).toLinearMap

/-- The action on a product of vectors. -/
@[simp]
theorem legOperator_tprod (a : α) (x : G.LieAlg) (v : α → G.LieAlg) :
    legOperator a x (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v a ⁅x, v a⁆) := by
  refine (PiTensorProduct.map_tprod _ v).trans (congrArg _ (funext fun b ↦ ?_))
  by_cases h : b = a
  · subst h
    simp
  · simp [h]

variable [Algebra.Smooth ℂ G.functions] [Fintype α]

/-- The functions on `G^α` given by a tensor power of the adjoint representation. -/
theorem exists_tensorFunction (S : Set (Module.Dual ℂ G.LieAlg)) (l : Module.Dual ℂ G.LieAlg) :
    ∃ φ : (⨂[ℂ] _ : α, G.LieAlg) →ₗ[ℂ] regularFunctions S α,
      (∀ v g s, (φ (PiTensorProduct.tprod ℂ v)).1 g s =
        ∏ a, l (lieAdjointRepresentation ℂ G.functions (g a) (v a))) ∧
      ∀ a x t, legDerivation S a x (φ t) = φ (legOperator a x t) := by
  obtain ⟨c, hc, -⟩ := exists_adjointCoefficient l
  let φ : (⨂[ℂ] _ : α, G.LieAlg) →ₗ[ℂ] regularFunctions S α :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ α (regularFunctions S α)).compLinearMap
      fun a ↦ (legInclusion S a).toLinearMap ∘ₗ c)
  have hφ : ∀ v g s, (φ (PiTensorProduct.tprod ℂ v)).1 g s =
      ∏ a, l (lieAdjointRepresentation ℂ G.functions (g a) (v a)) := fun v g s ↦ by
    simp [φ, hc]
  refine ⟨φ, hφ, fun a x t ↦ ?_⟩
  suffices (legDerivation S a x).toLinearMap ∘ₗ φ = φ ∘ₗ legOperator a x from
    LinearMap.congr_fun this t
  refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ Subtype.ext (funext₂ fun g s ↦ ?_))
  let ψ : MultilinearMap ℂ (fun _ : α ↦ G.LieAlg) ℂ :=
    (MultilinearMap.mkPiAlgebra ℂ α ℂ).compLinearMap
      fun b ↦ l ∘ₗ lieAdjointRepresentation ℂ G.functions (g b)
  obtain ⟨c', hc', hx⟩ := exists_adjointCoefficient (ψ.toLinearMap v a)
  have h1 : (φ (legOperator a x (PiTensorProduct.tprod ℂ v))).1 g s =
      ψ (Function.update v a ⁅x, v a⁆) := by
    rw [legOperator_tprod, hφ]
    rfl
  refine Eq.trans (legDerivative_eq (f := c' (v a)) (fun h ↦ ?_) x) ((hx x (v a)).trans h1.symm)
  rw [hc']
  refine (hφ v _ s).trans (Finset.prod_congr rfl fun b _ ↦ ?_)
  by_cases hb : b = a
  · subst hb
    simp
  · simp [hb]

end FurtherTheory.GinzburgKazhdan
