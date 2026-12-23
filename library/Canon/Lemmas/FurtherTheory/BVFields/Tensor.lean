/-
Projected arrays are tensors in the fibres.
-/
import Canon.FieldTheory.BV.Fields
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Arrays and tensor powers of the fibres

At a point of `M^k` the arrays fixed by the projection are the tensor product of the fibres at the
`k` points: a tensor of fibre vectors gives their product array, and this is a linear bijection
onto the fixed arrays.

## Main results

* `FurtherTheory.BV.tensorArray_injective`, `FurtherTheory.BV.range_tensorArray`
-/

open scoped Manifold ContDiff Matrix TensorProduct
open PiTensorProduct BVTheory

noncomputable section

namespace FurtherTheory.BV

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (E : BVTheory.FieldBundle n M) {k : ℕ}

/-- The fibre at a point. -/
def fibre (x : M) : Submodule ℝ (Fin E.size → ℝ) :=
  LinearMap.range (E.proj x).mulVecLin

/-- The product array of one vector in each fibre. -/
def productArray (x : Fin k → M) :
    MultilinearMap ℝ (fun i => fibre E (x i)) ((Fin k → Fin E.size) → ℝ) :=
  MultilinearMap.pi fun α => (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap fun i =>
    LinearMap.proj (α i) ∘ₗ (fibre E (x i)).subtype

/-- The array of a tensor of fibre vectors. -/
def tensorArray (x : Fin k → M) :
    (⨂[ℝ] i, fibre E (x i)) →ₗ[ℝ] ((Fin k → Fin E.size) → ℝ) :=
  PiTensorProduct.lift (productArray E x)

/-- On a pure tensor it is the product of the components. -/
theorem tensorArray_tprod (x : Fin k → M) (v : ∀ i, fibre E (x i)) (α : Fin k → Fin E.size) :
    tensorArray E x (tprod ℝ v) α = ∏ i, (v i : Fin E.size → ℝ) (α i) := by
  simp [tensorArray, productArray]

/-- The column of the projector as a vector of the fibre. -/
def column (x : M) (b : Fin E.size) : fibre E x :=
  ⟨E.proj x *ᵥ Pi.single b 1, Pi.single b 1, rfl⟩

/-- The components in the standard basis determine a vector of the fibre. -/
theorem eq_sum_column (x : M) (v : fibre E x) :
    v = ∑ b, (v : Fin E.size → ℝ) b • column E x b := by
  obtain ⟨v, w, rfl⟩ := v
  refine Subtype.ext ?_
  simp only [Submodule.coe_sum, Submodule.coe_smul, column]
  calc (E.proj x).mulVecLin w = E.proj x *ᵥ E.proj x *ᵥ w := by
        rw [Matrix.mulVec_mulVec, E.proj_mul_proj]; rfl
    _ = ∑ b, (E.proj x *ᵥ w) b • E.proj x *ᵥ Pi.single b 1 := by
        simp only [← Matrix.mulVec_smul]
        rw [← Matrix.mulVec_sum]
        congr 1
        funext a
        simp [Finset.sum_apply, Pi.single_apply]

/-- The tensor of an array. -/
def arrayTensor (x : Fin k → M) :
    ((Fin k → Fin E.size) → ℝ) →ₗ[ℝ] ⨂[ℝ] i, fibre E (x i) :=
  ∑ β : Fin k → Fin E.size,
    (LinearMap.proj β).smulRight (tprod ℝ fun i => column E (x i) (β i))

/-- The tensor of the array of a tensor is the tensor. -/
theorem arrayTensor_tensorArray (x : Fin k → M) (t : ⨂[ℝ] i, fibre E (x i)) :
    arrayTensor E x (tensorArray E x t) = t := by
  have h : arrayTensor E x ∘ₗ tensorArray E x = LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, arrayTensor,
      LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, tensorArray_tprod,
      LinearMap.id_apply]
    conv_rhs => rw [funext fun i => eq_sum_column E (x i) (v i)]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MultilinearMap.map_smul_univ]
  exact LinearMap.congr_fun h t

/-- **A tensor of fibre vectors is determined by its array.** -/
theorem tensorArray_injective (x : Fin k → M) : Function.Injective (tensorArray E x) :=
  Function.LeftInverse.injective (arrayTensor_tensorArray E x)

/-- The array of the tensor of an array is its projection. -/
theorem tensorArray_arrayTensor (x : Fin k → M) (s : Kernel E k) :
    tensorArray E x (arrayTensor E x (s x)) = E.projectKernel s x := by
  funext α
  simp only [arrayTensor, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, tensorArray_tprod, smul_eq_mul,
    FieldBundle.projectKernel]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [column]

/-- **The fixed arrays at a point are exactly the tensors of fibre vectors.** -/
theorem range_tensorArray (x : Fin k → M) (a : (Fin k → Fin E.size) → ℝ) :
    a ∈ LinearMap.range (tensorArray E x) ↔ E.projectKernel (fun _ => a) x = a := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [← tensorArray_arrayTensor, arrayTensor_tensorArray]
  · intro h
    exact ⟨arrayTensor E x a, (tensorArray_arrayTensor E x fun _ => a).trans h⟩

end FurtherTheory.BV
