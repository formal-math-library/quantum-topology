/-
Matrix coefficients of finite-dimensional representations of a Hopf algebra, and the Hopf
algebra that they span.
-/
import Canon.Lemmas.Hopf.DualSubalgebra
import Canon.Lemmas.Hopf.Representation
import Canon.Hopf.FDRep.Dual
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Matrix coefficients of finite-dimensional representations

Let `A` be an algebra over a field `k`.  The *matrix coefficient* of a finite-dimensional
representation `M` of `A` at a vector `v` and a linear functional `φ` on `M` is the linear
functional `x ↦ φ (x • v)` on `A` (`Hopf.FDRep.coeff`).

Let `A` be a Hopf algebra.  In the convolution algebra of the linear functionals on `A`,

* the product of two matrix coefficients is a matrix coefficient of the tensor product of the
  representations (`Hopf.FDRep.toConv_coeff_mul_toConv_coeff`),
* the unit is a matrix coefficient of the trivial representation
  (`Hopf.FDRep.one_eq_toConv_coeff`),
* a matrix coefficient composed with the antipode is the matrix coefficient of the dual
  representation at the functional and the evaluation at the vector, and
* the value of a matrix coefficient at a product is a sum of products of matrix coefficients of
  the same representation (`Hopf.FDRep.coeff_mul_eq_sum`).

Hence, for a class `P` of representations that contains the trivial representation and is closed
under tensor products, the matrix coefficients of the representations in `P` span a subalgebra
(`Hopf.FDRep.coeffSubalgebra P`), and if `P` is closed under duals, this subalgebra is closed
under the transposes of the multiplication and of the antipode
(`Hopf.FDRep.isClosed_coeffSubalgebra`), so that it is a Hopf algebra.
-/

open scoped TensorProduct

open WithConv CategoryTheory MonoidalCategory

noncomputable section

namespace Hopf

namespace FDRep

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A]

section Algebra

variable [Algebra k A]

/-- The matrix coefficient of a finite-dimensional representation `M` of an algebra at a vector
`v` and a linear functional `φ` on the space of `M`: the linear functional `x ↦ φ (x • v)` on
the algebra. -/
def coeff (M : FDRep k A) (v : M.V) (φ : Module.Dual k M.V) : Module.Dual k A :=
  φ ∘ₗ M.ρ.toLinearMap.flip v

/-- The matrix coefficient at `v` and `φ` sends `x` to `φ (x • v)`. -/
theorem coeff_apply (M : FDRep k A) (v : M.V) (φ : Module.Dual k M.V) (x : A) :
    M.coeff v φ x = φ (M.ρ x v) := rfl

/-- The value of a matrix coefficient at a product, in a basis `b` of the representation:
`φ (x y v) = ∑ φ (x bᵢ) * bᵢ* (y v)`. -/
theorem coeff_mul_eq_sum (M : FDRep k A) (v : M.V) (φ : Module.Dual k M.V) (x y : A) :
    M.coeff v φ (x * y) =
      ∑ i, M.coeff (Module.finBasis k M.V i) φ x *
        M.coeff v ((Module.finBasis k M.V).coord i) y := by
  rw [coeff_apply, map_mul, Module.End.mul_apply]
  conv_lhs => rw [← (Module.finBasis k M.V).sum_repr (M.ρ y v)]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

end Algebra

variable [HopfAlgebra k A]

/-- The product of two matrix coefficients in the convolution algebra is a matrix coefficient of
the tensor product of the representations: the one at `v ⊗ w` and `φ ⊗ ψ`. -/
theorem toConv_coeff_mul_toConv_coeff (M N : FDRep k A) (v : M.V) (φ : Module.Dual k M.V)
    (w : N.V) (ψ : Module.Dual k N.V) :
    (toConv (M.coeff v φ) * toConv (N.coeff w ψ) : WithConv (A →ₗ[k] k)) =
      toConv ((M ⊗ N).coeff (v ⊗ₜ[k] w) (TensorProduct.dualDistrib k M.V N.V (φ ⊗ₜ[k] ψ))) := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  have key : ∀ X : A ⊗[k] A,
      LinearMap.mul' k k (TensorProduct.map (M.coeff v φ) (N.coeff w ψ) X) =
        TensorProduct.dualDistrib k M.V N.V (φ ⊗ₜ[k] ψ)
          (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (Algebra.TensorProduct.map M.ρ N.ρ X) (v ⊗ₜ[k] w)) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a b =>
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        TensorProduct.dualDistrib_apply]
      rfl
  exact key (Coalgebra.comul x)

/-- The unit of the convolution algebra, the counit, is a matrix coefficient of the trivial
representation. -/
theorem one_eq_toConv_coeff :
    (1 : WithConv (A →ₗ[k] k)) =
      toConv ((𝟙_ (FDRep k A)).coeff (1 : k) (LinearMap.id : k →ₗ[k] k)) := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  show algebraMap k k (Coalgebra.counit x) = Coalgebra.counit (R := k) x * 1
  rw [mul_one]
  rfl

variable (P : ObjectProperty (FDRep k A))

/-- The span, in the convolution algebra of the linear functionals on `A`, of the matrix
coefficients of the finite-dimensional representations with the property `P`. -/
def coeffSpan : Submodule k (WithConv (A →ₗ[k] k)) :=
  Submodule.span k
    {f | ∃ M, P M ∧ ∃ (v : M.V) (φ : Module.Dual k M.V), f = toConv (M.coeff v φ)}

variable {P}

/-- A matrix coefficient of a representation with the property is in the span. -/
theorem toConv_coeff_mem_coeffSpan {M : FDRep k A} (hM : P M) (v : M.V)
    (φ : Module.Dual k M.V) : toConv (M.coeff v φ) ∈ coeffSpan P :=
  Submodule.subset_span ⟨M, hM, v, φ, rfl⟩

/-- The unit of the convolution algebra is in the span of the matrix coefficients, if the
trivial representation has the property. -/
theorem one_mem_coeffSpan [P.ContainsUnit] : (1 : WithConv (A →ₗ[k] k)) ∈ coeffSpan P := by
  rw [one_eq_toConv_coeff]
  exact toConv_coeff_mem_coeffSpan P.prop_unit _ _

/-- The span of the matrix coefficients is closed under the convolution product, if the
property is closed under tensor products. -/
theorem mul_mem_coeffSpan [P.IsMonoidal] {f g : WithConv (A →ₗ[k] k)} (hf : f ∈ coeffSpan P)
    (hg : g ∈ coeffSpan P) : f * g ∈ coeffSpan P := by
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨M, hM, v, φ, rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem b hb =>
      obtain ⟨N, hN, w, ψ, rfl⟩ := hb
      rw [toConv_coeff_mul_toConv_coeff]
      exact toConv_coeff_mem_coeffSpan (ObjectProperty.prop_tensor hM hN) _ _

variable (P) in
/-- The subalgebra of the convolution algebra of the linear functionals on a Hopf algebra that
is spanned by the matrix coefficients of the finite-dimensional representations with a property
`P`, where `P` holds for the trivial representation and for the tensor product of two
representations that have it. -/
def coeffSubalgebra [P.IsMonoidal] : Subalgebra k (WithConv (A →ₗ[k] k)) :=
  (coeffSpan P).toSubalgebra one_mem_coeffSpan fun _ _ => mul_mem_coeffSpan

/-- The span of the matrix coefficients of a class of representations that contains the trivial
representation and is closed under tensor products and duals is closed under the transposes of
the multiplication and of the antipode. -/
theorem isClosed_coeffSubalgebra [P.IsMonoidal] (hdual : ∀ M, P M → P Mᘁ) :
    DualSubalgebra.IsClosed (coeffSubalgebra P) := by
  constructor
  · have h : coeffSpan P ≤ Submodule.comap
        ((LinearMap.mul' k A).dualMap ∘ₗ (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap)
        (LinearMap.range (DualSubalgebra.tensor (coeffSubalgebra P))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨M, hM, v, φ, rfl⟩
      refine ⟨∑ i, (⟨toConv (M.coeff (Module.finBasis k M.V i) φ),
          toConv_coeff_mem_coeffSpan hM _ _⟩ : coeffSubalgebra P) ⊗ₜ[k]
        (⟨toConv (M.coeff v ((Module.finBasis k M.V).coord i)),
          toConv_coeff_mem_coeffSpan hM _ _⟩ : coeffSubalgebra P), ?_⟩
      refine TensorProduct.ext' fun x y => ?_
      rw [map_sum, LinearMap.sum_apply]
      exact (coeff_mul_eq_sum M v φ x y).symm
    exact fun f => h f.2
  · have h : coeffSpan P ≤ Submodule.comap
        ((WithConv.linearEquiv k (A →ₗ[k] k)).symm.toLinearMap ∘ₗ
          (HopfAlgebra.antipode k (A := A)).dualMap ∘ₗ
            (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap) (coeffSpan P) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨M, hM, v, φ, rfl⟩
      exact toConv_coeff_mem_coeffSpan (hdual M hM) φ (Module.Dual.eval k M.V v)
    exact fun f => h f.2

end FDRep

end Hopf
