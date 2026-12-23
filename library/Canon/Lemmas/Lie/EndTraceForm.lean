import Canon.Lemmas.LinearAlgebra.OrthonormalBasisForm
import Mathlib.Algebra.Lie.TraceForm

/-!
# The trace form of the Lie algebra of all endomorphisms

The trace form of the endomorphisms of a finite-dimensional vector space is the trace of the
product.  It is non-degenerate, and the tensor of an orthonormal basis exchanges two vectors.

## Main statements

* `LieModule.exists_orthonormal_basis_end`: there is an orthonormal basis.
* `LieModule.sum_apply_apply_of_orthonormal`: the tensor of an orthonormal basis exchanges the
  arguments of a bilinear map.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieModule

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The trace form of the endomorphisms is the trace of the product. -/
theorem traceForm_end_apply (f g : Module.End k V) :
    traceForm k (Module.End k V) V f g = LinearMap.trace k V (f * g) := rfl

variable [FiniteDimensional k V]

/-- The trace form with an endomorphism of rank at most one. -/
theorem traceForm_end_smulRight (f : Module.End k V) (φ : V →ₗ[k] k) (v : V) :
    traceForm k (Module.End k V) V (φ.smulRight v) f = φ (f v) := by
  rw [traceForm_end_apply, show φ.smulRight v * f = (φ ∘ₗ f).smulRight v from rfl,
    LinearMap.trace_smulRight]
  rfl

variable (k V) in
/-- The trace form of the endomorphisms is non-degenerate. -/
theorem traceForm_end_nondegenerate : (traceForm k (Module.End k V) V).Nondegenerate := by
  have hs := traceForm_isSymm k (Module.End k V) V
  refine hs.isRefl.nondegenerate_iff_separatingLeft.mpr fun f hf => LinearMap.ext fun v =>
    (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  rw [← traceForm_end_smulRight, ← traceForm_comm]
  exact hf _

/-- Over an algebraically closed field of characteristic other than two the endomorphisms have an
orthonormal basis for the trace form. -/
theorem exists_orthonormal_basis_end (k : Type*) [Field k] [IsAlgClosed k] [Invertible (2 : k)]
    (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    ∃ b : Module.Basis (Fin (Module.finrank k (Module.End k V))) k (Module.End k V),
      ∀ i j, traceForm k (Module.End k V) V (b i) (b j) = if i = j then 1 else 0 :=
  LinearMap.BilinForm.exists_orthonormal_basis (traceForm_end_nondegenerate k V)
    (traceForm_isSymm k (Module.End k V) V)

variable {N : ℕ} {b : Module.Basis (Fin N) k (Module.End k V)}
  (hb : ∀ i j, traceForm k (Module.End k V) V (b i) (b j) = if i = j then 1 else 0)

include hb

/-- For an orthonormal basis `b` of the endomorphisms the sum of `φ (b a v) • b a w` is
`φ w • v`. -/
theorem sum_smul_of_orthonormal (φ : V →ₗ[k] k) (v w : V) :
    ∑ a, φ (b a v) • b a w = φ w • v := by
  have hr : ∀ E a, b.repr E a = traceForm k (Module.End k V) V E (b a) := fun E a => by
    have h := congrArg (fun F => traceForm k (Module.End k V) V F (b a)) (b.sum_repr E)
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h
  have h := congrArg (fun E : Module.End k V => E w) (b.sum_repr (φ.smulRight v))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by rw [hr, traceForm_end_smulRight]

/-- **The tensor of an orthonormal basis** of the endomorphisms exchanges the arguments of a
bilinear map. -/
theorem sum_apply_apply_of_orthonormal {M : Type*} [AddCommGroup M] [Module k M]
    (F : V →ₗ[k] V →ₗ[k] M) (v w : V) : ∑ a, F (b a v) (b a w) = F w v := by
  set e := Module.finBasis k V
  have key : ∀ u u', F u u' = ∑ i, F (e i) (e.coord i u • u') := fun u u' => by
    conv_lhs => rw [← e.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.Basis.coord_apply]
  simp only [key (b _ v)]
  rw [Finset.sum_comm, key w v]
  simp only [← map_sum, sum_smul_of_orthonormal hb]

end LieModule
