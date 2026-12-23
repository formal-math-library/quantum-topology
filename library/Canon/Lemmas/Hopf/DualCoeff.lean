/-
Matrix coefficients of the dual modules span the dual of a finite-dimensional Hopf algebra.
-/
import Canon.Hopf.TangleForm
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Norm.Defs

/-!
# Matrix coefficients span the dual of a finite-dimensional Hopf algebra

Let `A` be a finite-dimensional Hopf algebra over a field `k` with bijective antipode `S`.

* `Hopf.apply_eq_sum_leftMulMatrix`: a linear form on `A` is a combination of the matrix entries
  of the regular representation.
* `Hopf.exists_span_dualCoeff_eq_top`: the matrix coefficients `x ↦ ρ (S x) a b` of the dual of
  the regular representation span the dual space of `A`.
* `Hopf.multilinearMap_ext_dualCoeff`: a multilinear form on the dual space of `A` is determined
  by its values on the matrix coefficients of the dual modules.
* `Hopf.sumProdEval`: the multilinear form `φ ↦ ∑ f, ∏ j, φ j (y f j)`.
-/

namespace Hopf

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

omit [Module.Finite k A] in
/-- A linear form on an algebra with a finite basis `b` is a combination of the matrix entries of
the regular representation in that basis: `φ z = ∑ a c, u c * φ (b a) * (ρ z) a c`, where `u` are
the coordinates of `1`. -/
theorem apply_eq_sum_leftMulMatrix {n : ℕ} (b : Module.Basis (Fin n) k A) (φ : A →ₗ[k] k)
    (z : A) :
    φ z = ∑ a, ∑ c, b.repr 1 c * φ (b a) * Algebra.leftMulMatrix b z a c := by
  have h1 : z = ∑ c, b.repr 1 c • (z * b c) := by
    conv_lhs => rw [← mul_one z, ← b.sum_repr 1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_smul_comm _ _ _
  have h2 : ∀ c, φ (z * b c) = ∑ a, Algebra.leftMulMatrix b z a c * φ (b a) := by
    intro c
    conv_lhs => rw [← b.sum_repr (z * b c), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, Algebra.leftMulMatrix_eq_repr_mul]
  conv_lhs => rw [h1, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The matrix coefficients `dualCoeff ρ a b = (ρ (S ·)) a b` of the dual of one matrix
representation, the regular one, span the dual space of a finite-dimensional Hopf algebra with
bijective antipode. -/
theorem exists_span_dualCoeff_eq_top
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := A))) :
    ∃ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k),
      Submodule.span k (Set.range fun ab : Fin n × Fin n => dualCoeff ρ ab.1 ab.2) = ⊤ := by
  classical
  set b := Module.finBasis k A with hb
  refine ⟨Module.finrank k A, Algebra.leftMulMatrix b, ?_⟩
  rw [eq_top_iff]
  rintro ψ -
  set Se : A ≃ₗ[k] A := LinearEquiv.ofBijective (HopfAlgebra.antipode k) hS with hSe
  set φ : A →ₗ[k] k := ψ ∘ₗ Se.symm.toLinearMap with hφ
  have key : ψ = ∑ a, ∑ c, (b.repr 1 c * φ (b a)) • dualCoeff (Algebra.leftMulMatrix b) a c := by
    refine LinearMap.ext fun y => ?_
    have h1 : ψ y = φ (HopfAlgebra.antipode k y) := by
      rw [hφ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact congrArg ψ (Se.symm_apply_apply y).symm
    rw [h1, apply_eq_sum_leftMulMatrix b φ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ => rfl
  rw [key]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, c), rfl⟩)

/-- A multilinear form on the dual space of a finite-dimensional Hopf algebra with bijective
antipode is determined by its values on the matrix coefficients of the dual modules. -/
theorem multilinearMap_ext_dualCoeff {m : ℕ}
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := A)))
    (Ψ Ψ' : MultilinearMap k (fun _ : Fin m => Module.Dual k A) k)
    (h : ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin m → Fin n),
      Ψ (fun j => dualCoeff ρ (a j) (b j)) = Ψ' (fun j => dualCoeff ρ (a j) (b j))) :
    Ψ = Ψ' := by
  obtain ⟨n, ρ, hspan⟩ := exists_span_dualCoeff_eq_top (k := k) (A := A) hS
  -- a basis of the dual space made of matrix coefficients
  obtain ⟨s, hs, hss, hli⟩ := exists_linearIndependent k
    (Set.range fun ab : Fin n × Fin n => dualCoeff ρ ab.1 ab.2)
  have htop : ⊤ ≤ Submodule.span k (Set.range ((↑) : s → Module.Dual k A)) := by
    rw [Subtype.range_coe, hss, hspan]
  refine Module.Basis.ext_multilinear (fun _ : Fin m => Module.Basis.mk hli htop) fun v => ?_
  have hv : ∀ j, ∃ ab : Fin n × Fin n, dualCoeff ρ ab.1 ab.2 = (v j : Module.Dual k A) :=
    fun j => hs (v j).2
  choose ab hab using hv
  have e : (fun j => Module.Basis.mk hli htop (v j)) =
      fun j => dualCoeff ρ (ab j).1 (ab j).2 := by
    funext j
    rw [Module.Basis.mk_apply, hab]
  rw [e]
  exact h n ρ (fun j => (ab j).1) fun j => (ab j).2

omit [Module.Finite k A] in
/-- The multilinear form `φ ↦ ∑ f, ∏ j, φ j (y f j)` on the dual space, for a finite family `y`
of tuples of elements. -/
noncomputable def sumProdEval {m : ℕ} {F : Type*} [Fintype F] (y : F → Fin m → A) :
    MultilinearMap k (fun _ : Fin m => Module.Dual k A) k :=
  ∑ f, (MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap
    fun j => Module.Dual.eval k A (y f j)

omit [Module.Finite k A] in
/-- The value of `sumProdEval y` at a tuple of linear forms. -/
theorem sumProdEval_apply {m : ℕ} {F : Type*} [Fintype F] (y : F → Fin m → A)
    (φ : Fin m → Module.Dual k A) : sumProdEval y φ = ∑ f, ∏ j, φ j (y f j) := by
  rw [sumProdEval, _root_.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  rfl

end Hopf
