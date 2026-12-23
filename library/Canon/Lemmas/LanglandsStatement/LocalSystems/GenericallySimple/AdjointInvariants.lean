import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.AdjointDuality
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConstantSections
import Canon.Lemmas.FurtherProofs.BasicBundle.DynkinIndex

/-!
# Invariants of the adjoint representation

Endomorphisms, functionals and forms on the Lie algebra of a connected group that are invariant
under the Lie algebra are so under the group. So they act on the adjoint bundles of torsors.

## Main results

* `HopfAlgebra.sum_repr_smul_adjointCoeff`: endomorphisms.
* `HopfAlgebra.sum_smul_coeff_of_forall_lie`: functionals.
* `HopfAlgebra.isInvariantForm_killingForm_add`: forms.
-/

noncomputable section

open LinearMap.BilinForm Matrix Module TensorProduct
open SatakeTheory.CoarseFunctor.Lambda (IsInvariantForm)

universe u

/-- The matrix of a map of representations intertwines the matrices of coefficients. -/
theorem FDComod.sum_repr_smul_coeff {k A : Type*} [Field k] [CommRing A] [Bialgebra k A] {m n : ℕ}
    {M N : FDComod k A} {f : M →ₗ[k] N} (hf : f ∈ homSubmodule M N) (b : Basis (Fin m) k M)
    (b' : Basis (Fin n) k N) (i : Fin n) (j : Fin m) :
    ∑ l, b'.repr (f (b l)) i • coeff M b l j = ∑ l, b'.repr (f (b j)) l • coeff N b' i l := by
  have h := congrArg (coordTensor b' A i) (LinearMap.congr_fun ((mem_homSubmodule f).1 hf) (b j))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coact_basis M b, ← b'.sum_repr (f (b j))] at h
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, coordTensor_tmul] at h
  exact h.symm

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {n : ℕ}
  (b : Basis (Fin n) k (PointDerivation k H))

/-- Endomorphisms of the adjoint representation of the Lie algebra commute with the group. -/
theorem sum_repr_smul_adjointCoeff {f : PointDerivation k H →ₗ[k] PointDerivation k H}
    (hf : ∀ x y : PointDerivation k H, f ⁅x, y⁆ = ⁅x, f y⁆) (l j : Fin n) :
    ∑ i, b.repr (f (b i)) j • adjointCoeff b l i =
      ∑ i, b.repr (f (b l)) i • adjointCoeff b i j := by
  have h : f ∈ FDComod.homSubmodule (adjointComodule k H) (adjointComodule k H) :=
    FDComod.mem_homSubmodule_of_forall_lieAction fun ξ v ↦
      (congrArg f (lieAction_adjointComodule ξ v)).trans
        ((hf ξ v).trans (lieAction_adjointComodule ξ (f v)).symm)
  have h1 := congrArg (antipode k) (FDComod.sum_repr_smul_coeff h b b j l)
  simp only [map_sum, map_smul] at h1
  exact h1

/-- A functional on the Lie algebra that kills the brackets is fixed by the group. -/
theorem sum_smul_coeff_of_forall_lie {χ : Dual k (PointDerivation k H)}
    (hχ : ∀ x y : PointDerivation k H, χ ⁅x, y⁆ = 0) (j : Fin n) :
    ∑ i, χ (b i) • FDComod.coeff (adjointComodule k H) b i j = algebraMap k H (χ (b j)) := by
  have h : (χ : adjointComodule k H →ₗ[k] FDComod.trivialRep (k := k) H k) ∈
      FDComod.homSubmodule (adjointComodule k H) (FDComod.trivialRep (k := k) H k) :=
    FDComod.mem_homSubmodule_of_forall_lieAction fun ξ v ↦
      (congrArg χ (lieAction_adjointComodule ξ v)).trans ((hχ ξ v).trans
        (FDComod.lieAction_trivialRep ξ (χ v)).symm)
  refine Eq.trans ?_ (Algebra.algebraMap_eq_smul_one _).symm
  exact ((congrArg (TensorProduct.lid k H)
    (LinearMap.congr_fun ((FDComod.mem_homSubmodule _).1 h) (b j))).trans
      ((congrArg (fun t ↦ TensorProduct.lid k H (χ.rTensor H t))
        (FDComod.coact_basis (adjointComodule k H) b j)).trans
          ((congrArg (TensorProduct.lid k H) (map_sum (χ.rTensor H) _ _)).trans
            (map_sum (TensorProduct.lid k H) _ _)))).symm

/-- The Killing form with products of functionals that kill the brackets is fixed by the group. -/
theorem isInvariantForm_killingForm_add {κ : Type*} [Fintype κ]
    {χ : κ → Dual k (PointDerivation k H)}
    (hχ : ∀ l (x y : PointDerivation k H), χ l ⁅x, y⁆ = 0) :
    IsInvariantForm (adjointCoeff b) fun I : Fin 2 → Fin n ↦ toMatrix b
      (killingForm k (PointDerivation k H) + ∑ l, linMulLin (χ l) (χ l)) (I 0) (I 1) := by
  let D := Matrix.of (FDComod.coeff (adjointComodule k H) b)
  let f := (algebraMap k H).mapMatrix (m := Fin n)
  have h₁ : D.transpose * f (toMatrix b (killingForm k (PointDerivation k H))) * D =
      f (toMatrix b (killingForm k (PointDerivation k H))) :=
    SatakeTheory.transpose_coeff_mul_toMatrix_mul_coeff (M := adjointComodule k H) b
      (killingForm k (PointDerivation k H)) fun g x y ↦ by
        rw [← traceForm_adjointComodule]
        exact (congrArg₂ (fun x y ↦ (adjointComodule k H).traceForm x y)
          (convAction_adjointComodule_point g x) (convAction_adjointComodule_point g y)).trans
            (traceForm_lieAdjointRepresentation (adjointComodule k H) (WithConv.toConv g) x y)
  have h₂ (l) : D.transpose * f (toMatrix b (linMulLin (χ l) (χ l))) * D =
      f (toMatrix b (linMulLin (χ l) (χ l))) := by
    let v (i : Fin n) := algebraMap k H (χ l (b i))
    have h : f (toMatrix b (linMulLin (χ l) (χ l))) = vecMulVec v v := by
      ext i j
      simp [f, v, vecMulVec_apply]
    have h1 : v ᵥ* D = v := funext fun j ↦ by
      refine Eq.trans ?_ (sum_smul_coeff_of_forall_lie b (hχ l) j)
      rw [vecMul, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ (Algebra.smul_def (χ l (b i)) (D i j)).symm
    rw [h, mul_vecMulVec, vecMulVec_mul, mulVec_transpose, h1]
  refine AffineTorsor.isInvariantForm_antipode
    (FDComod.isComatrix_coeff (adjointComodule k H) b) ?_
  change D.transpose * f (toMatrix b _) * D = f (toMatrix b _)
  simp only [map_add, map_sum, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, h₂]
  rw [h₁]

end HopfAlgebra

/-- Matrices that commute with the coefficients act on the sections of an associated bundle. -/
theorem HopfAlgebra.AffineTorsor.sum_smul_mem_rows {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] {n : ℕ} {c : Fin n → Fin n → H}
    (P : AffineTorsor k H B) {M : Fin n → Fin n → k}
    (hM : ∀ l j, ∑ i, M j i • c l i = ∑ i, M i l • c i j) {v : Fin n → P} (hv : v ∈ P.rows c) :
    (fun j ↦ ∑ i, M j i • v i) ∈ P.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have hv' := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv
  simp only [map_sum, map_smul, hv', Finset.smul_sum, sum_tmul, smul_tmul]
  simp only [← tmul_smul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ Finset.sum_comm
  simp only [← tmul_sum, hM]
