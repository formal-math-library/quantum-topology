import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Action
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup

/-!
# Changes of frames for the standard representation of the special linear group

A change of frame by the point of a matrix `N` takes the `j`-th basis vector to the `j`-th
column of `N`; composites multiply the matrices, later change on the left.

## Main results

* `LanglandsTheory.RepresentationAction.frameChange_standard`
* `LanglandsTheory.RepresentationAction.exists_frameChange_comp_ne`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement HopfAlgebra Matrix
open scoped TensorProduct

namespace LanglandsTheory.RepresentationAction

variable (k : Type u) [Field k] (n : ℕ)

/-- The coaction of the standard representation: `eⱼ ↦ ∑ eᵢ ⊗ xᵢⱼ`. -/
def standardCoact : (Fin n → k) →ₗ[k] (Fin n → k) ⊗[k] SpecialLinearFunctions k n :=
  (Pi.basisFun k (Fin n)).constr k fun j =>
    ∑ i, Pi.single i 1 ⊗ₜ SpecialLinearFunctions.entry k n i j

/-- The coaction at a basis vector. -/
theorem standardCoact_single (j : Fin n) : standardCoact k n (Pi.single j 1) =
    ∑ i, Pi.single i 1 ⊗ₜ SpecialLinearFunctions.entry k n i j := by
  rw [standardCoact, ← Pi.basisFun_apply k (Fin n) j, Module.Basis.constr_basis]

/-- The standard representation of `SLₙ`. -/
abbrev standard : PowerRepresentation k (SpecialLinearFunctions k n) 1 where
  carrier := Fin n → k
  coact _ := standardCoact k n
  coassoc _ := (Pi.basisFun k (Fin n)).ext fun j => by
    have h : ∀ i, Coalgebra.comul (R := k) (SpecialLinearFunctions.entry k n i j) =
        ∑ l, SpecialLinearFunctions.entry k n i l ⊗ₜ[k] SpecialLinearFunctions.entry k n l j :=
      fun i => SpecialLinearFunctions.comulAlg_entry k n i j
    simp [standardCoact_single, h, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
  counit _ := (Pi.basisFun k (Fin n)).ext fun j => by
    have h : ∀ i, Coalgebra.counit (R := k) (SpecialLinearFunctions.entry k n i j) =
        (1 : Matrix (Fin n) (Fin n) k) i j :=
      fun i => SpecialLinearFunctions.counitAlg_entry k n i j
    simp [standardCoact_single, h, Matrix.one_apply, apply_ite]
  commute h := absurd (Subsingleton.elim _ _) h

variable {k n}

/-- The point of a matrix of determinant one. -/
def matrixPoint {R : CommAlgCat.{u} k} (N : Matrix (Fin n) (Fin n) R) (hN : N.det = 1) :
    Fin 1 → HopfAlgebra.Points k (SpecialLinearFunctions k n) R :=
  fun _ => Points.ofAlgHom k _ (SpecialLinearFunctions.lift N hN)

/-- The trivial torsor over an algebra. -/
abbrev torsorAt (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] (m : ℕ)
    (R : CommAlgCat.{u} k) : PowerTorsor k H m :=
  ⟨R, PUnit.unit⟩

/-- The change of trivial torsors over one algebra by an element of the group. -/
def changeBy {H : Type u} [CommRing H] [HopfAlgebra k H] {m : ℕ} {R : CommAlgCat.{u} k}
    (g : Fin m → HopfAlgebra.Points k H R) : torsorAt k H m R ⟶ torsorAt k H m R :=
  ⟨𝟙 R, g, rfl⟩

/-- **A change of frame by a matrix takes a basis vector to the column of the matrix.** -/
theorem frameChange_standard {R : CommAlgCat.{u} k} (N : Matrix (Fin n) (Fin n) R) (hN : N.det = 1)
    (j : Fin n) : (standard k n).frameChange (changeBy (matrixPoint N hN)) (Pi.single j 1) =
      ∑ i, N i j ⊗ₜ[k] Pi.single i 1 := by
  change (standard k n).action R (matrixPoint N hN) (1 ⊗ₜ[k] Pi.single j 1) = _
  simp only [PowerRepresentation.action, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  rw [factorAction_tmul, one_smul]
  change pointValue (standard k n) _ (standardCoact k n (Pi.single j 1)) = _
  rw [standardCoact_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (matrixPoint N hN 0).1.ofConv (SpecialLinearFunctions.entry k n i j) ⊗ₜ[k] _ = _
  rw [← SpecialLinearFunctions.lift_entry (k := k) N hN i j]
  rfl

/-- The points of two matrices multiply as the matrices. -/
theorem frameChange_standard_comp {R : CommAlgCat.{u} k} (N N' : Matrix (Fin n) (Fin n) R)
    (hN : N.det = 1) (hN' : N'.det = 1) (j : Fin n) :
    (standard k n).frameChange (changeBy (matrixPoint N hN) ≫ changeBy (matrixPoint N' hN'))
        (Pi.single j 1) = ∑ i, (N' * N) i j ⊗ₜ[k] Pi.single i 1 := by
  refine (frameChange_comp _ _ _).trans ?_
  rw [frameChange_standard, map_sum, map_sum]
  simp only [Matrix.mul_apply, TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrArg (N l j • ·) (frameChange_standard N' hN' l)
  simp only [Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul] at h
  refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun i _ => by rw [mul_comm]))
  change _ = N l j • (standard k n).action R (matrixPoint N' hN') (1 ⊗ₜ[k] Pi.single l 1)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- **The order of composition matters**: two shears of the plane compose differently in the two
orders. -/
theorem exists_frameChange_comp_ne :
    ∃ (m m' : torsorAt k (SpecialLinearFunctions k 2) 1 (CommAlgCat.of k k) ⟶
        torsorAt k (SpecialLinearFunctions k 2) 1 (CommAlgCat.of k k)),
      (standard k 2).frameChange (m ≫ m') (Pi.single 0 1) ≠
        (standard k 2).frameChange (m' ≫ m) (Pi.single 0 1) := by
  let N : Matrix (Fin 2) (Fin 2) (CommAlgCat.of k k) := !![1, 1; 0, 1]
  let N' : Matrix (Fin 2) (Fin 2) (CommAlgCat.of k k) := !![1, 0; 1, 1]
  have hN : N.det = 1 := by simp [N, Matrix.det_fin_two]
  have hN' : N'.det = 1 := by simp [N', Matrix.det_fin_two]
  refine ⟨changeBy (matrixPoint N hN), changeBy (matrixPoint N' hN'), fun h => ?_⟩
  rw [frameChange_standard_comp, frameChange_standard_comp] at h
  have h1 := congrArg (fun t => TensorProduct.lid k (Fin 2 → k) t 0) h
  simp [N, N', Matrix.mul_apply, Fin.sum_univ_two] at h1

end LanglandsTheory.RepresentationAction

end
