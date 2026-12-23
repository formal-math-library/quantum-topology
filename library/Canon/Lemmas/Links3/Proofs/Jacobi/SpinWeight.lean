import Canon.Lemmas.Jacobi.SO3Colours.Basic
import Canon.Published3.Jacobi.LieWeight
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The weight system of the cross product on Jacobi diagrams

Three matrices at every component of the skeleton whose commutators are given by the alternating
tensor are a representation of the Lie algebra of vectors with the cross product.  The weight system
that the proofs form from the matrices is the official weight system of this Lie algebra; on
intervals the proofs take the traces of the official matrices.

## Main results

* `Published3.Links.SpinWeight.colouredWeight_eq`: on intervals and circles.
* `Published3.Links.SpinWeight.circleWeight_eq`: on circles.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Cross.lieRing

namespace Published3.Links.SpinWeight

open Jacobi

variable {K : Type*} [CommRing K]

/-- Vectors with the cross product form a Lie algebra. -/
local instance crossLieAlgebra : LieAlgebra K (Fin 3 → K) where
  lie_smul t x y := map_smul (crossProduct x) t y

variable (K) in
/-- The scalar product of vectors. -/
def scalarProduct : LinearMap.BilinForm K (Fin 3 → K) :=
  dotProductBilin K K

/-- The scalar product is invariant. -/
theorem lieInvariant_scalarProduct : (scalarProduct K).lieInvariant (Fin 3 → K) := by
  intro x y z
  change crossProduct x y ⬝ᵥ z = -(y ⬝ᵥ crossProduct x z)
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

variable (K) in
/-- The opposites of the standard vectors. -/
def oppositeBasis : Module.Basis (Fin 3) K (Fin 3 → K) :=
  .ofEquivFun (LinearEquiv.neg K)

/-- The vectors of the basis. -/
theorem oppositeBasis_apply (a : Fin 3) : oppositeBasis K a = -Pi.single a 1 := by
  simp [oppositeBasis]

/-- The basis is orthonormal. -/
theorem scalarProduct_oppositeBasis (a c : Fin 3) :
    scalarProduct K (oppositeBasis K a) (oppositeBasis K c) = if a = c then 1 else 0 := by
  simp [oppositeBasis_apply, scalarProduct, dotProductBilin, Pi.single_apply]

/-- The structure tensor in this basis is the alternating tensor. -/
theorem structureTensor_eq (x y z : Fin 3) :
    -scalarProduct K ⁅oppositeBasis K x, oppositeBasis K y⁆ (oppositeBasis K z) =
      epsilon K x y z := by
  change -(crossProduct (oppositeBasis K x) (oppositeBasis K y) ⬝ᵥ oppositeBasis K z) = _
  rw [oppositeBasis_apply, oppositeBasis_apply, oppositeBasis_apply]
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three, epsilon, epsilonInt]

variable {S : Type} {d : S → ℕ} {X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K}

/-- The matrices at a site as a representation of the Lie algebra. -/
def spinRep (hX : IsSpinFamily X) (s : S) :
    (Fin 3 → K) →ₗ⁅K⁆ Matrix (Fin (d s)) (Fin (d s)) K where
  __ := (oppositeBasis K).constr K (X s)
  map_lie' {x y} := by
    have h : ∀ v : Fin 3 → K, (oppositeBasis K).constr K (X s) v =
        -(v 0 • X s 0 + v 1 • X s 1 + v 2 • X s 2) := fun v => by
      rw [Module.Basis.constr_apply_fintype, Fin.sum_univ_three]
      simp [oppositeBasis]
      abel
    have h01 : ⁅X s 0, X s 1⁆ = -X s 2 := by
      simpa [Ring.lie_def, Fin.sum_univ_three, epsilon, epsilonInt] using (hX s 0 1).symm
    have h12 : ⁅X s 1, X s 2⁆ = -X s 0 := by
      simpa [Ring.lie_def, Fin.sum_univ_three, epsilon, epsilonInt] using (hX s 1 2).symm
    have h20 : ⁅X s 2, X s 0⁆ = -X s 1 := by
      simpa [Ring.lie_def, Fin.sum_univ_three, epsilon, epsilonInt] using (hX s 2 0).symm
    change (oppositeBasis K).constr K (X s) (crossProduct x y) =
      ⁅(oppositeBasis K).constr K (X s) x, (oppositeBasis K).constr K (X s) y⁆
    rw [h, h, h]
    simp only [lie_neg, neg_lie, lie_add, add_lie, smul_lie, lie_smul, lie_self, h01, h12, h20,
      ← lie_skew (X s 1) (X s 0), ← lie_skew (X s 2) (X s 1), ← lie_skew (X s 0) (X s 2)]
    simp [cross_apply]
    module

/-- The matrices of the basis. -/
@[simp]
theorem spinRep_oppositeBasis (hX : IsSpinFamily X) (s : S) (a : Fin 3) :
    spinRep hX s (oppositeBasis K a) = X s a :=
  (oppositeBasis K).constr_basis K (X s) a

variable [Fintype S] [DecidableEq S]

/-- The trace over the intervals of what is read off from the matrices is the product of the traces
over all components. -/
theorem sum_prod_skeletonValue {κ : S → SiteKind} (M : ∀ s, Matrix (Fin (d s)) (Fin (d s)) K) :
    ∑ i, ∏ s, skeletonValue (κ := κ) K i i s (M s) = ∏ s, (M s).trace := by
  have h : ∀ i, ∏ s, skeletonValue (κ := κ) K i i s (M s) =
      (∏ s : {s // κ s = .interval}, M s (i s) (i s)) *
        ∏ s : {s // ¬κ s = .interval}, (M s).trace := fun i => by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun s => κ s = .interval)]
    congr 1
    · exact Finset.prod_congr rfl fun s _ => by rw [skeletonValue, dif_pos s.2]; rfl
    · exact Finset.prod_congr rfl fun s _ => by rw [skeletonValue, dif_neg s.2]; rfl
  simp only [h]
  rw [← Finset.sum_mul, ← Fintype.prod_subtype_mul_prod_subtype (fun s => κ s = .interval)
    fun s => (M s).trace]
  congr 1
  exact (Fintype.prod_sum fun (s : {s // κ s = .interval}) i => M s i i).symm

/-- **The weight system of three matrices at every component** is the official weight system of the
cross product; its values are the traces of the official matrices. -/
theorem colouredWeight_eq (hX : IsSpinFamily X) (κ : S → SiteKind)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (x : TangleSpace K κ) :
    colouredWeight hX κ hκ x = (lieWeight (scalarProduct K) lieInvariant_scalarProduct
      (oppositeBasis K) scalarProduct_oppositeBasis hκ (spinRep hX) x).trace := by
  suffices h : colouredWeight hX κ hκ = Matrix.traceLinearMap _ K K ∘ₗ
      lieWeight (scalarProduct K) lieInvariant_scalarProduct (oppositeBasis K)
        scalarProduct_oppositeBasis hκ (spinRep hX) from LinearMap.congr_fun h x
  refine TangleSpace.hom_ext fun D => ?_
  have hD : ∀ i, lieWeight (scalarProduct K) lieInvariant_scalarProduct (oppositeBasis K)
      scalarProduct_oppositeBasis hκ (spinRep hX) (TangleSpace.of K κ D) i i =
      ∑ c : D.L → Fin 3, D.graph.stateSum (epsilon K) c *
        ∏ s, skeletonValue (κ := κ) (n := fun s => Fin (d s)) K i i s
          (((D.legs s).map c).map (X s)).prod := fun i => by
    rw [lieWeight, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.coe_ofLinearEquiv,
      Matrix.of_apply, LinearMap.pi_apply, LinearMap.pi_apply, TangleSpace.tensorLift_of]
    refine Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·)
      (congrArg (D.graph.stateSum · c) (funext₃ structureTensor_eq)) ?_
    simp only [spinRep_oppositeBasis]
  rw [colouredWeight_of, TangleDiagram.so3Sum, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
    Matrix.trace]
  simp only [Matrix.diag_apply, hD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, sum_prod_skeletonValue]
  rfl

omit [Fintype S] [DecidableEq S] in
/-- **The weight system of three matrices at every circle** is the official weight system of the
cross product: with no interval the official matrix has one entry. -/
theorem circleWeight_eq {p : ℕ} {d : Fin p → ℕ}
    {X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K} (hX : IsSpinFamily X)
    (x : TangleSpace K fun _ : Fin p => SiteKind.circle)
    (i j : ∀ s : {_s : Fin p // SiteKind.circle = SiteKind.interval}, Fin (d s)) :
    circleWeight hX x = lieWeight (scalarProduct K) lieInvariant_scalarProduct (oppositeBasis K)
      scalarProduct_oppositeBasis (fun _ => Or.inr rfl) (spinRep hX) x i j := by
  have : IsEmpty {_s : Fin p // SiteKind.circle = SiteKind.interval} := ⟨fun s => by cases s.2⟩
  rw [circleWeight, colouredWeight_eq, Matrix.trace, Fintype.sum_subsingleton _ i,
    Matrix.diag_apply, Subsingleton.elim j i]

end Published3.Links.SpinWeight
