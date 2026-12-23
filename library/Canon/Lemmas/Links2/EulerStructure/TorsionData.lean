/-
The data for the torsion of an Euler structure, and an example on the circle.
-/
import Canon.Lemmas.EulerStructure.CircleValue
import Canon.Lemmas.EulerStructure.TorsionUnique

/-!
# Data for the torsion of an Euler structure

## Main results

* `Published2.EulerStructure.forall_isEmpty_cell_iff`: two ways to say that all cells have dimension
  at most `d`.
* `Published2.EulerStructure.exists_circle_torsion`: a homology orientation of the circle, and a
  ring homomorphism for which the torsion of the family of the vertex `0` and the edge `[0, 1]` of
  the line is `-1`. For the opposite orientation the torsion is `1`.
-/

open AlgebraicTopology Topology Topology.CWComplex UnitAddCircle

namespace Published2.EulerStructure

/-- All cells have dimension at most `d`: there are no cells of a greater dimension, and an
enumeration of the cells is empty in these dimensions. -/
theorem forall_isEmpty_cell_iff {X : Type*} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    {N : ℕ → ℕ} (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n) {d : ℕ} :
    (∀ n, d < n → IsEmpty (cell (Set.univ : Set X) n)) ↔ ∀ n, N n ≠ 0 → n ∈ Finset.Iic d := by
  refine forall_congr' fun n => ?_
  rw [← (ord n).isEmpty_congr, ← not_nonempty_iff, ← Fin.pos_iff_nonempty, Finset.mem_Iic]
  omega

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex
  UnitAddCircle.homologyAddAction

/-- There is a ring homomorphism from the group ring of `H₁(S¹)` to the rational numbers that sends
the generator to `2`. -/
theorem exists_ringHom_generator :
    ∃ φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* ℚ,
      φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) = 2 := by
  let ψ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) →* ℚ :=
    (Units.coeHom ℚ).comp ((zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).comp
      (AddMonoidHom.toMultiplicative homologyOneEquiv.toAddEquiv.toAddMonoidHom))
  refine ⟨(MonoidAlgebra.lift ℤ ℚ _ ψ).toRingHom, ?_⟩
  change MonoidAlgebra.lift ℤ ℚ _ ψ (MonoidAlgebra.of ℤ _ _) = 2
  rw [MonoidAlgebra.lift_of]
  change ((Units.mk0 (2 : ℚ) two_ne_zero ^ (homologyOneEquiv (homologyOneEquiv.symm 1) : ℤ) : ℚˣ) :
    ℚ) = 2
  rw [LinearEquiv.apply_symm_apply, zpow_one, Units.val_mk0]

/-- A ring homomorphism, a homology orientation and an Euler structure of the circle, that of the
family of the vertex `0` and the edge `[0, 1]` of the line, with the torsion `-1`. -/
theorem exists_circle_torsion :
    ∃ (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* ℚ)
      (ω : HomologyOrientation UnitAddCircle) (h : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
        (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
      (e : EulerStructure UnitAddCircle),
      φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) = 2 ∧
      (∀ j, h 0 j = pointClass ℝ (0 : UnitAddCircle)) ∧ (∀ j, h 1 j = fundamentalClass ℝ) ∧
      ω.IsPositive h ∧ IsEulerTorsion.IsFamilyOf (p := coeMap) (fundamentalFamily 0 0) e ∧
      IsEulerTorsion φ e ω (-1) := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_generator
  obtain ⟨h, ω, h0, h1, hω⟩ := UnitAddCircle.exists_isPositive
  obtain ⟨e, he⟩ := IsEulerTorsion.exists_isFamilyOf (p := coeMap) (by
    rw [signedCellSum_eq]
    simp) (fundamentalFamily 0 0)
  refine ⟨φ, ω, h, e, hφ, h0, h1, hω, he, ?_⟩
  rw [UnitAddCircle.isEulerTorsion_iff φ 0 0 he h h0 h1 hω, hφ]
  norm_num

end Published2.EulerStructure
