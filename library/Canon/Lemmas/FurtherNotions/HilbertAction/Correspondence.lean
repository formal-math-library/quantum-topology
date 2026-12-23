/-
The geometric operators on the K-theory of the Hilbert schemes in the basis of the fixed points.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.NestedMaps
import Canon.FurtherNotions.HilbertAction

/-!
# The geometric operators on the classes of the fixed points

## Main results

* `FurtherNotions.HilbertAction.isTautologicalProduct_iff`: the classes of the tautological bundle.
* `FurtherNotions.HilbertAction.isNestedCorrespondence_iff`: the correspondences of the nested Hilbert
  schemes.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Supplements Supplements.HilbertKTheory YoungDiagram

variable {K : Type*} [Field K] {q t : K}

/-- **The classes of the tautological bundle** are sums over the boxes. -/
theorem isTautologicalProduct_iff {k : ℤ} {T : Module.End K (HilbertKTheory q t)} :
    IsTautologicalProduct q t k T ↔ ∀ μ, T (fixedPointClass q t μ) =
      (∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1) ^ k) • fixedPointClass q t μ := by
  simp only [IsTautologicalProduct, adamsClass_top]

variable [CharZero K]

/-- **The correspondence of the nested Hilbert schemes** on the classes of the fixed points. -/
theorem isNestedCorrespondence_iff (hqt : AlgebraicIndependent ℚ ![q, t]) (m : ℤ)
    (P : Module.End K (HilbertKTheory q t)) : IsNestedCorrespondence q t m P ↔
      P ∘ₗ Finsupp.linearCombination K (fixedPointClass q t) =
        Finsupp.linearCombination K (fixedPointClass q t) ∘ₗ nestedOperator q t (-m) := by
  refine ⟨fun h => Finsupp.lhom_ext' fun ν => LinearMap.ext_ring ?_, fun h d => ?_⟩
  · obtain ⟨pull, L, push, hpull, hL, hP⟩ := h ν.card
    have hν := (Finsupp.linearCombination_single K (1 : K) ν).trans
      ((one_smul K _).trans (lof_skyscraper (q := q) (t := t) ⟨ν, mem_ofCard.2 rfl⟩).symm)
    exact (congrArg P hν).trans ((hP _).trans (nestedMaps_apply hqt hpull hL m hν).symm)
  · obtain ⟨pull, L, push, hpull, hL⟩ := exists_nestedMaps hqt d
    refine ⟨pull, L, push, hpull, hL, fun c => ?_⟩
    obtain ⟨v, hv⟩ := exists_linearCombination_eq hqt c
    rw [← hv, ← nestedMaps_apply hqt hpull hL m hv]
    exact LinearMap.congr_fun h v

/-- **The localisation theorem**: the classes of the fixed points are a basis of the K-theory. -/
theorem exists_basis_fixedPointClass (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ b : Module.Basis YoungDiagram K (HilbertKTheory q t), ⇑b = fixedPointClass q t := by
  refine ⟨.mk (linearIndependent_fixedPointClass hqt) fun x _ => ?_, Module.Basis.coe_mk _ _⟩
  rw [← Finsupp.range_linearCombination]
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | of d x => exact exists_linearCombination_eq hqt x

end FurtherNotions.HilbertAction

end
