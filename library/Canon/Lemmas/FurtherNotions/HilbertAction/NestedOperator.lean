/-
The correspondences of the nested Hilbert schemes of the plane in the basis of the fixed points.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.NestedClasses

/-!
# The operators of the nested Hilbert schemes

## Main definitions and results

* `Supplements.HilbertKTheory.nestedOperator q t m`: the operator with the matrix coefficients of
  the localisation formula.
* `Supplements.HilbertKTheory.pair_sheafClass_eq_sum`: the pairs of classes in the graph of the
  correspondence.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open CategoryTheory FurtherNotions.HilbertAction Site YoungDiagram

variable {K : Type*} [Field K] {q t : K}

/-- The correspondence in the basis of the fixed points. -/
def nestedOperator (q t : K) (m : ℤ) : Module.End K (YoungDiagram →₀ K) :=
  Finsupp.linearCombination K fun ν => ∑ μ ∈ ν.upperCovers, Finsupp.single μ
    ((∑ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
      (tangentClass q t ν / nestedTangentClass q t ν μ))

/-- Its matrix coefficients. -/
theorem nestedOperator_apply (m : ℤ) (ν μ : YoungDiagram) :
    (ν ⋖ μ → nestedOperator q t m (Finsupp.single ν 1) μ =
      (∑ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
        (tangentClass q t ν / nestedTangentClass q t ν μ)) ∧
    (¬ ν ⋖ μ → nestedOperator q t m (Finsupp.single ν 1) μ = 0) := by
  classical
  rw [nestedOperator, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    covBy_iff, ← mem_upperCovers]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem linearCombination_nestedOperator (m : ℤ) (ν : YoungDiagram) :
    Finsupp.linearCombination K (fixedPointClass q t)
      (nestedOperator q t m (Finsupp.single ν 1)) = ∑ μ : ν.upperCovers,
        ((∑ b ∈ μ.1.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
          (tangentClass q t ν / nestedTangentClass q t ν μ.1)) • fixedPointClass q t μ.1 := by
  rw [nestedOperator, Finsupp.linearCombination_single, one_smul, map_sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun μ _ => Finsupp.linearCombination_single _ _ _

/-- The classes of a sheaf on the Hilbert scheme and of the direct image of the product of its
pull-back with a power of the line bundle. -/
theorem pair_sheafClass_eq_sum [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t]) {d k n n' : ℕ}
    {F : Site {d, d + 1} ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F)
    (i : (lineForms d)^[n'] F ≅ (lineForms d)^[n] ((forms d)^[k] (structureSheaf {d, d + 1}))) :
    ((DirectSum.of (fun d => KTheory q t {d}) d
      (sheafClass q t ((forms d)^[k] (structureSheaf {d}))),
      DirectSum.of (fun d => KTheory q t {d}) (d + 1)
        (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F))) :
          HilbertKTheory q t × HilbertKTheory q t) =
    ∑ ν : ofCard d, ((∑ b ∈ ν.1.cells, q ^ b.2 * t ^ b.1) ^ k * (tangentClass q t ν.1)⁻¹) •
      (Finsupp.linearCombination K (fixedPointClass q t) (Finsupp.single ν.1 1),
        Finsupp.linearCombination K (fixedPointClass q t)
          (nestedOperator q t (n - n') (Finsupp.single ν.1 1))) := by
  rw [← DirectSum.lof_eq_of K, ← DirectSum.lof_eq_of K, lof_sheafClass_forms hqt,
    lof_sum_directImage hqt hF i]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Prod.smul_fst, Finsupp.linearCombination_single, one_smul]
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Prod.smul_snd, linearCombination_nestedOperator, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_smul]
    congr 1
    have hν : tangentClass q t ν.1 ≠ 0 := cotangentFactor_ne_zero hqt ν.1 ν.1
    field_simp

end Supplements.HilbertKTheory

end
