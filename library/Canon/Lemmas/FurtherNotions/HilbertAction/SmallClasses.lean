/-
The classes of the tangent spaces at the fixed points of at most two points.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FixedPointClasses
import Canon.Lemmas.FurtherNotions.HilbertAction.SmallCovers
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# Classes of small diagrams

## Main results

* `FurtherNotions.HilbertAction.classes_box`: the classes of one box at the origin.
* `FurtherNotions.HilbertAction.classes_row`: those of a second box in the same row.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open SymmetricFunction.SmallDiagrams

variable {K : Type*} [Field K] {q t : K} {ν μ : YoungDiagram}

/-- The classes of one box at the origin. -/
theorem classes_box (hν : ν.cells = {(0, 0)}) :
    exteriorClass q t (homPart (fixedIdeal ⊥) (fixedIdeal ⊥)) = 1 ∧
      exteriorClass q t (homPart (fixedIdeal ν) (fixedIdeal ν)) = (1 - t⁻¹) * (1 - q⁻¹) ∧
      exteriorClass q t (nestedPart (fixedIdeal ⊥) (fixedIdeal ν)) = (1 - q⁻¹) * (1 - t⁻¹) ∧
      ∀ k, adamsClass q t (quotientPart (fixedIdeal ⊥) (fixedIdeal ν)) k = 1 := by
  have hm : ∀ i j, (i, j) ∈ ν ↔ i = 0 ∧ j = 0 := fun i j => by
    rw [← YoungDiagram.mem_cells, hν, Finset.mem_singleton, Prod.mk.injEq]
  have h1 : ν.rowLen 0 = 1 := rowLen_eq fun j => by rw [hm]; omega
  have h2 : ν.colLen 0 = 1 := colLen_eq fun i => by rw [hm]; omega
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · rw [exteriorClass_homPart, tangentClass, YoungDiagram.cells_bot, Finset.prod_empty]
  · rw [exteriorClass_homPart, tangentClass, hν, Finset.prod_singleton]
    simp [h1, h2]
  · rw [exteriorClass_nestedPart (bot_covBy_iff.2 hν), nestedTangentClass, cotangentFactor,
      YoungDiagram.cells_bot, Finset.prod_empty, mul_one]
  · rw [adamsClass_quotientPart, YoungDiagram.cells_bot, Finset.sdiff_empty, hν,
      Finset.sum_singleton]
    simp

/-- The classes of a second box in the same row. -/
theorem classes_row (hν : ν.cells = {(0, 0)}) (hμ : μ.cells = {(0, 0), (0, 1)}) :
    exteriorClass q t (homPart (fixedIdeal μ) (fixedIdeal μ)) =
        (1 - q * t⁻¹) * (1 - q⁻¹ ^ 2) * ((1 - t⁻¹) * (1 - q⁻¹)) ∧
      exteriorClass q t (nestedPart (fixedIdeal ν) (fixedIdeal μ)) =
        (1 - q⁻¹) * (1 - t⁻¹) * ((1 - q * t⁻¹) * (1 - q⁻¹)) ∧
      ∀ k, adamsClass q t (quotientPart (fixedIdeal ν) (fixedIdeal μ)) k = q ^ k := by
  have hm : ∀ i j, (i, j) ∈ ν ↔ i = 0 ∧ j = 0 := fun i j => by
    rw [← YoungDiagram.mem_cells, hν, Finset.mem_singleton, Prod.mk.injEq]
  have hm' : ∀ i j, (i, j) ∈ μ ↔ i = 0 ∧ j < 2 := fun i j => by
    rw [← YoungDiagram.mem_cells, hμ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Prod.mk.injEq]
    omega
  have h1 : ν.rowLen 0 = 1 := rowLen_eq fun j => by rw [hm]; omega
  have h2 : ν.colLen 0 = 1 := colLen_eq fun i => by rw [hm]; omega
  have h3 : μ.rowLen 0 = 2 := rowLen_eq fun j => by rw [hm']; omega
  have h4 : μ.colLen 0 = 1 := colLen_eq fun i => by rw [hm']; omega
  have h5 : μ.colLen 1 = 1 := colLen_eq fun i => by rw [hm']; omega
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [exteriorClass_homPart, tangentClass, hμ, Finset.prod_pair (by decide)]
    simp [h3, h4, h5]
  · rw [exteriorClass_nestedPart ((box_covBy_iff hν).2 (Or.inl hμ)), nestedTangentClass,
      cotangentFactor, hν, Finset.prod_singleton]
    simp [h1, h2, h3, h4]
  · rw [adamsClass_quotientPart, hν, hμ, show ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)) \ {(0, 0)} =
      {(0, 1)} by decide, Finset.sum_singleton]
    simp

end FurtherNotions.HilbertAction

end
