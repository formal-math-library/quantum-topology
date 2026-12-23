/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.Strand

/-!
# The torus with a marked point

## Main results

* `FurtherTheory.GraphHQFT.exists_upright_torus`: an upright box in the cylinder over the torus.
-/

open Set RibbonGraphB DefectTQFT.SurfaceModel
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The torus contains a square without the base point over which the box is embedded in the
cylinder. -/
theorem exists_upright_torus {X : Type*} [TopologicalSpace X] (x : X) :
    ∃ i : ℝ × ℝ → (torusX x).M, Function.Injective i ∧ (∀ q, i q ∉ (torusX x).basepoints) ∧
      IsThick (torusX x).cylinderCobordism.toCobordism univ (upright (torusX x) i) ∧
        ∀ e, upright (torusX x) i (1 / 2, level e, 0) ∉
          boundaryPoints (torusX x).cylinderCobordism.toCobordism := by
  obtain ⟨a, ha⟩ : ∃ a : (torusX x).M, a ≠ (0 : Manifold.FlatTorus 2) := by
    obtain ⟨i, -, hi, -⟩ := exists_straight_column (torusX x) (0 : Manifold.FlatTorus 2)
      Filter.univ_mem
    by_contra! h
    exact zero_ne_one (congrArg Prod.fst (hi ((h (i (0, 0))).trans (h (i (1, 0))).symm)))
  obtain ⟨i, -, hi, -, hV, hT⟩ := exists_straight_column (torusX x) a (isOpen_ne.mem_nhds ha)
  exact ⟨i, hi, hV, hT, fun e => slice_notMem_boundaryPoints (torusX x) (hV _) _⟩

end FurtherTheory.GraphHQFT
