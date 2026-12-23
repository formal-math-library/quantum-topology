import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Topology.Sets.Closeds

/-!
# Smooth functions of closed and open sets

## Main definitions

* `FurtherTheory.clopenFunction I P`: the smooth function that is one on `P` and zero elsewhere.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The smooth function that is one on a closed and open set and zero elsewhere. -/
def clopenFunction (P : Clopens X) : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ :=
  ⟨indicator P 1, fun x => by
    by_cases h : x ∈ P
    · exact (contMDiffAt_const (c := 1)).congr_of_eventuallyEq (mem_of_superset
        (P.isClopen.2.mem_nhds h) fun y hy => indicator_of_mem hy 1)
    · exact (contMDiffAt_const (c := 0)).congr_of_eventuallyEq (mem_of_superset
        (P.isClopen.1.isOpen_compl.mem_nhds h) fun y hy => indicator_of_notMem hy 1)⟩

variable {I}

theorem clopenFunction_eq_one {P : Clopens X} {x : X} : clopenFunction I P x = 1 ↔ x ∈ P :=
  indicator_eq_one_iff_mem ℝ

theorem clopenFunction_mul_self (P : Clopens X) :
    clopenFunction I P * clopenFunction I P = clopenFunction I P :=
  ContMDiffMap.ext fun x => (congrFun (indicator_mul (P : Set X) 1 1) x).symm.trans
    (congrArg (fun f : X → ℝ => indicator P f x) (one_mul 1))

end FurtherTheory
