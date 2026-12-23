import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Canon.Lemmas.InfinityCat.Limits.PullbackDiagrams
import Canon.Lemmas.Quasicategory.CartesianSquare

/-!
# Reduced excisive functors as diagrams with prescribed pullback squares

A functor to a quasicategory is reduced and excisive when it carries initial objects to terminal
objects and pushout squares to pullback squares.  These are conditions on its values at vertices and
squares, so limits of reduced excisive functors are taken vertex by vertex.

See more: Lurie, *Higher algebra*, Definition 1.4.2.1 and Remark 1.4.2.3.

## Main results

* `InfinityCat.excZero_eq_pullbackDiagrams`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

variable {J X : SSet.{u}} [Quasicategory X]

/-- **Reduced excisive functors**, by the squares that they carry to pullback squares. -/
theorem excZero_eq_pullbackDiagrams :
    excZero J X = pullbackDiagrams {c | IsHomInitial J c}
      ((squareCube ≫ ·) '' {q | IsStronglyCocartesianCube q}) X := by
  change InfinityCat.fullSubcomplex _
    {F | IsNExcisive 1 (homOfVertex F) ∧ MapsInitialToTerminal (homOfVertex F)} = _
  refine congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun F => ?_)
  change (IsNExcisive 1 _ ∧ MapsInitialToTerminal _) ↔ (∀ t ∈ _, _) ∧ ∀ q ∈ _, _
  simp only [Set.forall_mem_image, Set.mem_ofPred_eq, evalAt_app_eq_homOfVertex_app]
  exact ⟨fun h => ⟨h.2, fun q hq => (isCartesianCube_iff_isPullbackSquare (q ≫ homOfVertex F)).1
    (h.1 q hq)⟩, fun h => ⟨fun q hq => (isCartesianCube_iff_isPullbackSquare (q ≫ homOfVertex F)).2
      (h.2 hq), h.1⟩⟩

end InfinityCat
