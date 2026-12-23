/-
The operator `∂̄ + ∂̄*` of a cylinder on smooth sections.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SlowSections
import Canon.Lemmas.InstantonFloer.Webs.CylinderSlices

/-!
# The operator `∂̄_B + ∂̄_B*` of a cylinder on smooth sections

For the almost complex structure of a unit vector field the operator `∂̄_B + ∂̄_B*` of the cylinder
is, on smooth sections, the derivative in time plus an operator of the slices.

## Main result

* `InstantonFloer.Admissible.restrictPair_cylinderOperator`: **the operator on smooth sections.**
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.Dolbeault

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {u : FramePairPath A}

/-- A smooth path of pairs is differentiable at the points of the charts. -/
theorem isDifferentiableAt_of_contDiffOn {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i))
    (t : ℝ) : IsDifferentiableAt u i t x := by
  have hn : (univ : Set ℝ) ×ˢ A.domain i ∈ nhds (t, x) :=
    (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ t, hx⟩
  exact ⟨(hu.1.contDiffAt hn).differentiableAt (by simp),
    fun μ => ((hu.2 μ).contDiffAt hn).differentiableAt (by simp)⟩

/-- **The operator `∂̄_B + ∂̄_B*` of the cylinder on smooth sections** is the derivative in time
plus the operator of the slices. -/
theorem restrictPair_cylinderOperator (ξ : UnitField g) {P : BifoldBundle A}
    (hu : u ∈ weightedSections P) (B : ℝ → FrameOneForm A) (t : ℝ) :
    restrictPair (cylinderOperator g ξ.toFun B u t) =
      restrictPair (timeDeriv u t + sliceOperator g ξ.toFun (B t) (u t)) := by
  have h {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) := cylinderOperator_apply hx
    (((ξ.contDiffOn_toFun i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
      (by simp)) (ξ.unit i x hx) (isDifferentiableAt_of_contDiffOn hx (hu.2.1 i) t) B
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · by_cases hx : x ∈ A.domain i
    · simpa [restrictPair, hx, timeDeriv] using (h hx).1
    · simp [restrictPair, hx]
  · by_cases hx : x ∈ A.domain i
    · simpa [restrictPair, hx, timeDeriv] using (h hx).2 μ
    · simp [restrictPair, hx]

end InstantonFloer.Admissible
