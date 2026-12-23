/-
Maps that act at each point, on sections over the cylinder up to null sets.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections

/-!
# Pointwise maps on sections up to null sets

A map of sections over the cylinder that acts at each point acts on sections up to null sets, so its
value at a class does not depend on the representative.

## Main result

* `InstantonFloer.Admissible.mapClass_mk`
-/

open Filter InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}

/-- A map of sections that acts at each point can be applied to any representative of a class. -/
theorem mapClass_mk {F : (ℝ → FramePair A) → ℝ → FramePair A}
    (hF : ∀ u v i p, valueAt u i p = valueAt v i p → valueAt (F u) i p = valueAt (F v) i p)
    (u : ℝ → FramePair A) :
    mapClass F (Submodule.Quotient.mk u) = Submodule.Quotient.mk (F u) := by
  refine (Submodule.Quotient.eq _).2 fun i => ?_
  filter_upwards [(Submodule.Quotient.eq (nullPaths A)).1
    (Quotient.out_eq (Submodule.Quotient.mk u : SectionClass A)) i] with p hp
  exact sub_eq_zero.2 (hF _ _ i p (sub_eq_zero.1 hp))

end InstantonFloer.Admissible
