/-
Operators which agree on smooth sections with compact support have the same framings and signs.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections

/-!
# Operators which agree on smooth sections

An operator acts on the weighted Sobolev spaces over the cylinder through its values on smooth
sections with compact support.  So operators which agree there have the same framings, relative
signs and signs of transports.

## Main result

* `FurtherProofs.InstantonKnot.Official.extend_congr`: the operators on the Sobolev spaces.
-/

open Set InstantonWeb InstantonFloer.Admissible
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A}

section

variable {D D' : (ℝ → FramePair A) → ℝ → FramePair A} (h : ∀ u ∈ testSections P, D u = D' u)

include h

/-- **The operators on the Sobolev spaces** are those on smooth sections with compact support. -/
theorem extend_congr (ε : ℝ) :
    InstantonFloer.Admissible.extend P ε D = InstantonFloer.Admissible.extend P ε D' := by
  have h1 : IsImage P ε D = IsImage P ε D' := by
    funext u w
    refine propext (exists_congr fun v => exists_congr fun v' => exists_congr fun φ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hφ => ?_)
    rw [funext fun n => h (φ n) (hφ n)]
  unfold InstantonFloer.Admissible.extend
  rw [h1]

variable {b : Border (ℝ → FramePair A) (ℝ → FramePair A)}

theorem isFraming_congr : IsFraming P D b ↔ IsFraming P D' b := by
  simp only [IsFraming, extend_congr h]

theorem isComplexFraming_congr {J : (ℝ → FramePair A) → ℝ → FramePair A} :
    IsComplexFraming P D J b ↔ IsComplexFraming P D' J b := by
  simp only [IsComplexFraming, extend_congr h]

end

theorem isTransportSign_congr {D D' : ℝ → ℝ → (ℝ → FramePair A) → ℝ → FramePair A}
    (h : ∀ T r, ∀ u ∈ testSections P, D T r u = D' T r u)
    {b c : ℝ → Border (ℝ → FramePair A) (ℝ → FramePair A)} {s : ℤ} :
    IsTransportSign P D b c s ↔ IsTransportSign P D' b c s := by
  simp only [IsTransportSign, extend_congr (h _ _)]

end FurtherProofs.InstantonKnot.Official
