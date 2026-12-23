/-
Isomorphisms of two bundles over a bifold off a set.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy

/-!
# Isomorphisms of bifold bundles off a set

Two bundles over one bifold may agree off a set `K`, as those before and after a bubble has formed
in `K`.  Rotations of the frames over the points off `K` then carry one to the other.

## Main definition

* `FurtherProofs.Orbifold.Official.IsIsoOff`: the rotations `τ` are an isomorphism off `K`.
-/

open scoped ContDiff
open InstantonWeb
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isRotation_star)

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The rotations `τ` of frames over the points off `K` are an isomorphism of the bundles `P` and
`Q` there.  The frames of the charts which do not meet `K` are the same. -/
structure IsIsoOff (P Q : BifoldBundle A) (K : Set M) (τ : FrameZeroForm A) : Prop where
  /-- The rotations are smooth off `K`. -/
  contDiffOn (i : A.Index) : ContDiffOn ℝ ∞ (τ i) {x ∈ A.domain i | A.chart i x ∉ K}
  /-- They are rotations off `K`. -/
  isRotation (i : A.Index) : ∀ x ∈ A.domain i, A.chart i x ∉ K → IsRotation (τ i x)
  /-- They carry the changes of frames of `P` to those of `Q`. -/
  transition_mul (i j x y) : A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y → A.chart i x ∉ K →
      Q.transition i j x y * τ i x = τ j y * P.transition i j x y
  /-- They do not turn the frames of a chart which does not meet `K`. -/
  eq_one (i : A.Index) : Disjoint (A.chart i '' A.domain i) K → τ i = 1

variable {P Q : BifoldBundle A} {K : Set M} {τ : FrameZeroForm A}

/-- The inverse rotations are the inverse isomorphism. -/
theorem IsIsoOff.symm (h : IsIsoOff P Q K τ) : IsIsoOff Q P K fun i x => star (τ i x) where
  contDiffOn i := (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (h.contDiffOn i)
  isRotation i x hx hxK := isRotation_star (h.isRotation i x hx hxK)
  transition_mul i j x y hx hy hxy hK := by
    have h1 := (h.isRotation j y hy.1 (hxy ▸ hK)).1
    have h2 := mul_star_of_isRotation (h.isRotation i x hx.1 hK)
    calc P.transition i j x y * star (τ i x)
        = star (τ j y) * (τ j y * P.transition i j x y) * star (τ i x) := by
          rw [← mul_assoc, h1, one_mul]
      _ = star (τ j y) * Q.transition i j x y := by
          rw [← h.transition_mul i j x y hx hy hxy hK, mul_assoc, mul_assoc, h2, mul_one]
  eq_one i hi := by
    ext1 x
    simp [h.eq_one i hi]

end FurtherProofs.Orbifold.Official
