/-
Local groups of quotients of manifolds by finite groups.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LocalOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.DoublePoint

/-!
# Stabilisers

The local group at a point of a quotient by a finite group is its stabiliser.

## Main results

* `FurtherProofs.Orbifold.IsFiniteQuotient.isDoubleAt`: points with small stabilisers.
* `FurtherProofs.Orbifold.IsFiniteQuotient.hasOrderAt`: the orders of the local groups.
-/

open scoped ContDiff
open Manifold Set

namespace FurtherProofs.Orbifold.IsFiniteQuotient

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [Group G] [Finite G] {N : Type}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  [MeasurableSpace N] [BorelSpace N] [MulAction G N] {X : Type*} [TopologicalSpace X] {p : N → X}
  (h : IsFiniteQuotient I G p)
include h

/-- **Points with small stabilisers** have small local groups. -/
theorem isDoubleAt {y : N} (hy : (MulAction.stabilizer G y : Set G).encard ≤ 2) :
    letI := h.orbifoldSpace
    IsDoubleAt (X := X) I y := by
  have := h.continuousConstSMul
  obtain ⟨W, hW, hyW, -, h2⟩ := exists_isOpen_stabilizer (G := G) y
  refine ⟨W, hW.mem_nhds hyW, fun (u : N) hu => ?_⟩
  refine (encard_le_encard (t := (· • u) '' (MulAction.stabilizer G y : Set G)) ?_).trans
    ((encard_image_le _ _).trans hy)
  rintro z ⟨hz, hzu⟩
  obtain ⟨g, rfl⟩ := h.eq_iff.1 (mem_singleton_iff.1 hzu).symm
  exact ⟨g, h2 g u hu hz, rfl⟩

/-- **The order of the local group** at a point divides that of the stabiliser. -/
theorem hasOrderAt (y : N) :
    letI := h.orbifoldSpace
    HasOrderAt (X := X) I (Nat.card (MulAction.stabilizer G y)) y := by
  have := h.continuousConstSMul
  let _ := h.orbifoldSpace
  have : ContinuousConstSMul (MulAction.stabilizer G y) N := ⟨fun g => continuous_const_smul g.1⟩
  obtain ⟨W, hW, hyW, -, h2⟩ := exists_isOpen_stabilizer (G := G) y
  have h3 (u) (hu : u ∈ W) (z) (hz : z ∈ W) :
      p u = p z ↔ ∃ g : MulAction.stabilizer G y, g • u = z := by
    refine h.eq_iff.trans ⟨?_, fun ⟨g, hg⟩ => ⟨g, hg⟩⟩
    rintro ⟨g, rfl⟩
    exact ⟨⟨g, h2 g u hu hz⟩, rfl⟩
  exact hasOrderAt_card (I := I) (X := X) (f := fun z : N => z) (fun g => g.2) Filter.map_id
    (hW.mem_nhds hyW) (injOn_id W) h3

end FurtherProofs.Orbifold.IsFiniteQuotient
