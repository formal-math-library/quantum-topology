/-
Surfaces that underlie e-surfaces.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.ESurface

/-!
# Surfaces that underlie e-surfaces

A compact oriented surface becomes an e-surface when one point of each boundary circle is marked.  A
compact orientable surface has a smooth structure and an orientation, so it underlies an e-surface.

## Main results

* `FurtherNotions.CutComplex.exists_orientation_eq`: with boundary, for a given orientation.
* `FurtherNotions.CutComplex.exists_eSurface`: for a closed surface, charted over the plane.
* `FurtherNotions.CutComplex.exists_eSurface_halfPlane`: for every compact orientable surface, charted
  over the half-plane.
-/

open Set Surface
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

/-- A compact oriented surface becomes an e-surface when a point of each boundary circle is
marked. -/
theorem exists_orientation_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [CompactSpace S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) :
    ∃ X : ESurface I S, X.orientation = o := by
  have h : ∀ C : connectedComponentIn (I.boundary S) '' I.boundary S, ∃ p, p ∈ C.1 := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn hx⟩
  choose f hf using h
  have hf' : ∀ x hx, f ⟨_, x, hx, rfl⟩ ∈ connectedComponentIn (I.boundary S) x := fun x hx =>
    hf ⟨_, x, hx, rfl⟩
  refine ⟨⟨o, hE, ‹_›, ‹_›, range f, ?_, fun x hx => ?_⟩, rfl⟩
  · rintro _ ⟨⟨_, x, hx, rfl⟩, rfl⟩
    exact connectedComponentIn_subset _ _ (hf' x hx)
  · refine ⟨f ⟨_, x, hx, rfl⟩, ⟨mem_range_self _, hf' x hx⟩, ?_⟩
    rintro _ ⟨⟨⟨_, y, hy, rfl⟩, rfl⟩, hq⟩
    exact congrArg f (Subtype.ext
      ((connectedComponentIn_eq (hf' y hy)).trans (connectedComponentIn_eq hq).symm))

/-- A closed surface underlies an e-surface. -/
theorem exists_eSurface {X : Type*} [TopologicalSpace X] {g : ℕ} (hX : IsOfType X g 0 0) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X),
      Nonempty (ESurface (𝓡 2) X) := by
  have := hX.t2Space
  have := hX.compactSpace
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hX (isOfType_of_homeomorph_standard (.refl _))
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X := e.chartedSpacePullback
  have hm : IsManifold (𝓡 2) ∞ X := e.isManifold_pullback (𝓡 2) ∞
  have : IsManifold (𝓡 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 (standard g) := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := Manifold.IsOrientableB.of_continuous_injective (I := 𝓡 2) (I' := 𝓡 2) e.continuous
    e.injective ⟨standardOrientation g⟩
  obtain ⟨Y, -⟩ := exists_orientation_eq (by simp) o
  exact ⟨cs, hm, ⟨Y⟩⟩

/-- A compact surface, with or without boundary, underlies an e-surface over the half-plane. -/
theorem exists_eSurface_halfPlane {X : Type*} [TopologicalSpace X] {g n : ℕ}
    (hX : IsOfType X g n 0) : ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (_ : IsManifold (𝓡∂ 2) ∞ X), Nonempty (ESurface (𝓡∂ 2) X) := by
  have := hX.t2Space
  have := hX.compactSpace
  obtain ⟨N, W, ⟨e⟩⟩ := hX.exists_bordism
  let cs : ChartedSpace (EuclideanHalfSpace 2) X := e.symm.chartedSpacePullback
  have hm : IsManifold (𝓡∂ 2) ∞ X := e.symm.isManifold_pullback (𝓡∂ 2) ∞
  have : IsManifold (𝓡∂ 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 2) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := Manifold.IsOrientableB.of_continuous_injective (I := 𝓡∂ 2) (I' := 𝓡∂ 2)
    e.symm.continuous e.symm.injective ⟨W.orientation⟩
  obtain ⟨Y, -⟩ := exists_orientation_eq (by simp) o
  exact ⟨cs, hm, ⟨Y⟩⟩

end FurtherNotions.CutComplex
