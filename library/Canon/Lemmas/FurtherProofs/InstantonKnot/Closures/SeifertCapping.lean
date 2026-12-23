/-
The genus of a capped Seifert surface in a closure of a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappedGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertCappingFibre
import Canon.Sutured.KnotExterior

/-!
# Capped Seifert surfaces of knots

The function dual to a capped Seifert surface of a knot, in a closure of the exterior of the knot,
has a fibre over `1` of genus one more than the Seifert surface.

## Main results

* `InstantonKnot.exists_isCappedFibre_of_isSeifertCapping`: the tube and the arc.
* `InstantonKnot.isOfType_of_isSeifertCapping`: the genus.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} {F : Set Z} {θ : Y → ℂ}

/-- **The genus of a capped Seifert surface** of a knot is one more than the genus of the
surface. -/
theorem isOfType_of_isSeifertCapping [T2Space Y] [T2Space Z] (h : C.IsSeifertCapping K j F θ oZ)
    {g : ℕ} (hg : Surface.IsOfType F g 1 0) : Surface.IsOfType {y | θ y = 1} (g + 1) 0 0 := by
  obtain ⟨T, a, i, k, z, w, ha, -, -, hik, h0, h1⟩ := exists_isCappedFibre_of_isSeifertCapping h
  obtain ⟨-, -, -, -, -, -, hγ, -⟩ := isKnotExterior_of_isSeifertCapping h
  exact ha.isOfType hγ hg hik h0 h1

end FurtherProofs.InstantonKnot
