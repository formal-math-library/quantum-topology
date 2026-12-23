/-
The two official images of a ribbon graph agree.
-/
import Canon.Published2.GraphsIn.Map
import Canon.Published2.RibbonSkein.GraphImage

/-!
# The image of a ribbon graph under an embedding of the whole manifold

## Main results

* `Published2.GraphsIn.map_eq_graphImage`: for an embedding of the whole manifold, the image of a
  ribbon graph under a map that embeds a neighbourhood of it is its image under the embedding.
-/

namespace Published2.GraphsIn

open CategoryTheory Set Function RibbonGraphB
open scoped ContDiff Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- An embedding of the whole manifold embeds a neighbourhood of every set. -/
theorem embedsNear_of_contMDiff {φ : M → M'} (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ)
    (ho : o.Preserves o' φ) (K : Set M) : EmbedsNear o o' φ K :=
  ⟨univ, isOpen_univ, subset_univ K, hφ.contMDiffOn, hinj.injOn, fun p _ => ho p⟩

/-- For an embedding of the whole manifold, `Published2.GraphsIn.map` is
`Published2.RibbonSkein.graphImage`. -/
theorem map_eq_graphImage (T : InManifold C o) {φ : M → M'} (hφ : ContMDiff I I' ∞ φ)
    (hinj : Injective φ) (ho : o.Preserves o' φ) :
    map T φ (embedsNear_of_contMDiff hφ hinj ho T.support) =
      RibbonSkein.graphImage T hφ hinj ho :=
  rfl

end Published2.GraphsIn
