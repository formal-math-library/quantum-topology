/-
Lemmas on the images of ribbon graphs under embeddings.
-/
import Canon.Lemmas.Links2.GraphsIn.Embedding
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Published2.GraphsIn.Map

/-!
# Images of ribbon graphs

## Main results

* `Published2.GraphsIn.support_map`: the points of the image of a ribbon graph.
* `Published2.GraphsIn.embedsNear_inl`, `Published2.GraphsIn.embedsNear_inr`: the inclusions of two
  manifolds into their disjoint union are embeddings.
* `Published2.GraphsIn.disjoint_support_map`: the images of two graphs under them are disjoint.
-/

namespace Published2.GraphsIn

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The points of the image of a ribbon graph are the images of its points. -/
theorem support_map (T : InManifold C o) {f : M → M'} (h : EmbedsNear o o' f T.support) :
    (map T f h).support = f '' T.support := by
  rw [InManifold.support_eq_carrier, InManifold.support_eq_carrier]
  rfl

end

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-- The inclusion of the first manifold into the disjoint union embeds a neighbourhood of every
set. -/
theorem embedsNear_inl (o : Manifold.Orientation I M) (o' : Manifold.Orientation I M') (K : Set M) :
    EmbedsNear o (o.sum o') Sum.inl K :=
  ⟨univ, isOpen_univ, subset_univ K, ContMDiff.inl.contMDiffOn, Sum.inl_injective.injOn,
    fun p _ => Manifold.Orientation.preserves_inl o o' p⟩

/-- The inclusion of the second manifold into the disjoint union embeds a neighbourhood of every
set. -/
theorem embedsNear_inr (o : Manifold.Orientation I M) (o' : Manifold.Orientation I M')
    (K : Set M') : EmbedsNear o' (o.sum o') Sum.inr K :=
  ⟨univ, isOpen_univ, subset_univ K, ContMDiff.inr.contMDiffOn, Sum.inr_injective.injOn,
    fun p _ => Manifold.Orientation.preserves_inr o o' p⟩

/-- A ribbon graph in the first part of a disjoint union and one in the second part have no common
point. -/
theorem disjoint_support_map {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    (T : InManifold C o) (T' : InManifold C o') :
    Disjoint (map T Sum.inl (embedsNear_inl o o' T.support)).support
      (map T' Sum.inr (embedsNear_inr o o' T'.support)).support := by
  rw [support_map, support_map, disjoint_left]
  rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
  exact Sum.inr_ne_inl h

end Published2.GraphsIn
