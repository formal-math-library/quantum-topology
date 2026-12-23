/-
Intersection numbers of transverse surfaces.
-/
import Canon.Lemmas.FurtherNotions.TransverseCount.Value
import Canon.Lemmas.MixedLemmas.Duality.Number

/-!
# The intersection number of two transverse surfaces

The intersection number of the classes of two transverse maps of closed oriented surfaces into an
oriented smooth manifold of dimension four is the number of their common points, counted with signs.

## Main result

* `MixedLemmas.isIntersectionNumber_of_transverse`
-/

open AlgebraicTopology
open scoped Manifold ContDiff

namespace MixedLemmas

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {oM : Manifold.Orientation I M} {o : TopManifold.Orientation (2 + 2) M}
  {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {oF : Manifold.Orientation (𝓡 2) F}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] [IsManifold (𝓡 2) ∞ G]
  {oG : Manifold.Orientation (𝓡 2) G}

/-- **The intersection number of two transverse surfaces** in a smooth manifold of dimension four,
with or without boundary, is the number of their common points, counted with signs. -/
theorem isIntersectionNumber_of_transverse (hM : TopManifold.IsTopologicalManifold (2 + 2) M)
    (ho : Published3.IsTopologicalOrientation oM o) {a : singularChain F 2}
    (ha : Manifold.IsFundamentalCycle oF a) {b : singularChain G 2}
    (hb : Manifold.IsFundamentalCycle oG b) {f : C(F, M)} {g : C(G, M)}
    (hf : ContMDiff (𝓡 2) I ∞ f) (hg : ContMDiff (𝓡 2) I ∞ g) (hfi : ∀ x, I.IsInteriorPoint (f x))
    (hgi : ∀ y, I.IsInteriorPoint (g y)) (hfg : Manifold.Transverse (𝓡 2) (𝓡 2) I f g) :
    IsIntersectionNumber o (chainClass (singularChainPush 2 f a))
      (chainClass (singularChainPush 2 g b)) (Manifold.intersectionNumber oF oG oM f g) := by
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hM two_pos o
  have hin : ∀ p : M, I.IsInteriorPoint p → p ∈ TopManifold.manifoldInterior (2 + 2) M :=
    fun p hp {_} =>
      (TopManifold.notMem_boundary_iff_isInteriorPoint I finrank_euclideanSpace_fin p).2 hp
  let f' : C(F, ↥(TopManifold.manifoldInterior (2 + 2) M)) :=
    ⟨fun x => ⟨f x, hin _ (hfi x)⟩, f.continuous.subtype_mk _⟩
  let g' : C(G, ↥(TopManifold.manifoldInterior (2 + 2) M)) :=
    ⟨fun y => ⟨g y, hin _ (hgi y)⟩, g.continuous.subtype_mk _⟩
  obtain ⟨W, α, hα, hval⟩ := TransverseCount.exists_isDual_eq_intersectionNumber (f := f') (g := g')
    hM ho hO hOo ha hb hf hg hfg
  obtain ⟨K, hK, -, hαK, μ, -, hμ, hcap⟩ := hα
  have hca : singularChainBoundary _ 2 (singularChainPush 2 f' a) = 0 := by
    rw [singularChainBoundary_singularChainPush, ha.singularChainBoundary_eq_zero, map_zero]
  have hcb : singularChainBoundary _ 2 (singularChainPush 2 g' b) = 0 := by
    rw [singularChainBoundary_singularChainPush, hb.singularChainBoundary_eq_zero, map_zero]
  refine ⟨chainClass (singularChainPush 2 f' a), chainClass (singularChainPush 2 g' b), K, μ,
    ⟨α, hαK⟩, (map_chainClass _ hca).trans ?_, (map_chainClass _ hcb).trans ?_, hK, hμ.1,
    fun p hp => ((hOo μ p).1 (hμ.2 p hp)).2, isCapClass_of_sub_mem_boundariesIn hαK hμ.1 hca
      (Duality.boundariesIn_mono (Set.subset_univ _) hcap),
    (singularCocycleEval_chainClass _ hcb).trans hval⟩
  · rw [← singularChainPush_comp]
    rfl
  · rw [← singularChainPush_comp]
    rfl

end MixedLemmas
