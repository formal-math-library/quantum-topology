import Canon.Lemmas.Knot.LinkingDeterminant

/-!
# Linking numbers with curves in a simply connected set

## Main results

* `Knot.Link.linkingNumber_eq_zero_of_isEmbedding`: a component of a link in the image of a simply
  connected space has linking number zero with every component off this image.
-/

open Set
open scoped Manifold unitInterval

namespace Knot.Link

/-- A component of a link that lies in the image of a simply connected space under an embedding in
space does not link a component that misses this image. -/
theorem linkingNumber_eq_zero_of_isEmbedding {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {g : X → EuclideanSpace ℝ (Fin 3)} (hg : Topology.IsEmbedding g)
    {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {j k : Fin n}
    (hk : range (L k) ⊆ range g) (hj : Disjoint (range (L j)) (range g)) :
    L.linkingNumber j k = 0 := by
  refine L.linkingNumber_eq_zero_of_linkingIntegral_eq_zero ?_
  have hc : Continuous (L k) := (L.contDiff k).continuous
  let f : C(X, ↥(range (L j))ᶜ) :=
    ⟨fun x => ⟨g x, fun h => disjoint_left.1 hj h (mem_range_self x)⟩,
      hg.continuous.subtype_mk _⟩
  choose c hc' using fun t => hk (mem_range_self t)
  have hcont : Continuous c := hg.continuous_iff.2 (by
    rw [show g ∘ c = L k from funext hc']
    exact hc)
  let p : Path (c 0) (c 0) :=
    { toFun := fun s => c (2 * Real.pi * s)
      continuous_toFun := hcont.comp (by fun_prop)
      source' := by simp
      target' := hg.injective (by
        rw [hc', hc']
        simpa using L.periodic k 0) }
  have hne : ∀ u t, L j u ≠ L k t := fun u t h =>
    disjoint_left.1 hj (mem_range_self u) (h ▸ hk (mem_range_self t))
  have h := toAdd_linkingHom_mul ((L.contDiff j).of_le (by simp)) (L.periodic j)
    ((L.contDiff k).of_le (by simp)) hne (p.map f.continuous) fun s => hc' _
  have h1 : Path.Homotopic.Quotient.mk (p.map f.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (f (c 0))) :=
    Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map f)
  have h2 : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (Path.refl (f (c 0)))) = 1 := rfl
  rw [h1, h2, map_one] at h
  rw [← h]
  simp

end Knot.Link
