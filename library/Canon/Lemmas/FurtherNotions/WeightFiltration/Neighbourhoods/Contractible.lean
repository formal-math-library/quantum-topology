/-
Small neighbourhoods with contractible intersections in smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Component
import Canon.Lemmas.FurtherNotions.WeightFiltration.Neighbourhoods.Manifold

/-!
# Small neighbourhoods in smooth projective varieties

The points of a smooth projective variety have neighbourhoods, as small as one likes, such that all
finite intersections of them are empty or contractible: its components are closed manifolds.

## Main results

* `FurtherNotions.WeightFiltration.exists_contractibleNeighbourhoods`.
-/

open Module Module.Grassmannian Set Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- **Small neighbourhoods in a smooth projective variety.**  The points of a smooth projective
variety have open neighbourhoods, as small as one likes, such that all finite intersections of them
that are not empty are contractible. -/
theorem exists_contractibleNeighbourhoods (S : SmoothProjectiveVariety)
    (U : S.points → Set S.points) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ N : S.points → Set S.points, (∀ x, IsOpen (N x) ∧ x ∈ N x ∧ N x ⊆ U x) ∧
      ∀ F : Finset S.points, F.Nonempty → (⋂ x ∈ F, N x).Nonempty →
        ContractibleSpace ↥(⋂ x ∈ F, N x) := by
  have hc (c : ConnectedComponents S.points) := exists_contractibleNeighbourhoods_manifold
    (n := 2 * componentDim S c) (fun x : Component S c => Component.toPoint ⁻¹' U x.toPoint)
    fun x => Component.isOpenEmbedding_toPoint.continuous.continuousAt (hU x.toPoint)
  choose N hN hNC using hc
  let o (x : S.points) : Component S (ConnectedComponents.mk x) := ⟨x, rfl⟩
  refine ⟨fun x => Component.toPoint '' N _ (o x), fun x =>
    ⟨Component.isOpenEmbedding_toPoint.isOpenMap _ (hN _ (o x)).1, ⟨o x, (hN _ (o x)).2.1, rfl⟩,
      image_subset_iff.2 (hN _ (o x)).2.2⟩, fun F ⟨x₀, hx₀⟩ ⟨y, hy⟩ => ?_⟩
  -- all points of `F` lie in the component of `y`
  have hFy : ∀ x ∈ F, ConnectedComponents.mk x = ConnectedComponents.mk y := fun x hx => by
    obtain ⟨z, -, rfl⟩ := mem_iInter₂.1 hy x hx
    exact z.2.symm
  have ho : ∀ {c} (x : Component S c), Component.toPoint '' N _ (o x.toPoint) =
      Component.toPoint '' N c x := by
    rintro _ ⟨x, rfl⟩
    rfl
  let C : Set (Component S (ConnectedComponents.mk y)) := Component.toPoint ⁻¹' F
  have hinj : Function.Injective (Component.toPoint : Component S (ConnectedComponents.mk y) → _) :=
    Component.isOpenEmbedding_toPoint.injective
  have himg : Component.toPoint '' (⋂ x ∈ C, N _ x) = ⋂ x ∈ F, Component.toPoint '' N _ (o x) := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_iInter₂.2 fun x hx => (Set.ext_iff.1 (ho ⟨x, hFy x hx⟩) _).2
        ⟨z, mem_iInter₂.1 hz ⟨x, hFy x hx⟩ hx, rfl⟩
    · intro hz
      obtain ⟨w, -, hw⟩ := (Set.ext_iff.1 (ho ⟨x₀, hFy x₀ hx₀⟩) _).1 (mem_iInter₂.1 hz x₀ hx₀)
      refine ⟨w, mem_iInter₂.2 fun x hx => ?_, hw⟩
      obtain ⟨w', hw', h⟩ := (Set.ext_iff.1 (ho x) _).1 (mem_iInter₂.1 hz x.toPoint hx)
      rwa [← hinj (h.trans hw.symm)]
  obtain ⟨w, hw, -⟩ := himg.symm ▸ hy
  have := hNC _ C ⟨⟨x₀, hFy x₀ hx₀⟩, hx₀⟩ ⟨w, hw⟩
  exact ((Component.isOpenEmbedding_toPoint.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr himg)).symm.contractibleSpace

end FurtherNotions.WeightFiltration
