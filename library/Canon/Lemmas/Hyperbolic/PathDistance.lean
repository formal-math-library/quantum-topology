/-
Bounds for the distance of a hyperbolic manifold.
-/
import Canon.Hyperbolic.ManifoldCompletion
import Canon.Lemmas.Hyperbolic.ChartLength
import Canon.Lemmas.Hyperbolic.HorosphereRegion
import Canon.Lemmas.Hyperbolic.SpaceStructure

/-!
# Bounds for the distance of a hyperbolic manifold

The distance `Hyperbolic.ManifoldStructure.pathEDist` of a hyperbolic manifold is at most the
length of every path in the domain of a chart. For the structure pulled back by a local
homeomorphism `f` to hyperbolic space, the distance of two points is at least the hyperbolic
distance of their images, and when `f` is an open embedding it is at most the length of the
image of every path that joins them.

## Main results

* `Hyperbolic.ManifoldStructure.pathEDist_le_eVariationOn`: the bound by the length of a path in
  a chart.
* `Hyperbolic.edist_le_pathEDist_ofLocalHomeomorph`: the lower bound for a local homeomorphism.
* `Hyperbolic.pathEDist_ofLocalHomeomorph_le_eVariationOn`: the upper bound for an open
  embedding.
* `Hyperbolic.HalfSpaceModel.edist_coord_le_pathEDist_ofLocalHomeomorph`: for a manifold that
  develops below a horosphere, distances are at least the distances of the coordinates.
* `UniformSpace.Completion.surjective_coe_of_completeSpace`: every point of the completion of a
  complete uniform space is the image of a point of the space.
-/

open Set Filter Topology

/-- Every point of the completion of a complete uniform space is the image of a point of the
space. -/
theorem UniformSpace.Completion.surjective_coe_of_completeSpace (α : Type*) [UniformSpace α]
    [CompleteSpace α] : Function.Surjective ((↑) : α → UniformSpace.Completion α) := by
  intro z
  have hne : (Filter.comap ((↑) : α → UniformSpace.Completion α) (𝓝 z)).NeBot :=
    UniformSpace.Completion.isDenseInducing_coe.comap_nhds_neBot z
  have hc : Cauchy (Filter.comap ((↑) : α → UniformSpace.Completion α) (𝓝 z)) :=
    (cauchy_nhds (a := z)).comap' (UniformSpace.Completion.comap_coe_eq_uniformity α).le hne
  obtain ⟨a, ha⟩ := CompleteSpace.complete hc
  exact ⟨a, tendsto_nhds_unique
    ((UniformSpace.Completion.continuous_coe α).continuousAt.tendsto.mono_left ha) tendsto_comap⟩

noncomputable section

namespace Hyperbolic

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- The distance of two points of a hyperbolic manifold is at most the length of every path
that joins them in the domain of a chart. -/
theorem ManifoldStructure.pathEDist_le_eVariationOn (S : ManifoldStructure d M)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) {x y : M} (γ : Path x y)
    (hγ : range γ ⊆ φ.source) :
    S.pathEDist x y ≤ eVariationOn (fun t => φ (γ t)) univ :=
  (S.pathEDist_le_chartEDist x y).trans
    (iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le_of_le γ (iInf_le_of_le hγ le_rfl))))

/-- For the hyperbolic structure pulled back by a local homeomorphism `f` to hyperbolic space,
the distance of two points is at least the hyperbolic distance of their images. -/
theorem edist_le_pathEDist_ofLocalHomeomorph [T2Space M] [SecondCountableTopology M]
    {f : M → Space d} (hf : IsLocalHomeomorph f) (x y : M) :
    edist (f x) (f y) ≤ ManifoldStructure.pathEDist (ManifoldStructure.ofStructure
      (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d) hf)) x y :=
  ENNReal.le_iInf_sum_zipWith_of_triangle (fun x y z => edist_triangle (f x) (f y) (f z))
    (fun _ _ => le_iInf fun _ => le_iInf fun hφ => le_iInf fun γ => le_iInf fun hγ =>
      edist_le_eVariationOn_chart_of_mem_atlas_ofLocalHomeomorph hf hφ γ hγ) x y

/-- For the hyperbolic structure pulled back by an open embedding `f` into hyperbolic space, the
distance of two points is at most the hyperbolic length of the image of every path that joins
them. -/
theorem pathEDist_ofLocalHomeomorph_le_eVariationOn [T2Space M] [SecondCountableTopology M]
    {f : M → Space d} (hf : IsOpenEmbedding f) {x y : M} (γ : Path x y) :
    ManifoldStructure.pathEDist (ManifoldStructure.ofStructure
        (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d) hf.isLocalHomeomorph)) x y ≤
      eVariationOn (fun t => f (γ t)) univ := by
  have : Nonempty M := ⟨x⟩
  have hφ : hf.toOpenPartialHomeomorph f ∈ (ManifoldStructure.ofStructure
      (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d) hf.isLocalHomeomorph)).atlas :=
    GX.Structure.mem_atlas_ofLocalHomeomorph hf.isLocalHomeomorph fun _ _ => rfl
  exact ManifoldStructure.pathEDist_le_eVariationOn _ hφ γ fun _ _ => mem_univ _

/-- In an open subset `U` of the upper half-space, with its hyperbolic structure, two points
such that the straight segment between them lies in `U` are at distance at most the hyperbolic
length of the segment. -/
theorem HalfSpaceModel.pathEDist_openStructure_le {n : ℕ} {U : Set (HalfSpaceModel n)}
    (hU : IsOpen U) {x y : U} (h : ∀ t, HalfSpaceModel.segment x.1 y.1 t ∈ U) :
    ManifoldStructure.pathEDist (Space.openStructure (d := n + 1) hU) x y ≤
      eVariationOn (HalfSpaceModel.segment x.1 y.1) univ :=
  pathEDist_ofLocalHomeomorph_le_eVariationOn (d := n + 1) (f := (Subtype.val : U → _))
    hU.isOpenEmbedding_subtypeVal
    { toFun := fun t => ⟨HalfSpaceModel.segment x.1 y.1 t, h t⟩
      continuous_toFun := (HalfSpaceModel.segment x.1 y.1).continuous.subtype_mk h
      source' := Subtype.ext (HalfSpaceModel.segment x.1 y.1).source
      target' := Subtype.ext (HalfSpaceModel.segment x.1 y.1).target }

/-- Let `f` be a local homeomorphism from `M` to the upper half-space whose values lie at
heights at most `1 / 2`. For the hyperbolic structure pulled back by `f`, two points of `M` are
at least as far apart as the `i`-th coordinates of their images are on the real line. -/
theorem HalfSpaceModel.edist_coord_le_pathEDist_ofLocalHomeomorph [T2Space M]
    [SecondCountableTopology M] {n : ℕ} {f : M → Space (n + 1)}
    (hf : IsLocalHomeomorph f) (hlow : ∀ x, HalfSpaceModel.height (n := n) (f x) ≤ 1 / 2)
    (x y : M) (i : Fin (n + 1)) :
    edist ((f x : HalfSpaceModel n).1 i) ((f y : HalfSpaceModel n).1 i) ≤
      ManifoldStructure.pathEDist (ManifoldStructure.ofStructure
        (GX.Structure.ofLocalHomeomorph (Space (n + 1) ≃ᵢ Space (n + 1)) hf)) x y := by
  refine ENNReal.le_iInf_sum_zipWith_of_triangle
    (e := fun x y : M => edist ((f x : HalfSpaceModel n).1 i) ((f y : HalfSpaceModel n).1 i))
    (fun x y z => edist_triangle _ _ _) (fun x y => ?_) x y
  refine le_iInf fun φ => le_iInf fun hφ => le_iInf fun γ => le_iInf fun hγ => ?_
  have h := HalfSpaceModel.edist_coord_le_eVariationOn (n := n) (γ := fun t => f (γ t))
    (hf.continuous.comp γ.continuous) (fun t => hlow (γ t)) i
  simp only [γ.source, γ.target] at h
  exact h.trans_eq
    (eVariationOn_chart_eq_of_mem_atlas_ofLocalHomeomorph hf hφ γ.continuous hγ).symm

end Hyperbolic
