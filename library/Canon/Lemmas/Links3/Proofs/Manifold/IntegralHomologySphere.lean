/-
Integral homology 3-spheres: the proofs' version and the official one.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.StableMappingClass.BirmanCraggs.HomologySphere
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.HomologySphere
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Integral homology 3-spheres

`Canon.IsIntegralHomologySphere` is a property of a bare space and asks that it be orientable;
`Manifold3.IsIntegralHomologySphere` speaks of a space with an atlas and does not ask this.  A
3-manifold with trivial first homology is orientable, because its orientation double cover is
trivial, so the two notions agree.

## Main results

* `isOrientableManifold_of_subsingleton_abelianization`: orientability.
* `isIntegralHomologySphere_iff`: on a space with an atlas, over any model.
* `isIntegralHomologySphere_iff_exists_chartedSpace`: on a bare space.
-/

open Module Set
open scoped Manifold ContDiff

universe u

namespace Published3.Links.IntegralHomologySphere

/-- A connected topological 3-manifold whose fundamental group has a trivial abelianisation is
orientable. -/
theorem isOrientableManifold_of_subsingleton_abelianization {M : Type*} [TopologicalSpace M]
    [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M) {x : M}
    (hx : Subsingleton (Abelianization (FundamentalGroup M x))) :
    Canon.IsOrientableManifold 3 M := by
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  have := hM.1
  have := hM.2.1
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  refine Bridge.isOrientableManifold_of_isOrientableB_halfSpace
    (StableMappingClass.BirmanCraggs.nonempty_orientation_of_forall_hom_eq_one (x := x) fun χ =>
      MonoidHom.ext fun γ => ?_)
  rw [← Abelianization.lift_apply_of χ γ, Subsingleton.elim (Abelianization.of γ) 1, map_one,
    MonoidHom.one_apply]

variable {M : Type u} [TopologicalSpace M]

/-- **Integral homology spheres agree.**  A space with an atlas over a model `I` is an integral
homology 3-sphere exactly when the model has dimension three, the atlas shows no boundary point,
and the underlying space is an integral homology 3-sphere in the sense of the proofs. -/
theorem isIntegralHomologySphere_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] :
    Manifold3.IsIntegralHomologySphere I M ↔
      finrank ℝ E = 3 ∧ BoundarylessManifold I M ∧ Canon.IsIntegralHomologySphere M := by
  constructor
  · rintro ⟨hE, _, _, _, _, hs⟩
    have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    have := ChartedSpace.secondCountableTopology_of_compactSpace I M
    have := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
    let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := .ofFinrankEq (by simp [hE])
    have hint : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
        x ∈ e.source := fun x =>
      ⟨(Manifold.interiorChartAt I x).trans L.toHomeomorph.toOpenPartialHomeomorph, by
        simpa using Manifold.mem_interiorChartAt_source_self
          (BoundarylessManifold.isInteriorPoint (I := I) (x := x))⟩
    have hπ := Canon.forall_subsingleton_abelianized_iff.2 hs
    obtain ⟨x⟩ : Nonempty M := inferInstance
    exact ⟨hE, inferInstance, ⟨⟨inferInstance, inferInstance, inferInstance,
      eq_univ_of_forall hint⟩, inferInstance,
      isOrientableManifold_of_subsingleton_abelianization
        ⟨inferInstance, inferInstance, fun y => .inl (hint y)⟩ (hπ x)⟩, hπ⟩
  · rintro ⟨hE, hI, h⟩
    have := h.isClosedManifold.t2Space
    have := h.isClosedManifold.compactSpace
    have := h.connectedSpace
    have := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
    exact ⟨hE, inferInstance, inferInstance, hI, inferInstance,
      Canon.forall_subsingleton_abelianized_iff.1 h.subsingleton_firstHomology⟩

/-- A bare space is an integral homology 3-sphere in the sense of the proofs exactly when some
atlas over `ℝ³` makes it one in the official sense. -/
theorem isIntegralHomologySphere_iff_exists_chartedSpace :
    Canon.IsIntegralHomologySphere M ↔
      ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
        Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  constructor
  · intro h
    have hint : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
        x ∈ e.source := eq_univ_iff_forall.1 h.isClosedManifold.interior_eq_univ
    choose e he using hint
    let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
      ⟨range e, e, he, fun x => mem_range_self x⟩
    exact ⟨cs, (isIntegralHomologySphere_iff (𝓡 3)).2 ⟨by simp, inferInstance, h⟩⟩
  · rintro ⟨_, h⟩
    exact ((isIntegralHomologySphere_iff (𝓡 3)).1 h).2.2

end Published3.Links.IntegralHomologySphere
