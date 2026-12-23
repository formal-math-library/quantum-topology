import Canon.Lemmas.Knot.NormalTransport
import Canon.Lemmas.Knot.SphereParametrisation
import Canon.Lemmas.Knot.SumPrinciple.RoundSphere
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Manifold3.SmoothIrreducible

/-!
# Smooth spheres of Euclidean three-space

A smooth sphere of `ℝ³` is described in two ways.  `Knot.IsSmoothSphere` asks for a compact
connected two-sided smooth surface without boundary on which every map to the circle has a multiple
that is null; `Manifold3.IsSmoothlyEmbeddedSphere`, for a subset of any smooth three-manifold, asks
for a smooth surface homeomorphic to the round sphere.

## Main results

* `isSmoothSurface_iff`: the smooth surfaces of a three-manifold, given by charts that flatten them,
  are the same in the notions used for knots and for three-manifolds.
* `isSmoothSphere_iff`: the two descriptions of the smooth spheres of `ℝ³` agree.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Manifold3

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) n M]

/-- A partial diffeomorphism of a manifold to its model space is a chart of the smooth structure. -/
theorem toOpenPartialHomeomorph_mem_maximalAtlas
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E n) :
    Φ.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := by
  refine mem_maximalAtlas_iff.2 fun e he => ?_
  have he' : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M :=
    StructureGroupoid.subset_maximalAtlas _ he
  have h (f g : OpenPartialHomeomorph M E) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n f.symm f.target)
      (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n g g.source) :
      ContDiffOn ℝ n (f.symm.trans g) (f.symm.trans g).source :=
    (hg.comp (hf.mono fun x hx => hx.1) fun x hx => hx.2).contDiffOn
  have h₁ := h Φ.toOpenPartialHomeomorph e Φ.contMDiffOn_invFun
    (contMDiffOn_of_mem_maximalAtlas he')
  have h₂ := h e Φ.toOpenPartialHomeomorph (contMDiffOn_symm_of_mem_maximalAtlas he')
    Φ.contMDiffOn_toFun
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₂
  · simpa using h₂
  · simpa using h₁

end Charts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The smooth surfaces without boundary of a three-manifold are the same whether charts of the
manifold or partial diffeomorphisms to `ℝ³` flatten them, and whichever coordinate vanishes on the
model plane. -/
theorem isSmoothSurface_iff (S : Set M) :
    Manifold3.IsSmoothSurface S ↔ ∀ p ∈ S, Knot.IsSurfaceAt S p := by
  let σ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 2)).toContinuousLinearEquiv
  have hσ : ∀ y i, σ y i = y (Equiv.swap 0 2 i) := fun y i => by
    simp [σ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hσσ : ∀ y, σ (σ y) = y := fun y => by ext i; simp [hσ]
  have hplane : TopManifold.coordPlane 3 2 = {y | y 2 = 0} := by
    ext y
    refine ⟨fun h => h 2 le_rfl, fun h i hi => ?_⟩
    obtain rfl : i = 2 := by omega
    exact h
  have h₁ : σ '' {y | y 0 = 0} = {y | y 2 = 0} := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, mem_ofPred_eq, hσ]; exact hx,
      fun hy => ⟨σ y, (hσ y 0).trans hy, hσσ y⟩⟩
  have h₂ : σ '' {y | y 2 = 0} = {y | y 0 = 0} := by
    rw [← h₁, image_image]
    simp [hσσ]
  rw [Manifold3.IsSmoothSurface, hplane]
  refine forall₂_congr fun p hp => ⟨fun ⟨Φ, hpΦ, hΦ⟩ => ?_, fun ⟨φ, hφ, hpφ, hφS⟩ => ?_⟩
  · refine ⟨_, Manifold.trans_continuousLinearEquiv_mem_maximalAtlas
      (toOpenPartialHomeomorph_mem_maximalAtlas Φ) σ, ?_, ?_⟩
    · simpa using hpΦ
    · rw [Manifold.trans_continuousLinearEquiv_image Φ.toOpenPartialHomeomorph σ S hΦ, h₂]
  · have hφ' := Manifold.trans_continuousLinearEquiv_mem_maximalAtlas hφ σ
    refine ⟨⟨(φ.trans σ.toHomeomorph.toOpenPartialHomeomorph).toPartialEquiv,
      OpenPartialHomeomorph.open_source _, OpenPartialHomeomorph.open_target _,
      contMDiffOn_of_mem_maximalAtlas hφ', contMDiffOn_symm_of_mem_maximalAtlas hφ'⟩, ?_, ?_⟩
    · simpa using hpφ
    · exact (Manifold.trans_continuousLinearEquiv_image _ σ S hφS).trans (by rw [h₁])

/-- The two descriptions of the smooth spheres of `ℝ³` agree: a subset is a compact connected
two-sided smooth surface without boundary whose group of classes of maps to the circle has rank
zero exactly when it is a smooth surface homeomorphic to the unit sphere. -/
theorem isSmoothSphere_iff (S : Set (EuclideanSpace ℝ (Fin 3))) :
    Knot.IsSmoothSphere S ↔ Manifold3.IsSmoothlyEmbeddedSphere S := by
  constructor
  · intro h
    refine ⟨(isSmoothSurface_iff S).2 fun p hp => h.isSurfaceAt hp, ?_⟩
    obtain ⟨U, Φ, -, hU, hΦ, hinj, -, rfl⟩ := h.exists_contDiffOn_near_sphere
    have hc : Continuous (Equiv.Set.imageOfInjOn Φ _ (hinj.mono hU)) :=
      (continuousOn_iff_continuous_domRestrict.1 (hΦ.continuousOn.mono hU)).subtype_mk _
    exact ⟨hc.homeoOfEquivCompactToT2.symm⟩
  · rintro ⟨hS, ⟨e⟩⟩
    have hs := (isSmoothSurface_iff S).1 hS
    have hr := Knot.isSmoothSphere_unitSphere
    obtain ⟨N, hN⟩ := hr.exists_isUnitNormal
    have : CompactSpace S := e.symm.compactSpace
    have := isConnected_iff_connectedSpace.1 hr.isConnected
    have : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
    have := Knot.subsingleton_H1_unitSphere
    have : Subsingleton (Bruschlinsky.H1 S) := (Bruschlinsky.pullbackEquiv e).symm.subsingleton
    exact ⟨⟨isCompact_iff_compactSpace.2 inferInstance,
      isConnected_iff_connectedSpace.2 inferInstance, fun p hp => hs p hp.1, fun p hp => hp.elim,
      Knot.exists_isUnitNormal_of_homeomorph hs (fun p hp => hr.isSurfaceAt hp) e hN⟩,
      inferInstance, Module.finrank_zero_of_subsingleton⟩

end Published2.Links.Manifold3
