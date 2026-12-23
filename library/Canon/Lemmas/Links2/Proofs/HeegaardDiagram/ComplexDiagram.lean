import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.AxisCurves
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.Links2.Proofs.HeegaardDiagram.ComplexChart
import Canon.Lemmas.Links2.Proofs.Surface.Punctured
import Canon.Other.Proofs.Floer.Heegaard.Diagram

/-!
# Heegaard diagrams read on Riemann surfaces

A pointed Heegaard diagram of the proofs lies on an oriented smooth surface, an official one on a
Riemann surface. A diffeomorphism from a Riemann surface carries the first to the second, and every
diagram has such a diffeomorphism that preserves orientation.

## Main definitions

* `Published2.Links.HeegaardDiagram.complexDiagram`: the diagram read on the Riemann surface.

## Main results

* `Published2.Links.HeegaardDiagram.exists_complexStructure`: the surface of every diagram is a
  Riemann surface.
-/

open Set Filter Metric Topology Function Module FloerAnalysis
open Canon.Floer.Heegaard
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

section Components

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] (e : S ≃ₜ X) {m k : ℕ}
  {A : Fin m → Set S} {w : Fin k → S} {c : Fin m → Circle → S} (hc : ∀ i, range (c i) = A i)
include hc

private theorem iUnion_range_comp : ⋃ i, range (e ∘ c i) = e '' ⋃ i, A i := by
  simp only [range_comp, image_iUnion, hc]

private theorem existsUnique_base_comp
    (h : ∀ z ∈ (⋃ i, A i)ᶜ, ∃! i, w i ∈ connectedComponentIn (⋃ i, A i)ᶜ z) (p : X)
    (hp : p ∉ ⋃ i, range (e ∘ c i)) :
    ∃! i, (e ∘ w) i ∈ connectedComponentIn (⋃ i, range (e ∘ c i))ᶜ p := by
  rw [iUnion_range_comp e hc] at hp ⊢
  rw [← image_compl_eq e.bijective]
  obtain ⟨x, rfl⟩ := e.surjective p
  rw [e.injective.mem_set_image] at hp
  rw [← BordismB.image_connectedComponentIn_of_isEmbedding (Φ := ⇑e) e.isEmbedding (by rfl)]
  simpa only [comp_apply, e.injective.mem_set_image] using h x hp

end Components

variable {P : PointedHeegaardDiagram} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] (Φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ P.surface)

/-- The diagram `P` read along a diffeomorphism `Φ` from a Riemann surface to its surface. -/
def complexDiagram (hP : 0 < P.genus + P.numBasepoints - 1) : PointedDiagram where
  genus := P.genus
  k := P.numBasepoints
  d := P.genus + P.numBasepoints - 1
  d_add_one := by omega
  d_pos := hP
  Surface := X
  nonemptySurface :=
    (Surface.isSurfaceOfType_iff.1 P.isSurfaceOfGenus).connectedSpace.toNonempty.map Φ.symm
  isOfType := Surface.IsOfType.of_homeomorph (Surface.isSurfaceOfType_iff.1 P.isSurfaceOfGenus)
    Φ.toHomeomorph.symm
  lower i := Φ.symm ∘ (P.alpha_circle i).choose
  upper i := Φ.symm ∘ (P.beta_circle i).choose
  w := Φ.symm ∘ P.curves.base
  lower_isSmoothEmbedding i :=
    have : IsManifold 𝓘(ℝ, ℂ) ∞ X := RiemannSurface.isManifold_real
    Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (P.alpha_circle i).choose_spec.1
  upper_isSmoothEmbedding i :=
    have : IsManifold 𝓘(ℝ, ℂ) ∞ X := RiemannSurface.isManifold_real
    Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (P.beta_circle i).choose_spec.1
  lower_disjoint i i' hne := by
    simp only [range_comp, (P.alpha_circle _).choose_spec.2]
    exact (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (P.alpha_disjoint hne)
  upper_disjoint i i' hne := by
    simp only [range_comp, (P.beta_circle _).choose_spec.2]
    exact (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (P.beta_disjoint hne)
  transverse i j s t h := by
    have : IsManifold 𝓘(ℝ, ℂ) ∞ X := RiemannSurface.isManifold_real
    obtain ⟨ha, hra⟩ := (P.alpha_circle i).choose_spec
    obtain ⟨hb, hrb⟩ := (P.beta_circle j).choose_spec
    set a := (P.alpha_circle i).choose
    set b := (P.beta_circle j).choose
    have haA : ∀ u, a u ∈ P.curves.alphaUnion := fun u => mem_iUnion.2 ⟨i, hra ▸ mem_range_self u⟩
    have hbB : ∀ u, b u ∈ P.curves.betaUnion := fun u => mem_iUnion.2 ⟨j, hrb ▸ mem_range_self u⟩
    have hst : a s = b t := Φ.symm.injective h
    obtain ⟨c⟩ := P.isTransverse (Φ (Φ.symm (a s))) (by
      rw [Φ.apply_symm_apply]
      exact ⟨haA s, hst ▸ hbB t⟩)
    have hs := mem_source_pullChart Φ c
    have hev : ∀ (d : Circle → P.surface) (v : Circle), Continuous d → d v = a s →
        ∀ᶠ u in 𝓝 v, Φ.symm (d u) ∈ (pullChart Φ c).source := fun d v hd hv =>
      (Φ.symm.continuous.comp hd).continuousAt.preimage_mem_nhds
        ((pullChart Φ c).open_source.mem_nhds (by
          show Φ.symm (d v) ∈ _
          rwa [hv]))
    refine FloerTheory.BorderedUniqueness.crosses_of_axes
      (Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm ha)
      (Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm hb) h (contMDiffOn_pullChart Φ c)
      (contMDiff_pullChart_symm Φ c).contMDiffOn hs ?_ ?_
    · filter_upwards [hev a s ha.contMDiff.continuous rfl] with u hu
      exact (pullChart_axes Φ c hu).1.1 (by
        rw [Φ.apply_symm_apply]
        exact haA u)
    · filter_upwards [hev b t hb.contMDiff.continuous hst.symm] with u hu
      exact (pullChart_axes Φ c hu).2.1 (by
        rw [Φ.apply_symm_apply]
        exact hbB u)
  w_injective i j h := by
    have h1 : P.curves.base i = P.curves.base j := Φ.symm.injective h
    have h2 : P.curves.base i ∈ (P.curves.alphaUnion)ᶜ := fun h =>
      P.base_mem_complement i (Or.inl h)
    obtain ⟨l, -, hl⟩ := P.existsUnique_base_alpha _ h2
    rw [hl i (mem_connectedComponentIn h2), hl j (by
      show P.curves.base j ∈ _
      rw [← h1]
      exact mem_connectedComponentIn h2)]
  w_notMem i h := by
    have h1 : ⋃ i, range (Φ.symm ∘ (P.alpha_circle i).choose) = Φ.symm '' P.curves.alphaUnion :=
      iUnion_range_comp Φ.symm.toHomeomorph fun i => (P.alpha_circle i).choose_spec.2
    have h2 : ⋃ i, range (Φ.symm ∘ (P.beta_circle i).choose) = Φ.symm '' P.curves.betaUnion :=
      iUnion_range_comp Φ.symm.toHomeomorph fun i => (P.beta_circle i).choose_spec.2
    rw [h1, h2, ← image_union] at h
    exact P.base_mem_complement i ((Injective.mem_set_image Φ.symm.injective).1 h)
  lower_component := existsUnique_base_comp Φ.symm.toHomeomorph
    (fun i => (P.alpha_circle i).choose_spec.2) P.existsUnique_base_alpha
  upper_component := existsUnique_base_comp Φ.symm.toHomeomorph
    (fun i => (P.beta_circle i).choose_spec.2) P.existsUnique_base_beta

variable (P) in
/-- The surface of every diagram is a Riemann surface, with its orientation. -/
theorem exists_complexStructure :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (Φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ P.surface), ∀ p, Canon.PreservesOrientation
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap
        complexOrientation (P.orientation.orient (Φ p)) := by
  obtain ⟨X, _, _, _, _, _, _, _, oX, Φ, hoX, -, hΦ, -⟩ := Diag.exists_generic_complexStructure
    (Surface.isSurfaceOfType_iff.1 P.isSurfaceOfGenus) (Manifold.Orientation.ofOther P.orientation)
    finite_empty
  refine ⟨X, _, _, inferInstance, Φ, fun p => ?_⟩
  have h := (oX.preservesAt_iff_other (Manifold.Orientation.ofOther P.orientation) Φ p).1 (hΦ p)
  rw [hoX p] at h
  exact h

end Published2.Links.HeegaardDiagram
