/-
Boundary diffeomorphisms extend over the model one-handlebodies.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Main.Handlebody
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Extending
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification

/-!
# The models have the extension property

A boundary map of a model one-handlebody is a diffeomorphism onto the boundary of the model, so
its source is compact, and the theorem of Laudenbach and Poénaru applies to it.

## Main results

* `HandleCalculus.IsBoundaryMap.compactSpace_of_model`
* `HandleCalculus.boundaryMapsExtend`
-/

noncomputable section

open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace HandleCalculus

attribute [local instance] OneHandlebody.chartedSpace OneHandlebody.isManifold

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Y → Trisection.model k}

/-- The source of a boundary map of a model is compact. -/
theorem IsBoundaryMap.compactSpace_of_model (he : IsBoundaryMap e) : CompactSpace Y := by
  open PieceSplitting in
  have hmem : ∀ y, ∃ x : (boundary k).carrier, incl x = (e y : EuclideanSpace ℝ (Fin 4)) := fun y =>
    range_incl.ge (OneHandlebody.boundary_eq k ▸ he.range_eq ▸ mem_range_self y :
      e y ∈ Subtype.val ⁻¹' frontier (Trisection.model k))
  choose ε hε using hmem
  have hv := (OneHandlebody.isSmoothEmbedding_val k)
  have hg : ContMDiff (𝓡 3) (𝓡 4) ∞ fun y => (e y : EuclideanSpace ℝ (Fin 4)) :=
    hv.contMDiff.comp he.contMDiff
  have hεc : Continuous ε := PieceSplitting.isClosedEmbedding_incl.isEmbedding.continuous_iff.2
    (hg.continuous.congr fun y => (hε y).symm)
  have hεs : ContMDiff (𝓡 3) (𝓡 3) ∞ ε := fun y =>
    Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv PieceSplitting.contMDiff_incl hg hεc hε
      (PieceSplitting.injective_mfderiv_incl _)
  have hi : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) ε y) := fun y => by
    have h1 : Injective
        (mfderiv (𝓡 3) (𝓡 4) (fun y => (e y : EuclideanSpace ℝ (Fin 4))) y) := by
      rw [show (fun y => (e y : EuclideanSpace ℝ (Fin 4))) = Subtype.val ∘ e from rfl,
        mfderiv_comp y ((hv.contMDiff _).mdifferentiableAt (by simp))
          ((he.contMDiff y).mdifferentiableAt (by simp))]
      exact ((hv.isImmersion.isImmersionAt _).mfderiv_injective (k := ∞) (by simp)).comp
        (he.injective_mfderiv y)
    rw [show (fun y => (e y : EuclideanSpace ℝ (Fin 4))) = PieceSplitting.incl ∘ ε from
        funext fun y => (hε y).symm,
      mfderiv_comp y ((PieceSplitting.contMDiff_incl _).mdifferentiableAt (by simp))
        ((hεs y).mdifferentiableAt (by simp))] at h1
    exact fun a b hab => h1 (congrArg (mfderiv (𝓡 3) (𝓡 4) PieceSplitting.incl (ε y)) hab)
  have hbij : Bijective ε := by
    refine ⟨fun a b hab => he.injective (Subtype.ext ?_), fun x => ?_⟩
    · rw [← hε a, ← hε b, hab]
    · have hx : PieceSplitting.incl x ∈ frontier (Trisection.model k) :=
        PieceSplitting.range_incl ▸ mem_range_self x
      obtain ⟨y, hy⟩ : (⟨_, (Model.isClosed_model k).frontier_subset hx⟩ : Trisection.model k) ∈
          range e := by
        rw [he.range_eq, OneHandlebody.boundary_eq]
        exact hx
      exact ⟨y, PieceSplitting.incl_injective ((hε y).trans (congrArg Subtype.val hy))⟩
  have hloc := Canon.isLocalDiffeomorph_of_bijective_mfderiv hεs fun y => ⟨hi y, by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) ε y
    exact LinearMap.surjective_of_injective (f := D.toLinearMap) (hi y)⟩
  exact ((Equiv.ofBijective ε hbij).toHomeomorphOfContinuousOpen hεc
    hloc.isOpenMap).symm.compactSpace

/-- **The models have the extension property.** -/
theorem boundaryMapsExtend : BoundaryMapsExtend := by
  intro k Y _ _ _ e he d
  have := he.compactSpace_of_model
  have : CompactSpace (Trisection.model k) :=
    isCompact_iff_compactSpace.1 (Model.isCompact_model k)
  obtain ⟨c, r, hc, ⟨D⟩⟩ := IsOneHandlebody.exists_diffeomorph_spunBody
    (W := Trisection.model k) ⟨_, OneHandlebody.isSmoothEmbedding_val k, Subtype.range_val⟩
  obtain ⟨d', hd'⟩ := he.exists_boundary_diffeomorph (SpunBody.isBoundaryMap_incl
    hc.isDefining) D
  exact (IsBoundaryMap.extends_iff_of_diffeomorph D d' hd' d).2 (hc.extends_of_zero
    (fun h ψ => h.extends_of_criterion (fun _ hk hb => Gamma4.markingEquiv_refl hk hb) ψ) _)

end HandleCalculus

end
