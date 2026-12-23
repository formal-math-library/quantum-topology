/-
A ball about a disc of a Heegaard surface.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.TubeBend
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.EuclideanModel

/-!
# The ball of a coordinate of a Heegaard surface

A coordinate of a Heegaard surface with values in the whole plane extends to a chart of the manifold
with values in space, in which the surface is a coordinate plane.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_planeChart`: the chart.
-/

open Set Topology Function Metric FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- Three-space is the product of the plane and the line. -/
def spaceDiffeomorph : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)⟯ ℂ × ℝ where
  toEquiv := spaceCoord.toEquiv
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact spaceCoord.contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact spaceCoord.symm.contDiff.contMDiff

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}

/-- **The ball of a coordinate** of a Heegaard surface. -/
theorem exists_planeChart (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂)
    {z : OpenPartialHomeomorph S ℂ} (hz : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z z.source)
    (hz' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z.symm z.target) (ht : z.target = univ) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, c.target = univ ∧
      ∀ x, (ι x ∈ c.source ↔ x ∈ z.source) ∧ (x ∈ z.source → ‖c (ι x)‖ = ‖z x‖) := by
  obtain ⟨S', _, _, _, ⟨Φ⟩⟩ :=
    Manifold.exists_diffeomorph_euclideanSpace 𝓘(ℝ, ℂ) (n := 2) (by simp) (∞ : WithTop ℕ∞) S
  have hι' : ContMDiff (𝓡 2) (𝓡 3) ∞ (ι ∘ Φ.symm) := hι.comp Φ.symm.contMDiff
  have hemb' : IsEmbedding (ι ∘ Φ.symm) := hemb.comp Φ.symm.toHomeomorph.isEmbedding
  have hr' : range (ι ∘ Φ.symm) = H₁ ∩ H₂ := by
    rw [range_comp, show range ⇑Φ.symm = univ from Φ.symm.surjective.range_eq, image_univ, hrange]
  have hd' : ∀ p, Injective (mfderiv (𝓡 2) (𝓡 3) (ι ∘ Φ.symm) p) := fun p => by
    rw [mfderiv_comp p (hι.mdifferentiable (by simp) _)
      (Φ.symm.contMDiff.mdifferentiable (by simp) p)]
    refine (hd _).comp ?_
    rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) p).injective
  obtain ⟨u, hu, hui, hu0, -, -⟩ := FloerAnalysis.MOV.exists_surfaceCollar h hι' hemb' hd' hr'
  have hzl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z.symm := fun x =>
    ⟨⟨z.symm.toPartialEquiv, z.open_target, z.open_source, hz', hz⟩, ht.ge (mem_univ x),
      fun _ _ => rfl⟩
  have hzi : Injective z.symm := injOn_univ.1 (ht ▸ z.symm.injOn)
  let φ : EuclideanSpace ℝ (Fin 3) → M := u ∘ Prod.map (Φ ∘ z.symm) id ∘ spaceDiffeomorph
  have hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := fun v =>
    ((spaceDiffeomorph.isLocalDiffeomorph v).comp _ _
      (((hzl _).comp _ _ (Φ.isLocalDiffeomorph _)).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _))).comp _ _ (hu _)
  have hφi : Injective φ := hui.comp (((Φ.injective.comp hzi).prodMap injective_id).comp
    spaceDiffeomorph.injective)
  obtain ⟨c, hc, hct, hcs, hcv⟩ := Bridge.Stable.exists_chart_of_isLocalDiffeomorph hφ hφi
  have hιu : ∀ x, ι x = u (Φ x, 0) := fun x =>
    ((hu0 (Φ x)).trans (congrArg ι (Φ.symm_apply_apply x))).symm
  have hx : ∀ x ∈ z.source, φ (spaceCoord.symm (z x, 0)) = ι x := fun x hx =>
    (congrArg (fun y => u (Φ y, 0)) (z.left_inv hx)).trans (hιu x).symm
  refine ⟨c, hc, hct, fun x => ⟨?_, fun hxz => ?_⟩⟩
  · rw [hcs]
    refine ⟨fun ⟨v, hv⟩ => ?_, fun hxz => ⟨_, hx x hxz⟩⟩
    have h1 := congrArg Prod.fst (hui (hv.trans (hιu x)))
    exact Φ.injective h1 ▸ z.map_target (ht.ge (mem_univ _))
  · have h1 : c (ι x) = !₂[(z x).re, (z x).im, 0] := by
      rw [← hx x hxz, ← hcv]
      exact c.right_inv (hct.ge (mem_univ _))
    simp [h1, EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]

end FurtherTheory.FloerNaturality.Placement

end
