import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.HeegaardFloer.Conjugation.Surface
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Published2.CappedDiagram

/-!
# Capped balanced diagrams

The proofs cap off an open piece of the surface of a balanced diagram, as large as one likes, with a
single connected cap that holds the basepoint. This is an official capping of that piece when the cap
is a disc. In general the cap may join several boundary circles and have genus; for the diagram of the
shell with two parallel circles it is never a disc (`compl_target_ne_disc_shell`).

## Main results

* `Published2.Links.CappedDiagram.isCapping_cappedDiagram_iff`
-/

open Set Topology TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CappedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {D : Sutured.BalancedDiagram γ} {K : Set D.Surface}
  (C : D.Capping K)

/-- The piece of the surface that is capped off. -/
def piece : Opens D.Surface := ⟨C.map.source, C.map.open_source⟩

/-- The capping keeps the orientation. -/
theorem det_pos {x : D.Surface} (hx : x ∈ C.map.source) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map x : ℂ →L[ℝ] ℂ).det := by
  have hf := (C.isCapOff.mdifferentiableOn x hx).mdifferentiableAt (C.map.open_source.mem_nhds hx)
  have hg := (C.isCapOff.mdifferentiableOn_symm _ (C.map.map_source hx)).mdifferentiableAt
    (C.map.open_target.mem_nhds (C.map.map_source hx))
  have hfR := HeegaardFloer.Conjugation.hasMFDerivAt_real hf
  have hgR := HeegaardFloer.Conjugation.hasMFDerivAt_real hg
  have h := FloerAnalysis.det_mfderiv_comp hgR.mdifferentiableAt hfR.mdifferentiableAt
  have he : C.map.symm ∘ C.map =ᶠ[𝓝 x] id := by
    filter_upwards [C.map.open_source.mem_nhds hx] with y hy using C.map.left_inv hy
  rw [he.mfderiv_eq, mfderiv_id] at h
  have h1 : (1 : ℝ) = _ := (show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id) ▸ h
  rw [hfR.mfderiv] at h1 ⊢
  refine FloerAnalysis.det_restrictScalars_pos _ fun h0 => ?_
  have hL : (mfderiv 𝓘(ℂ) 𝓘(ℂ) C.map x : ℂ →L[ℂ] ℂ) = 0 := ContinuousLinearMap.ext_ring h0
  have h2 : ((mfderiv 𝓘(ℂ) 𝓘(ℂ) C.map x : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det = 0 := by
    rw [hL]
    exact LinearMap.det_zero'' (R := ℝ) (M := ℂ)
  exact one_ne_zero (h1.trans (mul_eq_zero_of_right _ h2))

/-- **Capped diagrams.** The capped diagram of the proofs is an official capping of its piece of the
balanced diagram exactly when its cap is a closed disc about the basepoint. The proofs allow any
connected cap. -/
theorem isCapping_cappedDiagram_iff (h : 0 < D.size) :
    IsCapping (S := piece C) (fun i θ => ⟨D.lower i θ, C.lower_mem_source i (mem_range_self θ)⟩)
      (fun j θ => ⟨D.upper j θ, C.upper_mem_source j (mem_range_self θ)⟩)
      (FarFloer.Based.cappedDiagram C h).lower (FarFloer.Based.cappedDiagram C h).upper
      (FarFloer.Based.cappedDiagram C h).w (fun x => C.map x) ↔
    ∃ c : ℂ → C.Closed, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c ∧ c 0 = C.base ∧
      C.map.targetᶜ = c '' closedBall 0 1 := by
  have hr : range (fun x : piece C => C.map x) = C.map.target := by
    rw [← C.map.image_source_eq_target, image_eq_range]; rfl
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : piece C → D.Surface) :=
    contMDiff_subtype_val
  constructor
  · intro hcap
    obtain ⟨c, hc, -, hce⟩ := hcap.exists_discs
    refine ⟨c 0, (hc 0).1, (hc 0).2, ?_⟩
    rw [← hr, hce]
    exact iSup_unique (ι := Fin 1) (f := fun m => c m '' closedBall 0 1)
  · rintro ⟨c, hcs, hc0, hce⟩
    refine ⟨C.compactSpace, C.connectedSpace, C.map.isOpenEmbedding_restrict,
      C.isCapOff.contMDiffOn.1.comp_contMDiff hc fun x => x.2, fun x _ => ?_, rfl, rfl,
      fun _ => c, fun m => ⟨hcs, ?_⟩, fun m m' hm => (hm (Subsingleton.elim m m')).elim, ?_⟩
    · have hf := ((C.isCapOff.contMDiffOn.1 x x.2).contMDiffAt
        (C.map.open_source.mem_nhds x.2)).mdifferentiableAt (by simp)
      have hv : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : piece C → D.Surface) x :
          ℂ →L[ℝ] ℂ).det = 1 := by
        rw [Manifold.mfderiv_opens_subtype_val]
        exact LinearMap.det_id
      refine ((det_pos C x.2).trans_eq (mul_one _).symm).trans_eq ?_
      rw [← hv]
      exact (FloerAnalysis.det_mfderiv_comp hf (hc.mdifferentiable (by simp) x)).symm
    · rw [Subsingleton.elim m 0]
      exact hc0
    · rw [hr, hce]
      exact (iUnion_const _).symm

end Published2.Links.CappedDiagram
