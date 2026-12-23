/-
The disc theorem on a based surface.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.MovedHandles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnBase

/-!
# Discs on a based surface

Holomorphic coordinates of two Riemann surfaces that are read on one based surface give two discs
off the basepoint.  An isotopy with the basepoint at rest carries the one to the other.

## Main results

* `FurtherProofs.FloerNaturality.preservesAt_symm_of_mem_maximalAtlas`: holomorphic coordinates
  preserve the orientation.
* `FurtherProofs.FloerNaturality.BasedSurface.IsReadOn.exists_plane`: the disc of a coordinate
  lies in a smooth plane.
* `FurtherProofs.FloerNaturality.exists_isTrivial_disc`: the disc theorem.
-/

open Set Metric Function Module Canon FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

omit [RiemannSurface S] in
/-- Holomorphic coordinates preserve the orientation. -/
theorem preservesAt_symm_of_mem_maximalAtlas [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : Complex.orthonormalBasisOneI.repr.symm v ∈ φ.target) :
    (Manifold.Orientation.euclidean 2).PreservesAt o
      (φ.symm ∘ Complex.orthonormalBasisOneI.repr.symm) v := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hv : L v ∈ φ.target := hv
  have hs := contMDiffOn_symm_of_mem_maximalAtlas hφ
  have hd := ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
    (φ.open_target.mem_nhds hv)).mdifferentiableAt (by simp)
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (L v)
  have hDI : D Complex.I = Complex.I * D 1 := by
    have := Stab.mfderiv_mul_I φ.symm hs hv 1
    rwa [mul_one] at this
  have hD1 : D 1 ≠ 0 := fun h => one_ne_zero (α := ℂ)
    ((Stab.bijective_mfderiv φ.symm hs (contMDiffOn_of_mem_maximalAtlas hφ) hv).1
      (h.trans (map_zero D).symm))
  have hL : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) L v (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    L.hasFDerivAt.hasMFDerivAt
  have he := (hd.hasMFDerivAt.comp v hL).mfderiv
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    Complex.finrank_real_complex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis Complex.basisOneI ?_
    (ho _) ?_
  · exact (Basis.orientation_reindex _ _).symm
  · have e (i : Fin 2) : (fun i => (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (φ.symm ∘ L) v :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) i =
          D (Complex.basisOneI i) := by
      show (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (φ.symm ∘ L) v : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) _ = _
      rw [he]
      refine congrArg D ?_
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (Complex.orthonormalBasisOneI.repr_symm_single i).trans (by simp)
    refine lt_of_lt_of_eq ?_ (congrArg Complex.basisOneI.det (funext e)).symm
    rw [Basis.det_apply, Matrix.det_fin_two]
    simpa [Basis.toMatrix_apply, hDI, Complex.normSq_apply] using Complex.normSq_pos.2 hD1

/-- The disc of a holomorphic coordinate off the basepoint lies in a smooth plane off it. -/
theorem BasedSurface.IsReadOn.exists_plane {e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {w : S}
    (he : F.IsReadOn w e) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hφt : closedBall 0 1 ⊆ φ.target)
    (hw : w ∉ φ.symm '' closedBall 0 1) :
    ∃ T : EuclideanSpace ℝ (Fin 2) → F, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T ∧ Injective T ∧
      F.point ∉ range T ∧
      (Manifold.Orientation.euclidean 2).Preserves (.ofOther F.surface.orientation) T ∧
        ∀ v ∈ closedBall (0 : ℂ) 1, T (Complex.orthonormalBasisOneI.repr v) = e (φ.symm v) := by
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' {w}ᶜ) :=
    φ.symm.isOpen_inter_preimage isClosed_singleton.isOpen_compl
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO
    fun v hv => ⟨hφt hv, fun h => hw ⟨v, hv, h⟩⟩
  rw [thickening_closedBall hδ zero_le_one] at hsub
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, hψσ, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one (lt_add_of_pos_left 1 hδ)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let Ψ : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := ψ
      invFun := σ
      source := univ
      target := ball 0 (δ + 1)
      map_source' := fun v _ => mem_ball_zero_iff.2 (hψb v)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hσψ v
      right_inv' := fun v hv => hψσ v (mem_ball_zero_iff.1 hv)
      open_source := isOpen_univ
      open_target := isOpen_ball
      continuousOn_toFun := hψ.continuous.continuousOn
      continuousOn_invFun := hσ.continuousOn }
  have hφ' := mem_maximalAtlas_real hφ
  have hmem : ∀ v, ψ v ∈ φ.target ∩ φ.symm ⁻¹' {w}ᶜ := fun v =>
    hsub (mem_ball_zero_iff.2 (hψb v))
  have hT : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e ∘ φ.symm ∘ ψ ∘ L) := fun v =>
    (((L.toDiffeomorph.isLocalDiffeomorph v).comp _ _
      (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn Ψ hψ.contMDiff.contMDiffOn
        hσ.contMDiffOn (mem_univ _))).comp _ _
      (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn φ.symm
        (contMDiffOn_symm_of_mem_maximalAtlas hφ') (contMDiffOn_of_mem_maximalAtlas hφ')
          (hmem _).1)).comp _ _ (e.isLocalDiffeomorph _)
  refine ⟨_, hT, ?_, ?_, ?_, fun v hv => ?_⟩
  · exact e.injective.comp fun x y h => L.injective (Ψ.injOn (mem_univ _) (mem_univ _)
      (φ.symm.injOn (hmem _).1 (hmem _).1 h))
  · rintro ⟨v, hv⟩
    exact (hmem (L v)).2 (e.injective (hv.trans he.map_point.symm))
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
    obtain ⟨o, ho, hdo⟩ := he.exists_preserves
    have h0 : L 0 ∈ φ.target := hφt (by simp)
    have hφd := ((contMDiffOn_symm_of_mem_maximalAtlas hφ').contMDiffAt
      (φ.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
    have h := Manifold.Orientation.PreservesAt.comp (f := φ.symm ∘ L) (x := 0)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hdo _)
      (preservesAt_symm_of_mem_maximalAtlas ho hφ h0) (e.mdifferentiable (by simp) _)
      (hφd.comp 0 (L.toDiffeomorph.mdifferentiable (by simp) 0))
    refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x => ?_
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_univ (fun x _ => hT x) (mem_univ 0) (h.congr_of_eventuallyEq ?_)
      (mem_univ x)
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (L 0) one_pos)] with v hv
    rw [map_zero] at hv
    exact congrArg (e ∘ φ.symm) (hψ1 _ (mem_closedBall_zero_iff.1 hv)).symm
  · exact congrArg (e ∘ φ.symm) ((congrArg ψ (L.apply_symm_apply v)).trans
      (hψ1 _ (mem_closedBall_zero_iff.1 hv)))

/-- **The disc theorem on a based surface.** -/
theorem exists_isTrivial_disc {e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d : T ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {w : S}
    {z : T} (he : F.IsReadOn w e) (hd : F.IsReadOn z d) {φ : OpenPartialHomeomorph S ℂ}
    {χ : OpenPartialHomeomorph T ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) (hφt : closedBall 0 1 ⊆ φ.target)
    (hχt : closedBall 0 1 ⊆ χ.target) (hw : w ∉ φ.symm '' closedBall 0 1)
    (hz : z ∉ χ.symm '' closedBall 0 1) :
    ∃ g : Diffeo F F, g.IsTrivial ∧
      ∀ v ∈ closedBall (0 : ℂ) 1, g (d (χ.symm v)) = e (φ.symm v) := by
  obtain ⟨T₁, h₁, hi₁, hp₁, ho₁, hT₁⟩ := he.exists_plane hφ hφt hw
  obtain ⟨T₂, h₂, hi₂, hp₂, ho₂, hT₂⟩ := hd.exists_plane hχ hχt hz
  have hU : IsOpen ({F.point}ᶜ : Set F) := isClosed_singleton.isOpen_compl
  have hUc : IsPreconnected ({F.point}ᶜ : Set F) := by
    rw [compl_eq_univ_sdiff]
    exact BasedSurface.isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ _
  obtain ⟨g, hg, ⟨K, -, hK, hgK⟩, hgT⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (.ofOther F.surface.orientation) hU hUc (fun _ _ => BoundarylessManifold.isInteriorPoint) h₁
    hi₁ ho₁ (fun v h => hp₁ ⟨v, h⟩) h₂ hi₂ ho₂ (fun v h => hp₂ ⟨v, h⟩)
  let m : Diffeo F F := ⟨g, (Manifold.Orientation.preserves_toOther_iff
    (.ofOther F.surface.orientation) (.ofOther F.surface.orientation) g).2 (hg _),
      hgK _ fun h => hK h rfl⟩
  obtain ⟨f, hf, hfm⟩ := BasedSurface.exists_isIsotopicToIdIn_disc hU hUc m h₁ hi₁
    (range_subset_iff.2 fun v h => hp₁ ⟨v, h⟩) (range_subset_iff.2 fun v h => hp₁ ⟨v, g.injective
      (h.trans m.map_point.symm)⟩) 1
  obtain ⟨k, rfl, hk⟩ := BasedSurface.exists_diffeo_of_isIsotopicToIdIn hf fun h => h rfl
  refine ⟨k, hk, fun v hv => ?_⟩
  have hv' : Complex.orthonormalBasisOneI.repr v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
  rw [← hT₁ v hv, ← hT₂ v hv, ← hfm _ hv', ← hgT _ hv']

end FurtherProofs.FloerNaturality
