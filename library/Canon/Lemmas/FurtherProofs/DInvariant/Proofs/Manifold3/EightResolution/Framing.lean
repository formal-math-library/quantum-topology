import Canon.Lemmas.Manifold3.EightResolution.Step
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.FramedSpin
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UrysohnsLemma

/-!
# A framing of the resolution

A manifold glued from an oriented framed manifold and a plane along the change of coordinates of
the resolution is framed.  On the overlap the old framing is, in the coordinates of the plane, a
field of linear maps `g (σ p) ∘ J p`, with `σ` the change of coordinates and `J` its Jacobian;
the field `g (s σ p) ∘ D s p`, where `D` joins the identity to `J` through matrices of
determinant one, joins it to a constant, and a cut-off function extends it over the plane.  So
every stage is framed.

## Main results

* `FurtherProofs.DInvariant.Manifold3.EightResolution.exists_framing_glue`: the gluing step.
* `FurtherProofs.DInvariant.Manifold3.EightResolution.Stage.IsFramed`, `Stage.isFramed_baseStage`,
  `Stage.isFramed_step`: every stage is framed.
-/

open Set Topology Filter Function Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open FurtherProofs.DInvariant

namespace EightResolution

open _root_.Manifold3.EightResolution

/-- The elementary matrix `(u, v) ↦ (u + x v, v)`. -/
def upperShear (x : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ + x • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- The elementary matrix `(u, v) ↦ (u, v + y u)`. -/
def lowerShear (y : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ ℂ + y • ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- A path of matrices of determinant one from the identity to the Jacobian of the change of
coordinates. -/
def jacobianPath (s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (upperShear ((s : ℂ) * ((2 * p.1 * p.2 - 1) * -(p.1 ^ 2)))).comp
    ((lowerShear ((s : ℂ) * -(p.1 ^ 2)⁻¹)).comp (upperShear ((s : ℂ) * p.1 ^ 2)))

/-- The path starts at the identity. -/
theorem jacobianPath_zero (p : ℂ × ℂ) : jacobianPath 0 p = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  ext <;> simp [jacobianPath, upperShear, lowerShear]

/-- The path ends at the Jacobian. -/
theorem jacobianPath_one {p : ℂ × ℂ} (h : p.1 ≠ 0) : jacobianPath 1 p = blowupDeriv p := by
  ext <;> simp [jacobianPath, upperShear, lowerShear, blowupDeriv] <;> field_simp
  all_goals ring_nf
  all_goals simp

/-- The matrices of the path have determinant one. -/
theorem det_jacobianPath (s : ℝ) (p : ℂ × ℂ) : (jacobianPath s p).det = 1 := by
  have hu : ∀ x : ℂ, LinearMap.det (upperShear x : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) = 1 := fun x => by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℂ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, upperShear]
  have hl : ∀ y : ℂ, LinearMap.det (lowerShear y : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) = 1 := fun y => by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℂ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, lowerShear]
  change LinearMap.det ((upperShear _ : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ).comp
    ((lowerShear _ : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ).comp (upperShear _ : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ))) = 1
  rw [LinearMap.det_comp, LinearMap.det_comp, hu, hl, hu, one_mul, one_mul]

/-- The differential of the coordinate map of the plane. -/
def coordDeriv (p : Plane) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ :=
  mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) Plane.coe p

/-- The differential of the coordinate map is positive. -/
theorem mapsOrientation_coordDeriv (p : Plane) :
    Manifold.MapsOrientation Plane.orientation Plane.standard p (coordDeriv p) := by
  obtain ⟨A, hA, hAo⟩ := Plane.preserves_coe p
  exact ⟨A, hA, hAo⟩

/-- The differential of the coordinate map is continuous on the tangent bundle. -/
theorem continuous_coordDeriv :
    Continuous fun v : TangentBundle (𝓡∂ 4) Plane => coordDeriv v.proj v.2 :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).continuous).comp
    ((Plane.contMDiff_coe.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_tangentMap le_rfl)

/-- The map from coordinates to points preserves orientation. -/
theorem preserves_mk :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) Plane.standard).Preserves Plane.orientation
      Plane.mk := fun q => by
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := Plane.coe) (Plane.preserves_coe _) ?_
    ((Plane.contMDiff_coe _).mdifferentiableAt (by simp))
    ((Plane.contMDiff_mk _).mdifferentiableAt (by simp))
  exact Manifold.Orientation.preservesAt_id _ q

/-- **Gluing a plane to a framed manifold.**  If a plane is glued to a framed manifold along the
change of coordinates followed by an orientation preserving parametrisation `e`, the glued
manifold is framed. -/
theorem exists_framing_glue {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (D : Manifold.OpenGluing Plane X) (hD : D.IsSmooth (𝓡∂ 4) ∞)
    [IsManifold (𝓡∂ 4) ∞ D.Space] [NormalSpace D.Space] (e : ℂ × ℂ → X)
    (he : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ fun p : Plane => e (Plane.coe p))
    (hU : ∀ x, x ∈ D.U ↔ (Plane.coe x).1 ≠ 0)
    (hσ : ∀ x, D.σ x = e (blowup (Plane.coe x)))
    {o : Manifold.Orientation (𝓡∂ 4) X} {oS : Manifold.Orientation (𝓡∂ 4) D.Space}
    (heo : Plane.orientation.Preserves o fun p => e (Plane.coe p))
    (hl : Plane.orientation.Preserves oS D.inl) (hr : o.Preserves oS D.inr)
    {A : X → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ}
    (hA : Manifold.IsPositiveFraming o Plane.standard A) :
    ∃ A' : D.Space → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ,
      Manifold.IsPositiveFraming oS Plane.standard A' := by
  classical
  have hel : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e q := fun q =>
    IsLocalDiffeomorphAt.comp (f := Plane.mk) (g := fun p : Plane => e (Plane.coe p)) _ _
      (Plane.diffeomorph.symm.isLocalDiffeomorph q) (he _)
  have hem : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e := fun q => (hel q).contMDiffAt
  have heo' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) Plane.standard).Preserves o e := fun q =>
    Manifold.Orientation.PreservesAt.comp (g := fun p : Plane => e (Plane.coe p)) (f := Plane.mk)
      (heo _) (preserves_mk q) ((he _).contMDiffAt.mdifferentiableAt (by simp))
      ((Plane.contMDiff_mk _).mdifferentiableAt (by simp))
  -- the old framing in the coordinates of the end
  let g : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun q =>
    (A (e q)).comp (show ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) e q)
  have hgdet : ∀ q, 0 < (g q).det := fun q => ((hA.1 (e q)).comp_mfderiv (heo' q)).det_pos
  have hgc : Continuous g := continuous_clm_apply.2 fun w => by
    have h2 : Continuous fun q : ℂ × ℂ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm (q, w)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (hA.2.comp ((hem.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_tangentMap
      le_rfl)).comp h2
  -- a cut-off function
  have hcl : IsClosed (range D.inl)ᶜ := D.isOpenEmbedding_inl.isOpen_range.isClosed_compl
  have hcr : IsClosed (range D.inr)ᶜ := D.isOpenEmbedding_inr.isOpen_range.isClosed_compl
  have hdisj : Disjoint (range D.inr)ᶜ (range D.inl)ᶜ := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨a | b, rfl⟩ := D.surjective_proj x
    · exact hx' ⟨a, rfl⟩
    · exact hx ⟨b, rfl⟩
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed hcr hcl hdisj
  let ψ : D.Space → ℝ := fun x => max 0 (min 1 (2 * φ x - 1 / 2))
  have hψc : Continuous ψ :=
    continuous_const.max (continuous_const.min ((continuous_const.mul φ.continuous).sub
      continuous_const))
  have hψ0 : ∀ x, φ x < 1 / 4 → ψ x = 0 := fun x hx =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hψ1 : ∀ x, 3 / 4 < φ x → ψ x = 1 := fun x hx => by
    simp only [ψ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  -- the field on the new plane
  let K : Plane → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun p =>
    (g ((ψ (D.inl p) : ℂ) • blowup (Plane.coe p))).comp
      ((jacobianPath (ψ (D.inl p)) (Plane.coe p)).restrictScalars ℝ)
  have hKdet : ∀ p, 0 < (K p).det := fun p => by
    change 0 < LinearMap.det ((g _ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp _)
    rw [LinearMap.det_comp]
    exact mul_pos (hgdet _) (det_restrictScalars_pos _ (by rw [det_jacobianPath]; exact one_ne_zero))
  have hKc : Continuous K := by
    have hψl : Continuous fun p : Plane => ψ (D.inl p) := hψc.comp D.continuous_inl
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : (Plane.coe p).1 = 0
    · have h0 : φ (D.inl p) < 1 / 4 := by
        rw [show φ (D.inl p) = 0 from hφ0 ?_]
        · norm_num
        · rintro ⟨y, hy⟩
          exact ((hU p).1 (D.inl_eq_inr_iff.1 hy.symm).1) hp
      have hev : ∀ᶠ z in 𝓝 p, φ (D.inl z) < 1 / 4 :=
        (φ.continuous.comp D.continuous_inl).continuousAt.eventually_lt_const h0
      refine continuousAt_const.congr (f := fun _ => g 0) ?_
      filter_upwards [hev] with z hz
      simp only [K, hψ0 _ hz, Complex.ofReal_zero, zero_smul, jacobianPath_zero]
      ext <;> rfl
    · refine ContinuousAt.clm_comp (g := fun p => g ((ψ (D.inl p) : ℂ) • blowup (Plane.coe p)))
        (f := fun p => (jacobianPath (ψ (D.inl p)) (Plane.coe p)).restrictScalars ℝ) ?_ ?_
      · refine hgc.continuousAt.comp ((Complex.continuous_ofReal.comp hψl).continuousAt.smul ?_)
        exact (contDiffAt_blowup hp).continuousAt.comp Plane.continuous_coe.continuousAt
      · refine continuousAt_clm_apply.2 fun w => ?_
        have ha : ContinuousAt (fun p : Plane => (Plane.coe p).1) p :=
          (continuous_fst.comp Plane.continuous_coe).continuousAt
        have hb : ContinuousAt (fun p : Plane => (Plane.coe p).2) p :=
          (continuous_snd.comp Plane.continuous_coe).continuousAt
        have hs : ContinuousAt (fun p : Plane => (ψ (D.inl p) : ℂ)) p :=
          (Complex.continuous_ofReal.comp hψl).continuousAt
        simp only [jacobianPath, upperShear, lowerShear, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
          add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_apply]
        fun_prop (disch := exact pow_ne_zero 2 hp)
  -- the differentials of the two inclusions
  have hdl : ∀ p : Plane, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ D.inl p :=
    fun p => Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD p
  have hdr : ∀ y : X, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ D.inr y :=
    fun y => Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD y
  let dl : Plane → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun p =>
    ((hdl p).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap
  let dr : X → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun y =>
    ((hdr y).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap
  have dl_apply : ∀ (p : Plane) (v : EuclideanSpace ℝ (Fin 4)),
      dl p (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡∂ 4) (𝓡∂ 4) D.inl p v) = v :=
    fun p v => ((hdl p).mfderivToContinuousLinearEquiv (by simp)).symm_apply_apply v
  have dr_apply : ∀ (y : X) (v : EuclideanSpace ℝ (Fin 4)),
      dr y (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡∂ 4) (𝓡∂ 4) D.inr y v) = v :=
    fun y v => ((hdr y).mfderivToContinuousLinearEquiv (by simp)).symm_apply_apply v
  let A' : D.Space → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ := fun x =>
    Sum.elim (fun p => ((K p).comp (coordDeriv p)).comp (dl p))
      (fun y => (A y.1).comp (dr y.1)) x.val
  have hl' : ∀ p, A' (D.inl p) = ((K p).comp (coordDeriv p)).comp (dl p) := fun p => rfl
  have hr' : ∀ y, y ∉ D.V → A' (D.inr y) = (A y).comp (dr y) := fun y hy => by
    rw [D.inr_of_notMem hy]
    rfl
  refine ⟨A', ?_, ?_⟩
  · intro x
    obtain ⟨⟨p⟩ | ⟨y, hy⟩⟩ := x
    · exact ((mapsOrientation_coordDeriv _).postcomp_of_det_pos (hKdet _)).comp_symm (hl _)
        (dl_apply _)
    · have h := (hA.1 y).comp_symm (hr y) (D := dr y) (dr_apply y)
      rw [← hr' y hy] at h
      rwa [D.inr_of_notMem hy] at h
  · refine continuous_iff_continuousAt.2 fun v => ?_
    obtain ⟨p | y, hpy⟩ := D.surjective_proj v.proj
    · refine Manifold.IsLocalDiffeomorphAt.continuousAt_of_comp_tangentMap (hdl p) (by simp) (fun u _ => ?_) hpy.symm
      refine ((hKc.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 4))
        (TangentSpace (𝓡∂ 4)))).clm_apply continuous_coordDeriv).continuousAt.congr
        (Eventually.of_forall fun u' => ?_)
      change K u'.proj (coordDeriv u'.proj u'.2) =
        A' (D.inl u'.proj) (mfderiv (𝓡∂ 4) (𝓡∂ 4) D.inl u'.proj u'.2)
      rw [hl']
      exact (congrArg (fun z => K u'.proj (coordDeriv u'.proj z)) (dl_apply u'.proj u'.2)).symm
    by_cases hy : y ∈ D.V
    · have h2 : D.inl (D.τ y) = v.proj := by
        rw [← D.inr_of_mem hy]
        exact hpy
      refine Manifold.IsLocalDiffeomorphAt.continuousAt_of_comp_tangentMap (hdl (D.τ y)) (by simp) (fun u _ => ?_) h2.symm
      refine ((hKc.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 4))
        (TangentSpace (𝓡∂ 4)))).clm_apply continuous_coordDeriv).continuousAt.congr
        (Eventually.of_forall fun u' => ?_)
      change K u'.proj (coordDeriv u'.proj u'.2) =
        A' (D.inl u'.proj) (mfderiv (𝓡∂ 4) (𝓡∂ 4) D.inl u'.proj u'.2)
      rw [hl']
      exact (congrArg (fun z => K u'.proj (coordDeriv u'.proj z)) (dl_apply u'.proj u'.2)).symm
    -- near an old point outside the overlap the framing is the old one
    refine Manifold.IsLocalDiffeomorphAt.continuousAt_of_comp_tangentMap (hdr y) (by simp) (fun u hu => ?_) hpy.symm
    have hout : D.inr y ∉ range D.inl := by
      rintro ⟨p, hp⟩
      obtain ⟨hpU, rfl⟩ := D.inl_eq_inr_iff.1 hp
      exact hy (D.σ_mem p hpU)
    have h1 : 3 / 4 < φ (D.inr y) := by
      rw [show φ (D.inr y) = 1 from hφ1 hout]
      norm_num
    have hev : ∀ᶠ u' : TangentBundle (𝓡∂ 4) X in 𝓝 u, 3 / 4 < φ (D.inr u'.proj) := by
      refine ((φ.continuous.comp D.continuous_inr).comp
        (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 4))
          (TangentSpace (𝓡∂ 4)))).continuousAt.eventually_const_lt ?_
      change 3 / 4 < φ (D.inr u.proj)
      rwa [hu]
    refine hA.2.continuousAt.congr ?_
    filter_upwards [hev] with u' hu'
    obtain ⟨z, w⟩ := u'
    change A z w = A' (D.inr z) (mfderiv (𝓡∂ 4) (𝓡∂ 4) D.inr z w)
    change 3 / 4 < φ (D.inr z) at hu'
    by_cases hzV : z ∈ D.V
    swap
    · rw [hr' z hzV]
      exact (congrArg (A z) (dr_apply z w)).symm
    obtain ⟨p, hpU, rfl⟩ : ∃ p ∈ D.U, D.σ p = z := ⟨D.τ z, D.τ_mem z hzV, D.σ_τ z hzV⟩
    have hp1 : (Plane.coe p).1 ≠ 0 := (hU p).1 hpU
    have hψp : ψ (D.inl p) = 1 := hψ1 _ (by rw [← D.inr_σ hpU]; exact hu')
    -- the differentials of the gluing map
    have hσd : HasMFDerivAt (𝓡∂ 4) (𝓡∂ 4) D.σ p
        ((show ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
            mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) e (blowup (Plane.coe p))).comp
          (((blowupDeriv (Plane.coe p)).restrictScalars ℝ).comp (coordDeriv p))) := by
      rw [show D.σ = e ∘ (blowup ∘ Plane.coe) from funext hσ]
      exact ((hel _).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_blowup hp1).restrictScalars ℝ)).comp p
          (((Plane.contMDiff_coe p).mdifferentiableAt (by simp)).hasMFDerivAt))
    have hbij : Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) D.σ p) := by
      rw [show D.σ = fun x => e (blowup (Plane.coe x)) from funext hσ]
      exact (IsLocalDiffeomorphAt.comp (g := fun x : Plane => e (Plane.coe x)) _ _
        (isLocalDiffeomorphAt_blowup hp1) (he _)).bijective_mfderiv (by simp)
    obtain ⟨w', rfl⟩ := hbij.surjective w
    have hchain : mfderiv (𝓡∂ 4) (𝓡∂ 4) D.inl p w' =
        mfderiv (𝓡∂ 4) (𝓡∂ 4) D.inr (D.σ p) (mfderiv (𝓡∂ 4) (𝓡∂ 4) D.σ p w') := by
      have hev' : D.inl =ᶠ[𝓝 p] D.inr ∘ D.σ :=
        (D.inr_σ_eventuallyEq hpU).mono fun z hz => hz.symm
      rw [hev'.mfderiv_eq, mfderiv_comp p ((hdr _).contMDiffAt.mdifferentiableAt (by simp))
        hσd.mdifferentiableAt]
      rfl
    have hA'eq : A' (D.inr (D.σ p)) = ((K p).comp (coordDeriv p)).comp (dl p) := by
      rw [D.inr_σ hpU]
      rfl
    rw [hA'eq]
    change A (D.σ p) (mfderiv (𝓡∂ 4) (𝓡∂ 4) D.σ p w') = K p (coordDeriv p
      (dl p (mfderiv (𝓡∂ 4) (𝓡∂ 4) D.inr (D.σ p) (mfderiv (𝓡∂ 4) (𝓡∂ 4) D.σ p w'))))
    rw [← hchain]
    refine Eq.trans ?_ (congrArg (fun z => K p (coordDeriv p z)) (dl_apply p w')).symm
    have hK : K p = (g (blowup (Plane.coe p))).comp
        ((blowupDeriv (Plane.coe p)).restrictScalars ℝ) := by
      simp only [K]
      rw [hψp, Complex.ofReal_one, one_smul, jacobianPath_one hp1]
    rw [hσd.mfderiv, hK, hσ p]
    rfl

/-- A topological manifold that is Hausdorff with a countable basis is normal. -/
theorem normalSpace_of_charted (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 4) X] : NormalSpace X := by
  have : LocallyCompactSpace (EuclideanHalfSpace 4) :=
    (isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0) :
      IsClosed {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 0}).locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 4) X
  infer_instance

namespace Stage

/-- A stage is framed. -/
def IsFramed (S : Stage) : Prop :=
  ∃ A : S.carrier → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ,
    Manifold.IsPositiveFraming S.orientation Plane.standard A

/-- The first stage is framed. -/
theorem isFramed_baseStage : IsFramed baseStage := by
  have : NormalSpace Ruled := normalSpace_of_charted Ruled
  exact exists_framing_glue ruledGluing isSmooth_ruledGluing Plane.mk
    (Diffeomorph.refl (𝓡∂ 4) Plane ∞).isLocalDiffeomorph (fun _ => mem_ruledGluing_U)
    (fun _ => rfl) (fun p => Manifold.Orientation.preservesAt_id _ p) Ruled.preserves_inl
    Ruled.preserves_inr ⟨mapsOrientation_coordDeriv, continuous_coordDeriv⟩

/-- A prolonged framed stage is framed. -/
theorem isFramed_step {S : Stage} {i : Fin 3} (hi : S.m i < bound i) (hS : IsFramed S) :
    IsFramed (S.step hi) := by
  obtain ⟨A, hA⟩ := hS
  have : NormalSpace (S.Extended i) := normalSpace_of_charted _
  exact exists_framing_glue (S.gluing i) (S.isSmooth_gluing i) (S.arm i)
    (S.isLocalDiffeomorph_arm i) (fun _ => S.mem_gluing_U i) (S.gluing_σ i) (S.preserves_arm i)
    (S.preserves_newPlane i) (S.preserves_old i) hA

end Stage

end EightResolution

end FurtherProofs.DInvariant.Manifold3
