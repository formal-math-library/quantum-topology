/-
Straightening a diffeomorphism of Riemann surfaces at a point.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Straightening at a point

A diffeomorphism of Riemann surfaces with positive Jacobian at a point becomes, after a
diffeomorphism supported near the image point, the translation between the preferred charts on a
small disc.

## Main results

* `FloerTheory.AbsoluteGrading.exists_straighten`: the correction.

## Main definitions

* `FloerTheory.AbsoluteGrading.chartBall x R`: the plane as the chart disc of radius `R` at `x`.
-/

open Set Function Metric Topology Filter OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The plane squeezed onto the disc of radius `R` of `ℂ`. -/
def squeeze (R : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  univBall (0 : ℂ) R (Complex.orthonormalBasisOneI.repr.symm v)

/-- The inverse of the squeeze. -/
def unsqueeze (R : ℝ) (y : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr ((univBall (0 : ℂ) R).symm y)

/-- The properties of the squeeze. -/
theorem squeeze_spec {R : ℝ} (hR : 0 < R) :
    squeeze R 0 = 0 ∧ unsqueeze R 0 = 0 ∧ ContDiff ℝ ∞ (squeeze R) ∧
      ContDiffOn ℝ ∞ (unsqueeze R) (ball 0 R) ∧ (∀ v, squeeze R v ∈ ball 0 R) ∧
      (∀ v, unsqueeze R (squeeze R v) = v) ∧ ∀ y ∈ ball 0 R, squeeze R (unsqueeze R y) = y := by
  set L := Complex.orthonormalBasisOneI.repr
  have hsrc : (univBall (0 : ℂ) R).source = univ := univBall_source _ _
  have htgt : (univBall (0 : ℂ) R).target = ball 0 R := univBall_target _ hR
  have h0 : squeeze R 0 = 0 := by simp [squeeze, univBall_apply_zero]
  have hleft : ∀ v, unsqueeze R (squeeze R v) = v := fun v => by
    simp only [unsqueeze, squeeze]
    rw [(univBall (0 : ℂ) R).left_inv (hsrc ▸ mem_univ _), LinearIsometryEquiv.apply_symm_apply]
  refine ⟨h0, ?_, contDiff_univBall.comp L.symm.contDiff,
    L.contDiff.comp_contDiffOn contDiffOn_univBall_symm, fun v => ?_, hleft, fun y hy => ?_⟩
  · simpa [h0] using hleft 0
  · exact htgt ▸ (univBall (0 : ℂ) R).map_source (hsrc ▸ mem_univ _)
  · simp only [unsqueeze, squeeze, LinearIsometryEquiv.symm_apply_apply]
    exact (univBall (0 : ℂ) R).right_inv (htgt ▸ hy)

/-- The plane as the chart disc of radius `R` at `x`. -/
def chartBall {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (x : S) (R : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : S :=
  (chartAt ℂ x).symm (chartAt ℂ x x + squeeze R v)

/-- The chart disc is an embedded plane. -/
theorem chartBall_spec {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {x : S} {R : ℝ} (hR : 0 < R)
    (htgt : ∀ y ∈ ball (0 : ℂ) R, chartAt ℂ x x + y ∈ (chartAt ℂ x).target) :
    Injective (chartBall x R) ∧ IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ (chartBall x R) ∧
      ∀ v, chartAt ℂ x (chartBall x R v) = chartAt ℂ x x + squeeze R v := by
  obtain ⟨-, -, hρ, hσ, hρmem, hσρ, -⟩ := squeeze_spec hR
  set κ := chartAt ℂ x
  set w := κ x
  have hκ : ∀ v, κ (chartBall x R v) = w + squeeze R v := fun v =>
    κ.right_inv (htgt _ (hρmem v))
  refine ⟨fun a b h => ?_, fun v => ?_, hκ⟩
  · have := congrArg κ h
    rw [hκ, hκ, add_right_inj] at this
    rw [← hσρ a, this, hσρ]
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun u => ?_) ?_
  · exact (contMDiffOn_chart_symm.contMDiffAt (κ.open_target.mem_nhds (htgt _ (hρmem u)))).comp u
      ((contDiff_const.add hρ).contMDiff.contMDiffAt)
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (chartBall x R) v :=
    ((contMDiffOn_chart_symm.contMDiffAt (κ.open_target.mem_nhds (htgt _ (hρmem v)))).comp v
      ((contDiff_const.add hρ).contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
  have hiv : chartBall x R v ∈ κ.source := κ.map_target (htgt _ (hρmem v))
  let back : S → EuclideanSpace ℝ (Fin 2) := fun y => unsqueeze R (κ y - w)
  have hb : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) back (chartBall x R v) := by
    refine ((hσ.contDiffAt (isOpen_ball.mem_nhds ?_)).contMDiffAt.comp (chartBall x R v)
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hiv).sub
        contMDiffAt_const)).mdifferentiableAt (by simp)
    show κ (chartBall x R v) - w ∈ ball (0 : ℂ) R
    rw [hκ, add_sub_cancel_left]
    exact hρmem v
  have hcomp : back ∘ chartBall x R = id := funext fun u => by simp [back, hκ, hσρ]
  have h := mfderiv_comp v hb hd
  rw [hcomp, mfderiv_id] at h
  have hinj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartBall x R) v) := fun a b e =>
    (DFunLike.congr_fun h a).trans ((congrArg _ e).trans (DFunLike.congr_fun h b).symm)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartBall x R) v
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- An embedding of a neighbourhood of a closed ball around the origin with positive Jacobian at
the centre agrees on the ball with a diffeomorphism of compact support. -/
theorem exists_diffeomorph_eqOn_closedBall
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {δ : ℝ} (hδ : 0 < δ) (hU : IsOpen U)
    (hδU : closedBall 0 δ ⊆ U) (hfs : ContDiffOn ℝ ∞ f U) (hinjU : InjOn f U)
    (hbijU : ∀ v ∈ U, Bijective (fderiv ℝ f v)) (hfdet : 0 < (fderiv ℝ f 0).det) :
    ∃ (h : EuclideanSpace ℝ (Fin 2) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
      (C : Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact C ∧ (∀ v ∉ C, h v = v) ∧ ∀ v ∈ closedBall 0 δ, h v = f v := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  let fδ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => δ⁻¹ • f (δ • v)
  set Uδ := (fun v : EuclideanSpace ℝ (Fin 2) => δ • v) ⁻¹' U
  have hfd : ∀ v ∈ Uδ, fderiv ℝ fδ v = fderiv ℝ f (δ • v) := fun v hv => by
    show fderiv ℝ (δ⁻¹ • fun w => f (δ • w)) v = _
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul, inv_mul_cancel₀ hδ0,
      one_smul]
  have h0δ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Uδ := by
    simpa [Uδ] using hδU (mem_closedBall_self hδ.le)
  obtain ⟨h, C, hC, hhC, hh⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball (f := fδ)
    (U := Uδ) (hU.preimage (continuous_const_smul δ))
    (fun v hv => hδU (by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_le_of_le_one_right hδ.le hv))
    ((hfs.comp (contDiff_id.const_smul δ).contDiffOn fun v hv => hv).const_smul δ⁻¹)
    (fun a ha b hb e => smul_right_injective _ hδ0
      (hinjU ha hb (smul_right_injective _ (inv_ne_zero hδ0) e)))
    (fun v hv => hfd v hv ▸ hbijU _ hv) (by rw [hfd 0 h0δ, smul_zero]; exact hfdet)
  let M : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ0)
  refine ⟨M.symm.toDiffeomorph.trans (h.trans M.toDiffeomorph),
    (fun v : EuclideanSpace ℝ (Fin 2) => δ • v) '' C, hC.image (continuous_const_smul δ),
    fun v hv => ?_, fun v hv => ?_⟩
  · show δ • h (δ⁻¹ • v) = v
    rw [hhC _ fun h' => hv ⟨_, h', smul_inv_smul₀ hδ0 v⟩, smul_inv_smul₀ hδ0]
  · show δ • h (δ⁻¹ • v) = f v
    rw [hh _ (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
      exact (inv_mul_le_one₀ hδ).2 (mem_closedBall_zero_iff.1 hv))]
    simp only [fδ, smul_inv_smul₀ hδ0]

/-- **Straightening at a point**: after a diffeomorphism of positive Jacobian supported in a given
neighbourhood of the image, a diffeomorphism with positive Jacobian at the point is the
translation of the preferred charts on a small disc. -/
theorem exists_straighten {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (z : S)
    (hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ).det) {W : Set S'} (hW : IsOpen W)
    (hz : Φ z ∈ W) :
    ∃ g : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S',
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det) ∧ (∀ x ∉ W, g x = x) ∧
      ∃ δ, 0 < δ ∧ ∀ y : ℂ, ‖y‖ ≤ δ →
        g (Φ ((chartAt ℂ z).symm (chartAt ℂ z z + y))) =
          (chartAt ℂ (Φ z)).symm (chartAt ℂ (Φ z) (Φ z) + y) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S'
  have : IsManifold 𝓘(ℝ, ℂ) 1 S' := .of_le (n := ∞) (by simp)
  set κ := chartAt ℂ z
  set κ' := chartAt ℂ (Φ z)
  set w₀ := κ z
  set w₁ := κ' (Φ z)
  -- the radius in the target
  obtain ⟨R, hR, hRsub⟩ : ∃ R, 0 < R ∧ ∀ y ∈ ball (0 : ℂ) R,
      w₁ + y ∈ κ'.target ∧ κ'.symm (w₁ + y) ∈ W := by
    have ho : IsOpen (κ'.target ∩ κ'.symm ⁻¹' W) :=
      κ'.isOpen_inter_preimage_symm hW
    have hmem : w₁ ∈ κ'.target ∩ κ'.symm ⁻¹' W := by
      refine ⟨κ'.map_source (mem_chart_source ℂ _), ?_⟩
      show κ'.symm (κ' (Φ z)) ∈ W
      rwa [κ'.left_inv (mem_chart_source ℂ _)]
    obtain ⟨R, hR, h⟩ := Metric.isOpen_iff.1 ho w₁ hmem
    exact ⟨R, hR, fun y hy => h (by simpa [mem_ball, dist_eq_norm] using hy)⟩
  obtain ⟨hρ0, hσ0, hρ, hσ, hρmem, hσρ, hρσ⟩ := squeeze_spec hR
  -- the ball at the image
  let i := chartBall (Φ z) R
  obtain ⟨hiinj, hi, hκ'⟩ := chartBall_spec hR fun y hy => (hRsub y hy).1
  -- the map in coordinates
  let F : ℂ → ℂ := fun y => κ' (Φ (κ.symm (w₀ + y))) - w₁
  have hF0 : F 0 = 0 := by simp [F, w₀, w₁, κ.left_inv (mem_chart_source ℂ z)]
  have hFd : HasFDerivAt F (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ) 0 := by
    have h : HasFDerivAt (κ' ∘ Φ ∘ κ.symm) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ) w₀ := by
      have h' := (Φ.contMDiff.mdifferentiable (by simp) z).hasMFDerivAt.2
      refine hasFDerivWithinAt_univ.1 ?_
      simpa [writtenInExtChartAt, extChartAt, κ, κ', w₀] using h'
    have ht : HasFDerivAt (fun y : ℂ => w₀ + y) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).const_add w₀
    exact ((show HasFDerivAt (κ' ∘ Φ ∘ κ.symm) _ (w₀ + 0) by rwa [add_zero]).comp 0 ht).sub_const w₁
  obtain ⟨U₀, hU₀, h0U₀, hFU₀⟩ : ∃ U₀ : Set ℂ, IsOpen U₀ ∧ (0 : ℂ) ∈ U₀ ∧
      ContDiffOn ℝ ∞ F U₀ ∧
      ∀ y ∈ U₀, F y ∈ ball (0 : ℂ) R ∧ Φ (κ.symm (w₀ + y)) ∈ κ'.source := by
    set V := {y : ℂ | w₀ + y ∈ κ.target ∧ Φ (κ.symm (w₀ + y)) ∈ κ'.source}
    have hV : IsOpen V := by
      have h1 : IsOpen (κ.target ∩ κ.symm ⁻¹' (Φ ⁻¹' κ'.source)) :=
        κ.isOpen_inter_preimage_symm (κ'.open_source.preimage Φ.continuous)
      exact h1.preimage (continuous_const_add w₀)
    have h0V : (0 : ℂ) ∈ V := by
      simp [V, w₀, κ.map_source (mem_chart_source ℂ z), κ.left_inv (mem_chart_source ℂ z), κ']
    have hFs : ContDiffOn ℝ ∞ F V := by
      refine ContDiffOn.sub (contMDiffOn_iff_contDiffOn.1 fun y hy => ?_) contDiffOn_const
      exact ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hy.2).comp y
        (Φ.contMDiff.contMDiffAt.comp y ((contMDiffOn_chart_symm.contMDiffAt
          (κ.open_target.mem_nhds hy.1)).comp y
          (contDiff_const.add contDiff_id).contMDiff.contMDiffAt))).contMDiffWithinAt
    exact ⟨V ∩ F ⁻¹' ball 0 R, hFs.continuousOn.isOpen_inter_preimage hV isOpen_ball,
      ⟨h0V, by simp [hF0, hR]⟩, hFs.mono inter_subset_left, fun y hy => ⟨hy.2, hy.1.2⟩⟩
  obtain ⟨hFs, hFmem⟩ := hFU₀
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := unsqueeze R ∘ F ∘ squeeze R
  set V₁ := squeeze R ⁻¹' U₀
  have hV₁ : IsOpen V₁ := hU₀.preimage hρ.continuous
  have h0V₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V₁ := by simpa [V₁, hρ0] using h0U₀
  have hfs : ContDiffOn ℝ ∞ f V₁ :=
    hσ.comp (hFs.comp hρ.contDiffOn fun v hv => hv) fun v hv => (hFmem _ hv).1
  have hf0 : f 0 = 0 := by simp [f, hρ0, hF0, hσ0]
  have hfdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap := by
    set A := fderiv ℝ (squeeze R) 0
    set B := fderiv ℝ (unsqueeze R) 0
    have hρd : HasFDerivAt (squeeze R) A 0 :=
      (hρ.differentiable (by simp) 0).hasFDerivAt
    have hσd : HasFDerivAt (unsqueeze R) B 0 :=
      ((hσ.contDiffAt (ball_mem_nhds 0 hR)).differentiableAt (by simp)).hasFDerivAt
    have hBA : ∀ v, B (A v) = v := by
      have h := (show HasFDerivAt (unsqueeze R) B (squeeze R 0) by rwa [hρ0]).comp 0 hρd
      rw [show unsqueeze R ∘ squeeze R = id from funext hσρ] at h
      exact fun v => DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v
    have hAinj : Injective A.toLinearMap := LeftInverse.injective hBA
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ :=
      LinearEquiv.ofBijective A.toLinearMap ⟨hAinj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [Complex.finrank_real_complex])).1 hAinj⟩
    have hsymm : ∀ y, B y = e.symm y := fun y => by
      obtain ⟨v, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      exact hBA v
    have hd : HasFDerivAt f (B.comp ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ).comp A)) 0 := by
      refine (show HasFDerivAt (unsqueeze R) B ((F ∘ squeeze R) 0) by
        simpa [hρ0, hF0] using hσd).comp 0 ?_
      exact (show HasFDerivAt F _ (squeeze R 0) by rwa [hρ0]).comp 0 hρd
    rw [hd.fderiv]
    have heq : (B.comp ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ).comp A)).toLinearMap =
        (e.symm : ℂ →ₗ[ℝ] _) ∘ₗ
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ
            (e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)) :=
      LinearMap.ext fun v => hsymm _
    rw [heq]
    have h := LinearMap.det_conj
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ).toLinearMap e.symm
    exact lt_of_lt_of_eq hdet h.symm
  -- a disc on which it is an embedding
  obtain ⟨U, hU, h0U, hUV, hinjU, hbijU⟩ : ∃ U, IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ U ∧
      U ⊆ V₁ ∧ InjOn f U ∧ ∀ v ∈ U, Bijective (fderiv ℝ f v) := by
    set N := V₁ ∩ (fun v => LinearMap.det (fderiv ℝ f v).toLinearMap) ⁻¹' Ioi 0
    have hN : IsOpen N := (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hfs.continuousOn_fderiv_of_isOpen hV₁ (by simp))).isOpen_inter_preimage hV₁ isOpen_Ioi
    have hs := (hfs.contDiffAt (hV₁.mem_nhds h0V₁)).hasStrictFDerivAt (by simp)
    have hb : ∀ v ∈ N, Bijective (fderiv ℝ f v) := fun v hv =>
      (LinearMap.equivOfDetNeZero _ (ne_of_gt hv.2)).bijective
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap
        (hb 0 ⟨h0V₁, hfdet⟩)).toContinuousLinearEquiv
    have hs' : HasStrictFDerivAt f (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) 0 := hs
    refine ⟨N ∩ (hs'.toOpenPartialHomeomorph f).source,
      hN.inter (hs'.toOpenPartialHomeomorph f).open_source,
      ⟨⟨h0V₁, hfdet⟩, hs'.mem_toOpenPartialHomeomorph_source⟩, fun v hv => hv.1.1, ?_,
      fun v hv => hb v hv.1⟩
    exact (hs'.toOpenPartialHomeomorph f).injOn.mono inter_subset_right
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds h0U)
  obtain ⟨hD, C, hC, hDC, hDf⟩ := exists_diffeomorph_eqOn_closedBall hδ hU hδU (hfs.mono hUV)
    hinjU hbijU hfdet
  obtain ⟨G, hGo, hGi, hGout⟩ := Manifold.exists_diffeomorph_extend_ball hi hiinj hD hC hDC
  have hGf : ∀ v, ‖v‖ ≤ δ → G (i v) = Φ (κ.symm (w₀ + squeeze R v)) := fun v hv => by
    have hvU : v ∈ V₁ := hUV (hδU (by simpa using hv))
    rw [hGi, hDf v (mem_closedBall_zero_iff.2 hv)]
    show κ'.symm (w₁ + squeeze R (unsqueeze R (F (squeeze R v)))) = _
    rw [hρσ _ (hFmem _ hvU).1]
    simp only [F, add_sub_cancel]
    exact κ'.left_inv (hFmem _ hvU).2
  obtain ⟨oS', hoS'⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S'
  refine ⟨G.symm, fun x => FloerAnalysis.Surgery.det_mfderiv_pos_of_preserves hoS' hoS'
    ((hGo oS').diffeomorph_symm x), fun x hx => ?_, ?_⟩
  · rw [← (hGout x fun h' => hx ?_), G.symm_apply_apply, hGout x fun h' => hx ?_]
    all_goals
      obtain ⟨v, -, rfl⟩ := h'
      exact (hRsub _ (hρmem v)).2
  obtain ⟨ε, hε, hεsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hσ.continuousOn.continuousAt (ball_mem_nhds 0 hR)).preimage_mem_nhds
      (by rw [hσ0]; exact closedBall_mem_nhds 0 hδ))
  refine ⟨min ε (R / 2), lt_min hε (by linarith), fun y hy => ?_⟩
  have hyR : y ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.2 (lt_of_le_of_lt (hy.trans (min_le_right _ _)) (by linarith))
  have := hGf (unsqueeze R y) (mem_closedBall_zero_iff.1
    (hεsub (mem_closedBall_zero_iff.2 (hy.trans (min_le_left _ _)))))
  rw [hρσ y hyR] at this
  rw [← this, G.symm_apply_apply]
  show κ'.symm (w₁ + squeeze R (unsqueeze R y)) = _
  rw [hρσ y hyR]

end FloerTheory.AbsoluteGrading
