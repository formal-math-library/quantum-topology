/-
The images of a slice of a curve.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SliceStokes
import Canon.Lemmas.StatementNotions.CurveArea.ImageArea

/-!
# The images of a slice of a curve

Two functions, one of them linear, carry a slice of a curve to a part of the plane that is at most
as large as the area of the slice, up to a constant.

## Main results

* `FurtherProofs.OoguriVafa.volume_range_le_integral`: the image of a surface in the plane.
* `FurtherProofs.OoguriVafa.volume_image_le_integral`: the image of a slice of a curve.
-/

open Manifold MeasureTheory Module Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {V : Type} [NormedAddCommGroup V]

/-- The determinant of a linear map of the plane. -/
theorem det_eq (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T.det = T (EuclideanSpace.single 0 1) 0 * T (EuclideanSpace.single 1 1) 1 -
      T (EuclideanSpace.single 1 1) 0 * T (EuclideanSpace.single 0 1) 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The map to the plane with given coordinates, and its Jacobian. -/
theorem mdifferentiableAt_toLp {a b : S → ℝ} {p : S} (ha : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) a p)
    (hb : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) b p) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun p => WithLp.toLp 2 ![a p, b p]) p ∧
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun p => WithLp.toLp 2 ![a p, b p]) p :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det =
          partialDeriv a 0 p * partialDeriv b 1 p - partialDeriv a 1 p * partialDeriv b 0 p := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hL : ∀ x y : ℝ, L (x, y) = WithLp.toLp 2 ![x, y] := fun x y => by
    ext i
    fin_cases i <;> simp [L]
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L.comp ((show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a p).prod
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) b p))
  have hT : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun p => WithLp.toLp 2 ![a p, b p]) p T := by
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun p => (a p, b p)) p
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a p).prod (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) b p)) :=
      ⟨ha.continuousAt.prodMk hb.continuousAt, ha.hasMFDerivAt.2.prodMk hb.hasMFDerivAt.2⟩
    have h2 : (fun p => WithLp.toLp 2 ![a p, b p]) = L ∘ fun p => (a p, b p) :=
      funext fun p => (hL _ _).symm
    rw [h2]
    exact L.hasFDerivAt.hasMFDerivAt.comp p h1
  refine ⟨hT.mdifferentiableAt, ?_⟩
  have h1 : ∀ j, T (EuclideanSpace.single j 1) =
      WithLp.toLp 2 ![partialDeriv a j p, partialDeriv b j p] := fun j => hL _ _
  rw [hT.mfderiv]
  refine (det_eq T).trans ?_
  rw [h1, h1]
  rfl

/-- The size of an image in the plane, for the two models of the plane. -/
theorem volume_image_eq_addHaar {T : Type*} (a b : T → ℝ) (A : Set T) :
    volume ((fun p => (a p, b p)) '' A) =
      planeBasis.addHaar ((fun p => WithLp.toLp 2 ![a p, b p]) '' A) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hA : (fun p => WithLp.toLp 2 ![a p, b p]) '' A = e ⁻¹' ((fun p => (a p, b p)) '' A) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, hpz⟩
      exact ⟨p, hp, e.injective hpz⟩
  have hvol : planeBasis.addHaar = volume := by
    rw [planeBasis, ← OrthonormalBasis.reindex_toBasis]
    exact OrthonormalBasis.addHaar_eq_volume _
  rw [← he.measure_preimage_emb e.measurableEmbedding, ← hA, ← hvol]

/-- The image of a surface in the plane is at most as large as the integral of a two-form which
bounds the Jacobian. -/
theorem volume_range_le_integral {a b : S → ℝ} (ha : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℝ) a)
    (hb : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℝ) b)
    {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ} (hα : ContinuousInCharts (𝓡∂ 2) α)
    (h : ∀ p, |partialDeriv a 0 p * partialDeriv b 1 p - partialDeriv a 1 p * partialDeriv b 0 p| ≤
      density α p) :
    volume (range fun p => (a p, b p)) ≤
      ENNReal.ofReal (integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α) := by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  rw [← image_univ, volume_image_eq_addHaar, image_univ]
  refine StatementNotions.CurveArea.addHaar_range_le_integral _ hα hk planeBasis
    (fun p => (mdifferentiableAt_toLp (ha p) (hb p)).1) fun p => ?_
  rw [formDensity_planeBasis, (mdifferentiableAt_toLp (ha p) (hb p)).2]
  exact h p

variable [NormedSpace ℝ V]

/-- **The image of a slice of a curve** under the function `ρ`, put through a function `g` with
`|g'| ≤ ψ`, and a linear function is at most as large as the area weighted with `ψ`, times a
constant. -/
theorem volume_image_le_integral {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ContinuousInCharts (𝓡∂ 2) α) {f : S → V} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) {ρ : S → ℝ}
    (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ) {C s t : ℝ} (he : ∀ p, ρ p ∈ Ioo s t →
      ‖partialDeriv f 0 p‖ ^ 2 + ‖partialDeriv f 1 p‖ ^ 2 ≤ C * density α p)
    (hρf : ∀ p, ρ p ∈ Ioo s t → ∀ j, |partialDeriv ρ j p| ≤ ‖partialDeriv f j p‖)
    (l : V →L[ℝ] ℝ) {g ψ : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hψ : Continuous ψ)
    (hgψ : ∀ t, |deriv g t| ≤ ψ t) (hψ0 : ∀ x ∉ Ioo s t, ψ x = 0) :
    volume (range fun p => (g (ρ p), l (f p))) ≤ ENNReal.ofReal (C * ‖l‖ *
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) fun p => ψ (ρ p) • α p) := by
  have hlf : ∀ p, HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun p => l (f p)) p
      (l.comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f p)) := fun p =>
    l.hasFDerivAt.hasMFDerivAt.comp p (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← integral_const_smul]
  refine volume_range_le_integral ((hg.contMDiff.comp hρ).mdifferentiable (by simp))
    (fun p => (hlf p).mdifferentiableAt) (α := fun p => (C * ‖l‖) • (ψ (ρ p) • α p))
    (fun c v => ((hψ.comp hρ.continuous).continuousOn.smul (hα c v)).const_smul (C * ‖l‖))
    fun p => ?_
  change |partialDeriv (fun p => g (ρ p)) 0 p * _ - partialDeriv (fun p => g (ρ p)) 1 p * _| ≤
    C * ‖l‖ * (ψ (ρ p) * density α p)
  rw [partialDeriv_comp (hg.differentiable (by simp) _) (hρ.mdifferentiableAt (by simp)),
    partialDeriv_comp (hg.differentiable (by simp) _) (hρ.mdifferentiableAt (by simp))]
  have hlj : ∀ j, |partialDeriv (fun p => l (f p)) j p| ≤ ‖l‖ * ‖partialDeriv f j p‖ := fun j => by
    rw [partialDeriv, (hlf p).mfderiv]
    exact l.le_opNorm _
  have h0 : 0 ≤ ψ (ρ p) := (abs_nonneg _).trans (hgψ _)
  by_cases hp : ρ p ∈ Ioo s t
  · have h1 : ∀ i j, |deriv g (ρ p) * partialDeriv ρ i p * partialDeriv (fun p => l (f p)) j p| ≤
        ψ (ρ p) * ‖l‖ * (‖partialDeriv f i p‖ * ‖partialDeriv f j p‖) := fun i j => by
      rw [abs_mul, abs_mul]
      refine (mul_le_mul (mul_le_mul (hgψ _) (hρf p hp i) (abs_nonneg _) h0) (hlj j) (abs_nonneg _)
        (mul_nonneg h0 (norm_nonneg _))).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left (he p hp) (mul_nonneg h0 (norm_nonneg l))
    have h3 := h1 0 1
    have h4 := h1 1 0
    refine (abs_sub _ _).trans ?_
    nlinarith [mul_nonneg (mul_nonneg h0 (norm_nonneg l))
      (sq_nonneg (‖partialDeriv f 0 p‖ - ‖partialDeriv f 1 p‖))]
  · have h1 := hgψ (ρ p)
    rw [hψ0 _ hp] at h1 ⊢
    rw [abs_nonpos_iff.1 h1]
    simp

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
