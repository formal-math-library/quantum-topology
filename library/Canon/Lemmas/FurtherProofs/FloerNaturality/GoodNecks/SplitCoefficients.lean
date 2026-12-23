/-
The coefficients of a split path as a smooth function of those of the path.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Blend
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible

/-!
# The coefficients of a split path

The split path of a nearly symmetric path `J` is, on the product piece, the product of `J`, scaled
towards `i` by a cut-off, with `i`.  Near every point of a chart its coefficients are therefore a
smooth function of the point and of the coefficients of `J` at a point that depends smoothly on it.
So the split path depends continuously on `J`, smooth families of paths have smooth families of
split paths, and the derivative of such a family is the split velocity.

## Main definitions

* `FurtherProofs.FloerNaturality.splitCoordinates`: the coordinates of the parts of a split tuple.
* `FurtherProofs.FloerNaturality.splitVelocity`: the velocity of the split path of a moving path.

## Main results

* `FurtherProofs.FloerNaturality.exists_coefficients_splitPath`: the smooth function.
* `FurtherProofs.FloerNaturality.tendsto_splitPath`: continuity.
* `FurtherProofs.FloerNaturality.contDiffOn_coefficients_splitPath`: smooth families.
* `FurtherProofs.FloerNaturality.hasDerivAt_coefficients_splitPath`: the derivative.
-/

open Topology Set Filter Metric SymmetricProductSpace HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.NearlySymmetricContractible FloerAnalysis FloerAnalysis.Stab
  FurtherTheory.FloerNaturality

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- The derivative of a chart carries an endomorphism to its coefficients. -/
theorem coefficients_mfderiv {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (J : EndomorphismPath 𝓘(ℝ, E) X) (s : ℝ) {x₁ x : X}
    (hx : x ∈ (chartAt E x₁).source) (v : E) :
    coefficients J x₁ (s, extChartAt 𝓘(ℝ, E) x₁ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) x (J s x v) := by
  rw [← extChartAt_source 𝓘(ℝ, E)] at hx
  have h := PathSpace.mfderiv_chart_apply_symm x₁ ((extChartAt 𝓘(ℝ, E) x₁).map_source hx)
    (coefficients J x₁ (s, extChartAt 𝓘(ℝ, E) x₁ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) x v))
  rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv hx] at h
  refine h.symm.trans (congrArg _ ?_)
  exact (ContinuousLinearMap.ext_iff.1 (PathSpace.apply_eq_coefficients J s hx) v).symm

section Conjugation

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {N : Set E'}
  {M : E' → E' →L[ℝ] (Fin d → ℂ) × ℂ} {ρ : E' → ℝ}

/-- The points and endomorphisms at which scaling by a function is smooth. -/
def scalingRegion (N : Set E') (ρ : E' → ℝ) : Set (E' × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) :=
  N ×ˢ univ ∩ (fun w => (ρ w.1, w.2)) ⁻¹' scalingDomain d

/-- The product of a scaled endomorphism with `i`, conjugated by a linear map. -/
def conjugateProduct (M : E' → E' →L[ℝ] (Fin d → ℂ) × ℂ) (ρ : E' → ℝ)
    (w : E' × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) : E' →L[ℝ] E' :=
  (M w.1).inverse.comp ((prodMulI (Scaling.scaleToI (ρ w.1) w.2)).comp (M w.1))

omit [CompleteSpace E'] in
/-- Scaling by a smooth function is smooth on an open set. -/
theorem isOpen_scalingRegion (hN : IsOpen N) (hρ : ContDiffOn ℝ ∞ ρ N) :
    IsOpen (scalingRegion (d := d) N ρ) :=
  ((hρ.continuousOn.comp continuousOn_fst fun _ hw => hw.1).prodMk
    continuousOn_snd).isOpen_inter_preimage (hN.prod isOpen_univ) isOpen_scalingDomain

/-- The conjugate product is a smooth function of the point and of the endomorphism. -/
theorem contDiffOn_conjugateProduct (hM : ContDiffOn ℝ ∞ M N) (hM' : ∀ y ∈ N, (M y).IsInvertible)
    (hρ : ContDiffOn ℝ ∞ ρ N) :
    ContDiffOn ℝ ∞ (conjugateProduct M ρ) (scalingRegion (d := d) N ρ) := by
  have h1 : ContDiffOn ℝ ∞ (fun w : E' × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => M w.1)
      (scalingRegion N ρ) := hM.comp contDiffOn_fst fun w hw => hw.1.1
  have h2 : ContDiffOn ℝ ∞ (fun w : E' × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => (M w.1).inverse)
      (scalingRegion N ρ) := fun w hw =>
    ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse)
      (f := fun w : E' × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => M w.1) w
      (hM' w.1 hw.1.1).contDiffAt_map_inverse (h1 w hw)
  have h3 : ContDiffOn ℝ ∞ (fun w : E' × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => (ρ w.1, w.2))
      (scalingRegion N ρ) := (hρ.comp contDiffOn_fst fun w hw => hw.1.1).prodMk contDiffOn_snd
  have h4 : ContDiffOn ℝ ∞ (fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
      Scaling.scaleToI a.1 a.2) (scalingDomain d) := fun a ha =>
    (Scaling.contDiffAt_scaleToI ha.1 ha.2).contDiffWithinAt
  have h5 := h4.comp h3 fun w hw => hw.2
  have h6 := (ContinuousLinearMap.prodMapL ℝ (Fin d → ℂ) (Fin d → ℂ) ℂ ℂ).contDiff.comp_contDiffOn
    (h5.prodMk (contDiffOn_const (c := Scaling.mulI ℂ)))
  exact h2.clm_comp (h6.clm_comp h1)

end Conjugation

variable (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W) (hd : Disjoint f.target W)

/-- The coordinates of a split tuple: those of its old part in the chart at `x₁` and that of its
added point in the chart at `e₁`, as a function of the coordinates in the chart at `x₀`. -/
def splitCoordinates (x₀ : SymmetricProductSpace S' (d + 1)) (x₁ : SymmetricProductSpace S d)
    (e₁ : S') (y : Fin (d + 1) → ℂ) : (Fin d → ℂ) × ℂ :=
  (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁
      ((splitChart f hW hd).symm ((extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y)).1,
    extChartAt 𝓘(ℝ, ℂ) e₁
      ((splitChart (d := d) f hW hd).symm ((extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y)).2)

/-- Where these coordinates are defined. -/
def splitDomain (x₀ : SymmetricProductSpace S' (d + 1)) (x₁ : SymmetricProductSpace S d)
    (e₁ : S') : Set (Fin (d + 1) → ℂ) :=
  (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).target ∩ (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm ⁻¹'
    ((splitChart f hW hd).target ∩ (splitChart f hW hd).symm ⁻¹'
      ((chartAt (Fin d → ℂ) x₁).source ×ˢ (chartAt ℂ e₁).source))

/-- The coordinates of a split tuple are defined on an open set. -/
theorem isOpen_splitDomain (x₀ : SymmetricProductSpace S' (d + 1)) (x₁ : SymmetricProductSpace S d)
    (e₁ : S') : IsOpen (splitDomain f hW hd x₀ x₁ e₁) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    ((splitChart f hW hd).isOpen_inter_preimage_symm
      ((chartAt (Fin d → ℂ) x₁).open_source.prod (chartAt ℂ e₁).open_source))

variable (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

include hf hf' in
/-- The parts of a split tuple are a smooth function of its coordinates. -/
theorem contMDiffOn_splitChart_symm_comp (x₀ : SymmetricProductSpace S' (d + 1))
    (x₁ : SymmetricProductSpace S d) (e₁ : S') :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (splitChart (d := d) f hW hd).symm ((extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y))
      (splitDomain f hW hd x₀ x₁ e₁) :=
  (contMDiffOn_splitChart_symm f hW hd hf hf').comp
    ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun _ hy => hy.2.1

include hf hf' in
/-- The coordinates of the parts of a split tuple are smooth. -/
theorem contDiffOn_splitCoordinates (x₀ : SymmetricProductSpace S' (d + 1))
    (x₁ : SymmetricProductSpace S d) (e₁ : S') :
    ContDiffOn ℝ ∞ (splitCoordinates f hW hd x₀ x₁ e₁) (splitDomain f hW hd x₀ x₁ e₁) := by
  have h := contMDiffOn_splitChart_symm_comp f hW hd hf hf' x₀ x₁ e₁
  rw [← contMDiffOn_iff_contDiffOn]
  exact ((contMDiffOn_extChartAt (x := x₁)).comp (contMDiff_fst.comp_contMDiffOn h)
      fun y hy => hy.2.2.1).prodMk_space
    ((contMDiffOn_extChartAt (x := e₁)).comp (contMDiff_snd.comp_contMDiffOn h)
      fun y hy => hy.2.2.2)

include hf hf' in
/-- The derivative of these coordinates. -/
theorem fderiv_splitCoordinates {x₀ : SymmetricProductSpace S' (d + 1)}
    {x₁ : SymmetricProductSpace S d} {e₁ : S'} {y : Fin (d + 1) → ℂ}
    (hy : y ∈ splitDomain f hW hd x₀ x₁ e₁) {p : SymmetricProductSpace S d × S'}
    (hp : (splitChart f hW hd).symm ((extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y) = p)
    (v : Fin (d + 1) → ℂ) {w : (Fin d → ℂ) × ℂ}
    (hw : splitDerivInv f hW hd ((extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y)
      (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y v) = w) :
    fderiv ℝ (splitCoordinates f hW hd x₀ x₁ e₁) y v =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁) p.1 w.1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) e₁) p.2 w.2) := by
  subst hp hw
  set φ := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀
  set Φ := splitChart (d := d) f hW hd
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) φ.symm y
      (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) φ.symm y) :=
    (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy.1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) Φ.symm
      (φ.symm y) (splitDerivInv f hW hd (φ.symm y)) :=
    (((contMDiffOn_splitChart_symm f hW hd hf hf').contMDiffAt
      (Φ.open_target.mem_nhds hy.2.1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp y h2 h1
  have h4 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁)
      (Φ.symm (φ.symm y)).1 _ :=
    ((contMDiffAt_extChartAt' (n := ∞) hy.2.2.1).mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) e₁) (Φ.symm (φ.symm y)).2 _ :=
    ((contMDiffAt_extChartAt' (n := ∞) hy.2.2.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have h6 := (HasMFDerivAt.comp y (HasMFDerivAt.comp (I := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      (Φ.symm (φ.symm y)) h4 (hasMFDerivAt_fst _)) h3).hasFDerivAt.prodMk
    (HasMFDerivAt.comp y (HasMFDerivAt.comp (I := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      (Φ.symm (φ.symm y)) h5 (hasMFDerivAt_snd _)) h3).hasFDerivAt
  exact ContinuousLinearMap.ext_iff.1 h6.fderiv v

include hf hf' in
/-- In these coordinates the split path is the product of the scaled coefficients with `i`. -/
theorem fderiv_splitCoordinates_coefficients {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {s : ℝ}
    {x₀ : SymmetricProductSpace S' (d + 1)} {x₁ : SymmetricProductSpace S d} {e₁ : S'}
    {y : Fin (d + 1) → ℂ} (hy : y ∈ splitDomain f hW hd x₀ x₁ e₁)
    {p : SymmetricProductSpace S d × S'}
    (hp : (splitChart f hW hd).symm ((extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y) = p)
    (hu₁ : IsUnit (Scaling.modelMap (J s p.1) + Scaling.mulI (Fin d → ℂ)))
    (hu₂ : IsUnit (1 + χ p.2 • Scaling.deviation (Scaling.modelMap (J s p.1))))
    (v : Fin (d + 1) → ℂ) :
    fderiv ℝ (splitCoordinates f hW hd x₀ x₁ e₁) y
        (coefficients (splitPath f hW hd χ J) x₀ (s, y) v) =
      prodMulI (Scaling.scaleToI (χ p.2)
          (coefficients J x₁ (s, (splitCoordinates f hW hd x₀ x₁ e₁ y).1)))
        (fderiv ℝ (splitCoordinates f hW hd x₀ x₁ e₁) y v) := by
  have hsrc : p ∈ (splitChart (d := d) f hW hd).source :=
    hp ▸ (splitChart f hW hd).map_target hy.2.1
  have hΦ : splitChart f hW hd p = (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y := by
    rw [← hp, (splitChart f hW hd).right_inv hy.2.1]
  have key : ∀ z : SymmetricProductSpace S' (d + 1), splitChart f hW hd p = z →
      ∀ u : Fin (d + 1) → ℂ, splitDerivInv f hW hd z (splitPath f hW hd χ J s z u) =
        (Scaling.scaleToI (χ p.2) (Scaling.modelMap (J s p.1)) (splitDerivInv f hW hd z u).1,
          Complex.I * (splitDerivInv f hW hd z u).2) := by
    rintro _ rfl u
    obtain ⟨h1, h2⟩ := splitDeriv_inverse f hW hd hf hf' hsrc
    have h := splitPath_apply (χ := χ) (J := J) f hW hd hf hf' s hsrc
      (splitDerivInv f hW hd (splitChart f hW hd p) u).1
      (splitDerivInv f hW hd (splitChart f hW hd p) u).2
    exact (congrArg (fun w => splitDerivInv f hW hd (splitChart f hW hd p)
      (splitPath f hW hd χ J s (splitChart f hW hd p) w)) (h2 u).symm).trans
      ((congrArg (splitDerivInv f hW hd (splitChart f hW hd p)) h).trans (h1 _))
  have hx : p.1 ∈ (chartAt (Fin d → ℂ) x₁).source := hp ▸ hy.2.2.1
  have he : p.2 ∈ (chartAt ℂ e₁).source := hp ▸ hy.2.2.2
  have hm : (splitCoordinates f hW hd x₀ x₁ e₁ y).1 = extChartAt 𝓘(ℝ, Fin d → ℂ) x₁ p.1 := by
    rw [splitCoordinates, hp]
  rw [hm]
  refine (fderiv_splitCoordinates f hW hd hf hf' hy hp _ ((congrArg _
    (PathSpace.mfderiv_chart_symm_apply x₀ hy.1 _)).trans (key _ hΦ _))).trans
      ((Prod.ext ?_ ?_).trans
        (congrArg _ (fderiv_splitCoordinates f hW hd hf hf' hy hp v rfl)).symm)
  · have hx' : p.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).source := by rwa [extChartAt_source]
    have hl := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).left_inv hx'
    have h := (Scaling.coefficients_scaledPath (ρ := fun _ _ => χ p.2) (J := J) x₁ (s := s)
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).map_source hx') (by rwa [hl]) (by rwa [hl])).2.2
    exact (coefficients_mfderiv (Scaling.scaledPath (fun _ _ => χ p.2) J) s hx _).symm.trans
      (ContinuousLinearMap.ext_iff.1 h _)
  · exact Scaling.mfderiv_chart_smul_I he _

include hf hf' in
/-- The derivative of these coordinates is invertible. -/
theorem isInvertible_fderiv_splitCoordinates {x₀ : SymmetricProductSpace S' (d + 1)}
    {x₁ : SymmetricProductSpace S d} {e₁ : S'} {y : Fin (d + 1) → ℂ}
    (hy : y ∈ splitDomain f hW hd x₀ x₁ e₁) :
    (fderiv ℝ (splitCoordinates f hW hd x₀ x₁ e₁) y).IsInvertible := by
  set φ := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀
  have hinj : Function.Injective (fderiv ℝ (splitCoordinates f hW hd x₀ x₁ e₁) y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj
      ((fderiv_splitCoordinates f hW hd hf hf' hy rfl v rfl).symm.trans hv)
    have h3 := (isInvertible_mfderiv_extChartAt
      (by rw [extChartAt_source]; exact hy.2.2.1)).injective (h1.trans (map_zero _).symm)
    have h4 := (isInvertible_mfderiv_extChartAt
      (by rw [extChartAt_source]; exact hy.2.2.2)).injective (h2.trans (map_zero _).symm)
    have h5 := (splitDeriv_inverse f hW hd hf hf' ((splitChart f hW hd).map_target hy.2.1)).2
      (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) φ.symm y v)
    rw [(splitChart f hW hd).right_inv hy.2.1] at h5
    have h6 : mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) φ.symm y v = 0 :=
      h5.symm.trans ((congrArg _ (Prod.ext h3 h4 : _ = ((0, 0) : (Fin d → ℂ) × ℂ))).trans
        (map_zero _))
    exact (PathSpace.mfderiv_chart_apply_symm x₀ hy.1 v).symm.trans
      ((congrArg _ h6).trans (map_zero _))
  have hdim : Module.finrank ℝ (Fin (d + 1) → ℂ) = Module.finrank ℝ ((Fin d → ℂ) × ℂ) := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
    ring
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => rfl⟩

variable {K₀ : Set S} {K₁ : Set S'} {V : Set (SymmetricProductSpace S d)} (hK₀ : IsCompact K₀)
  (hK₀f : K₀ ⊆ f.source) (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W)
  (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hVK : ∀ x, (∃ a ∈ points x, a ∉ K₀) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  {χ : S' → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
  (hχ0 : ∀ e ∉ K₁, χ e = 0)

include hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hχ hχI hχ0 in
/-- **The coefficients of the split path** are, near every point of a chart, a smooth function of
the point and of the coefficients of the path at a point that depends smoothly on it. -/
theorem exists_coefficients_splitPath (x₀ : SymmetricProductSpace S' (d + 1))
    {y₀ : Fin (d + 1) → ℂ} (hy₀ : y₀ ∈ (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).target) :
    ∃ (x₁ : SymmetricProductSpace S d) (N : Set (Fin (d + 1) → ℂ))
      (θ : (Fin (d + 1) → ℂ) → Fin d → ℂ)
      (O : Set ((Fin (d + 1) → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))))
      (G : (Fin (d + 1) → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
        (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)),
      IsOpen N ∧ y₀ ∈ N ∧ ContDiffOn ℝ ∞ θ N ∧
      MapsTo θ N (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target ∧ IsOpen O ∧ ContDiffOn ℝ ∞ G O ∧
      ∀ J : ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, (y, coefficients J x₁ (s, θ y)) ∈ O ∧
          coefficients (splitPath f hW hd χ J) x₀ (s, y) =
            G (y, coefficients J x₁ (s, θ y)) := by
  set φ := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀
  set Φ := splitChart (d := d) f hW hd with hΦ
  by_cases hz : φ.symm y₀ ∈ Φ.target
  · set p₀ := Φ.symm (φ.symm y₀)
    set N := splitDomain f hW hd x₀ p₀.1 p₀.2
    set m := splitCoordinates f hW hd x₀ p₀.1 p₀.2
    have hN : IsOpen N := isOpen_splitDomain f hW hd x₀ p₀.1 p₀.2
    have hm : ContDiffOn ℝ ∞ m N := contDiffOn_splitCoordinates f hW hd hf hf' x₀ p₀.1 p₀.2
    have hm' : ContDiffOn ℝ ∞ (fderiv ℝ m) N := hm.fderiv_of_isOpen hN (by simp)
    let ρ : (Fin (d + 1) → ℂ) → ℝ := fun y => χ (Φ.symm (φ.symm y)).2
    have hρ : ContDiffOn ℝ ∞ ρ N := contMDiffOn_iff_contDiffOn.1 (hχ.comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn (contMDiffOn_splitChart_symm_comp f hW hd hf hf' x₀ _ _)))
    have hinv : ∀ y ∈ N, (fderiv ℝ m y).IsInvertible := fun y hy =>
      isInvertible_fderiv_splitCoordinates f hW hd hf hf' hy
    refine ⟨p₀.1, N, fun y => (m y).1, scalingRegion N ρ, conjugateProduct (fderiv ℝ m) ρ, hN,
      ⟨hy₀, hz, mem_chart_source _ _, mem_chart_source _ _⟩, contDiff_fst.comp_contDiffOn hm,
      fun y hy => (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).map_source (by
        rw [extChartAt_source]; exact hy.2.2.1), isOpen_scalingRegion hN hρ,
      contDiffOn_conjugateProduct hm' hinv hρ, fun J hJ s hs y hy => ?_⟩
    have hu := isUnit_scaling hV hg hJ hs (hχI (Φ.symm (φ.symm y)).2) (Φ.symm (φ.symm y)).1
    have hx : (Φ.symm (φ.symm y)).1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).source := by
      rw [extChartAt_source]
      exact hy.2.2.1
    have hl := (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).left_inv hx
    have hdom := Scaling.coefficients_scaledPath (ρ := fun _ _ => ρ y) (J := J) p₀.1 (s := s)
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).map_source hx) (by rw [hl]; exact hu.1)
      (by rw [hl]; exact hu.2)
    refine ⟨⟨⟨hy, mem_univ _⟩, hdom.1, hdom.2.1⟩, ContinuousLinearMap.ext fun v => ?_⟩
    exact ((hinv y hy).inverse_apply_eq.2 (fderiv_splitCoordinates_coefficients f hW hd hf hf'
      (J := J) (χ := χ) (s := s) hy rfl hu.1 hu.2 v).symm).symm
  · have hc := (isClosed_splitCore f hW hd hK₀ hK₀f hK₁ hK₁W (d := d)).isOpen_compl
    refine ⟨SymmetricProductSpace.mk fun _ => Classical.arbitrary S, φ.target ∩ φ.symm ⁻¹' (Φ ''
      ({x | ∀ a ∈ points x, a ∈ K₀} ×ˢ K₁))ᶜ, fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) _ _, univ,
      fun _ => Scaling.mulI (Fin (d + 1) → ℂ),
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hc,
      ⟨hy₀, ?_⟩, contDiffOn_const, fun _ _ => mem_extChartAt_target _, isOpen_univ,
      contDiffOn_const, fun J hJ s hs y hy => ⟨mem_univ _, ?_⟩⟩
    · rintro ⟨p, hp, he⟩
      exact hz (he ▸ Φ.map_source ((mem_splitChart_source f hW hd).2
        ⟨fun x hx => hK₀f (hp.1 x hx), hK₁W hp.2⟩))
    · obtain ⟨u, hu, hcu⟩ := Scaling.exists_chartUnit x₀ hy.1
      rw [hcu, show Scaling.modelMap (splitPath f hW hd χ J s (φ.symm y)) =
        Scaling.mulI (Fin (d + 1) → ℂ) from ContinuousLinearMap.ext fun v =>
          splitPath_apply_of_mem f hW hd hf hf' hVK hJ hχ0 hs (Or.inl hy.2) v,
        Scaling.conj_mulI u hu]

/-- Limits with all derivatives may be checked near every point. -/
theorem isSmoothLimit_of_inter {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {s : Set E} {a : ι → E → F} {a₀ : E → F}
    (h : ∀ x ∈ s, ∃ u : Set E, IsOpen u ∧ x ∈ u ∧ IsSmoothLimit l (s ∩ u) a a₀) :
    IsSmoothLimit l s a a₀ := by
  refine ⟨fun i x hx => ?_, fun x hx => ?_, fun x hx j => ?_⟩ <;> obtain ⟨u, hu, hxu, h⟩ := h x hx
  · exact (contDiffWithinAt_inter (hu.mem_nhds hxu)).1 (h.contDiffOn i x ⟨hx, hxu⟩)
  · exact (contDiffWithinAt_inter (hu.mem_nhds hxu)).1 (h.contDiffOn_limit x ⟨hx, hxu⟩)
  · have h' := h.tendsto_deriv x ⟨hx, hxu⟩ j
    rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxu)),
      iteratedFDerivWithin_inter_open hu hxu] at h'
    refine h'.congr' ?_
    filter_upwards [tendsto_snd.eventually (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxu))] with p hp
    exact iteratedFDerivWithin_inter_open hu hp

include hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hχ hχI hχ0 in
/-- **The split path depends continuously on the path.** -/
theorem tendsto_splitPath {ι : Type*} {l : Filter ι}
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ i, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J i))
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) (h : Tendsto J l (𝓝 J₀)) :
    Tendsto (β := EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)))
      (fun i => splitPath f hW hd χ (J i)) l (𝓝 (splitPath f hW hd χ J₀)) := by
  refine tendsto_path_of_isSmoothLimit fun x₀ => isSmoothLimit_of_inter fun q hq => ?_
  obtain ⟨x₁, N, θ, O, G, hN, hqN, hθ, hθm, hO, hG, hval⟩ :=
    exists_coefficients_splitPath f hW hd hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hχ hχI hχ0 x₀ hq.2
  refine ⟨Prod.snd ⁻¹' N, hN.preimage continuous_snd, hqN, ?_⟩
  set s := PathSpace.chartDomain (Fin (d + 1) → ℂ) x₀ ∩ Prod.snd ⁻¹' N
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_chartDomain x₀).inter (hN.preimage continuous_snd)
  have h1 := (isSmoothLimit_path (fun i => contDiffOn_coefficients (hJ i).1.2)
    (contDiffOn_coefficients hJ₀.1.2) h x₁).comp hs (uniqueDiffOn_chartDomain x₁)
    (.const hs (contDiffOn_fst.prodMk (hθ.comp contDiffOn_snd fun q hq => hq.2)))
    (fun _ q hq => ⟨hq.1.1, hθm hq.2⟩) fun q hq => ⟨hq.1.1, hθm hq.2⟩
  exact (((IsSmoothLimit.const hs contDiffOn_snd).prodMk hs h1).comp_left hs hO hG
    (fun i q hq => (hval _ (hJ i) q.1 hq.1.1 q.2 hq.2).1)
    fun q hq => (hval _ hJ₀ q.1 hq.1.1 q.2 hq.2).1).congr
      (fun i q hq => (hval _ (hJ i) q.1 hq.1.1 q.2 hq.2).2)
      fun q hq => (hval _ hJ₀ q.1 hq.1.1 q.2 hq.2).2

include hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hχ hχI hχ0 in
/-- **The split paths of a smooth family of paths are a smooth family.** -/
theorem contDiffOn_coefficients_splitPath {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {F : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hF : ∀ b ∈ U, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (F b))
    (hsm : ∀ x₁ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients (F b.1) x₁ b.2)
      (U ×ˢ PathSpace.chartDomain (Fin d → ℂ) x₁)) (x₀ : SymmetricProductSpace S' (d + 1)) :
    ContDiffOn ℝ ∞ (fun b : P × (ℝ × (Fin (d + 1) → ℂ)) =>
        coefficients (splitPath f hW hd χ (F b.1)) x₀ b.2)
      (U ×ˢ PathSpace.chartDomain (Fin (d + 1) → ℂ) x₀) := by
  rintro q ⟨hqU, hq⟩
  obtain ⟨x₁, N, θ, O, G, hN, hqN, hθ, hθm, hO, hG, hval⟩ :=
    exists_coefficients_splitPath f hW hd hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hχ hχI hχ0 x₀ hq.2
  have hu : IsOpen ((fun b : P × (ℝ × (Fin (d + 1) → ℂ)) => b.2.2) ⁻¹' N) :=
    hN.preimage continuous_snd.snd
  refine (contDiffWithinAt_inter (hu.mem_nhds hqN)).1 ?_
  set s := U ×ˢ PathSpace.chartDomain (Fin (d + 1) → ℂ) x₀ ∩
    (fun b : P × (ℝ × (Fin (d + 1) → ℂ)) => b.2.2) ⁻¹' N
  have h1 : ContDiffOn ℝ ∞ (fun b : P × (ℝ × (Fin (d + 1) → ℂ)) => (b.1, (b.2.1, θ b.2.2))) s :=
    contDiffOn_fst.prodMk (contDiff_snd.fst.contDiffOn.prodMk
      (hθ.comp contDiff_snd.snd.contDiffOn fun b hb => hb.2))
  have h2 := (hsm x₁).comp h1 fun b hb => ⟨hb.1.1, hb.1.2.1, hθm hb.2⟩
  have h3 := hG.comp (contDiff_snd.snd.contDiffOn.prodMk h2)
    fun b hb => (hval _ (hF b.1 hb.1.1) b.2.1 hb.1.2.1 b.2.2 hb.2).1
  exact (h3 q ⟨⟨hqU, hq⟩, hqN⟩).congr
    (fun b hb => (hval _ (hF b.1 hb.1.1) b.2.1 hb.1.2.1 b.2.2 hb.2).2)
    (hval _ (hF q.1 hqU) q.2.1 hq.1 q.2.2 hqN).2

open Classical in
/-- The velocity of the split path of a path `J` that changes with the velocity `D`: at a split
tuple the product of the velocity of the scaled structure with zero, elsewhere zero. -/
def splitVelocity (χ : S' → ℝ)
    (J D : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)) := fun s y =>
  (if y ∈ (splitChart (d := d) f hW hd).target then
    (splitDeriv f hW hd ((splitChart f hW hd).symm y)).comp
      ((ContinuousLinearMap.prodMap
        (fderiv ℝ (Scaling.scaleToI (χ ((splitChart f hW hd).symm y).2))
          (J s ((splitChart f hW hd).symm y).1) (D s ((splitChart f hW hd).symm y).1))
        (0 : ℂ →L[ℝ] ℂ)).comp (splitDerivInv f hW hd y))
  else 0 : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ))

/-- At every point the coefficients of the split path are an affine function of the scaled
structure, and those of the velocity are its linear part at the velocity of that structure. -/
theorem exists_linear_splitVelocity (χ : S' → ℝ) (x₀ : SymmetricProductSpace S' (d + 1)) (s : ℝ)
    (y : Fin (d + 1) → ℂ) :
    ∃ (K : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →L[ℝ] (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ))
      (b : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) (p : SymmetricProductSpace S d × S'),
      ∀ J D : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        coefficients (splitPath f hW hd χ J) x₀ (s, y) =
          K (Scaling.scaleToI (χ p.2) (J s p.1)) + b ∧
        coefficients (splitVelocity f hW hd χ J D) x₀ (s, y) =
          K (fderiv ℝ (Scaling.scaleToI (χ p.2)) (J s p.1) (D s p.1)) := by
  set φ := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀
  set Φ := splitChart (d := d) f hW hd
  let A₁ : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
    mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) φ (φ.symm y)
  let A₂ : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
    mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) φ.symm y
  by_cases hz : φ.symm y ∈ Φ.target
  · let L₁ := A₁.comp (splitDeriv f hW hd (Φ.symm (φ.symm y)))
    let L₂ := (splitDerivInv f hW hd (φ.symm y)).comp A₂
    let K := (ContinuousLinearMap.compL ℝ (Fin (d + 1) → ℂ) _ _ L₁).comp
      (((ContinuousLinearMap.compL ℝ _ _ _).flip L₂).comp ((ContinuousLinearMap.prodMapL ℝ
        (Fin d → ℂ) (Fin d → ℂ) ℂ ℂ).comp (ContinuousLinearMap.inl ℝ _ _)))
    refine ⟨K, L₁.comp ((ContinuousLinearMap.prodMap 0 (Scaling.mulI ℂ)).comp L₂),
      Φ.symm (φ.symm y), fun J D => ⟨ContinuousLinearMap.ext fun v => ?_,
        ContinuousLinearMap.ext fun v => ?_⟩⟩
    · have hs : splitMap f hW hd χ J s (φ.symm y) = _ := if_pos hz
      have h : L₁ (Scaling.scaleToI (χ (Φ.symm (φ.symm y)).2) (J s (Φ.symm (φ.symm y)).1) (L₂ v).1,
            Complex.I • (L₂ v).2) =
          L₁ (Scaling.scaleToI (χ (Φ.symm (φ.symm y)).2) (J s (Φ.symm (φ.symm y)).1) (L₂ v).1, 0) +
            L₁ (0, Complex.I • (L₂ v).2) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact (congrArg A₁ (ContinuousLinearMap.ext_iff.1 hs (A₂ v))).trans h
    · have hs : (splitVelocity f hW hd χ J D s (φ.symm y) :
          (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) = _ := if_pos hz
      exact congrArg A₁ (ContinuousLinearMap.ext_iff.1 hs (A₂ v))
  · refine ⟨0, A₁.comp ((Scaling.mulI (Fin (d + 1) → ℂ)).comp A₂),
      (SymmetricProductSpace.mk fun _ => Classical.arbitrary S, Classical.arbitrary S'),
      fun J D => ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩⟩
    · have hs : splitMap f hW hd χ J s (φ.symm y) = _ := if_neg hz
      exact (congrArg A₁ (ContinuousLinearMap.ext_iff.1 hs (A₂ v))).trans (zero_add _).symm
    · have hs : (splitVelocity f hW hd χ J D s (φ.symm y) :
          (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) = _ := if_neg hz
      exact (congrArg A₁ (ContinuousLinearMap.ext_iff.1 hs (A₂ v))).trans (map_zero A₁)

/-- Where a path does not change, neither does its split path. -/
theorem splitVelocity_eq_zero
    {J D : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {s : ℝ}
    (hD : ∀ x, D s x = 0) (y : SymmetricProductSpace S' (d + 1)) :
    splitVelocity f hW hd χ J D s y = 0 := by
  by_cases hy : y ∈ (splitChart (d := d) f hW hd).target
  · have hs : (splitVelocity f hW hd χ J D s y :
      (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) = _ := if_pos hy
    have h : fderiv ℝ (Scaling.scaleToI (χ ((splitChart f hW hd).symm y).2))
        (Scaling.modelMap (J s ((splitChart f hW hd).symm y).1))
        (Scaling.modelMap (D s ((splitChart f hW hd).symm y).1)) = 0 := by
      rw [show Scaling.modelMap (D s ((splitChart f hW hd).symm y).1) = 0 from hD _, map_zero]
    refine hs.trans (ContinuousLinearMap.ext fun u => ?_)
    exact (congrArg (fun K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => splitDeriv f hW hd
      ((splitChart f hW hd).symm y) (K (splitDerivInv f hW hd y u).1, 0)) h).trans (map_zero _)
  · exact if_neg hy

include hf hf' in
/-- The velocity of the split path on the product piece. -/
theorem splitVelocity_splitChart
    {J D : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {s : ℝ}
    {p : SymmetricProductSpace S d × S'} (hp : p ∈ (splitChart f hW hd).source) (v : Fin d → ℂ)
    (τ : ℂ) :
    splitVelocity f hW hd χ J D s (splitChart f hW hd p) (splitDeriv f hW hd p (v, τ)) =
      splitDeriv f hW hd p (fderiv ℝ (Scaling.scaleToI (χ p.2)) (Scaling.modelMap (J s p.1))
        (Scaling.modelMap (D s p.1)) v, 0) := by
  have hs : (splitVelocity f hW hd χ J D s (splitChart f hW hd p) :
      (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) = _ := if_pos ((splitChart f hW hd).map_source hp)
  refine (ContinuousLinearMap.ext_iff.1 hs _).trans ?_
  have h := (splitDeriv_inverse f hW hd hf hf' hp).1 (v, τ)
  rw [(splitChart f hW hd).left_inv hp]
  exact congrArg (fun u : (Fin d → ℂ) × ℂ => splitDeriv f hW hd p
    (fderiv ℝ (Scaling.scaleToI (χ p.2)) (Scaling.modelMap (J s p.1))
        (Scaling.modelMap (D s p.1)) u.1, 0)) h

include hV hg in
/-- Scaling is differentiable at the structures of a nearly symmetric path. -/
theorem differentiableAt_scaleToI
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace S d) :
    DifferentiableAt ℝ (Scaling.scaleToI t) (Scaling.modelMap (J s x)) := by
  obtain ⟨h1, h2⟩ := isUnit_scaling hV hg hJ hs ht x
  exact ((Scaling.contDiffAt_scaleToI h1 h2 (n := 1)).comp (Scaling.modelMap (J s x))
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

include hV hg hχI in
/-- **The derivative of the split paths of a curve of paths.** -/
theorem hasDerivAt_coefficients_splitPath
    {F : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hF : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (F 0)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {ι : Type*} [Fintype ι] {a : ι → ℝ}
    {D : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hD : ∀ x : SymmetricProductSpace S d,
      HasDerivAt (fun r => Scaling.modelMap (F r s x)) (∑ i, a i • Scaling.modelMap (D i s x)) 0)
    (x₀ : SymmetricProductSpace S' (d + 1)) (y : Fin (d + 1) → ℂ) :
    HasDerivAt (fun r => coefficients (splitPath f hW hd χ (F r)) x₀ (s, y))
      (∑ i, a i • coefficients (splitVelocity f hW hd χ (F 0) (D i)) x₀ (s, y)) 0 := by
  obtain ⟨K, b, p, h⟩ := exists_linear_splitVelocity f hW hd χ x₀ s y
  have h3 := (differentiableAt_scaleToI hV hg hF hs (hχI p.2) p.1).hasFDerivAt
  have h4 := (K.hasFDerivAt.comp_hasDerivAt 0 (h3.comp_hasDerivAt 0 (hD p.1))).add_const b
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun r => (h (F r) (F 0)).1)).congr_deriv ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, (h (F 0) (D i)).2]

end FurtherProofs.FloerNaturality
