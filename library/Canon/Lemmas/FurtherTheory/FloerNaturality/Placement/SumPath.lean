/-
The path on a connected sum as the split path of the model of a long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.ModelSum
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SteepDatum
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.HeegaardFloer.Conjugation.Surface

/-!
# The path on a connected sum and the split path of the model

The biholomorphism of the model of a long neck with the connected sum intertwines the split path of
the model with the path of the datum with a steep step.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.modelCutoff`: the step in the radius on the torus.

## Main results

* `FurtherTheory.FloerNaturality.Placement.intertwinesPaths_splitPath`: split paths of one path on
  biholomorphic surfaces are intertwined.
* `FurtherTheory.FloerNaturality.Placement.exists_model_steepDatum`: the theorem.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

section Split

variable {S S₁ S₂ : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [RiemannSurface S₁] [Nonempty S₁]
  [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [RiemannSurface S₂] [Nonempty S₂] {d : ℕ}
  {f₁ : OpenPartialHomeomorph S S₁} {W₁ : Set S₁} {f₂ : OpenPartialHomeomorph S S₂} {W₂ : Set S₂}
  {χ₁ : S₁ → ℝ} {χ₂ : S₂ → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The splitting is differentiable. -/
theorem hasMFDerivAt_splitChart (hW₁ : IsOpen W₁) (hd₁ : Disjoint f₁.target W₁)
    (hf₁ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₁ f₁.source)
    (hf₁' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₁.symm f₁.target) {q : SymmetricProductSpace S d × S₁}
    (hq : q ∈ (Stab.splitChart f₁ hW₁ hd₁).source) :
    HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (Stab.splitChart f₁ hW₁ hd₁) q (Stab.splitDeriv f₁ hW₁ hd₁ q) :=
  (((Stab.contMDiffOn_splitChart f₁ hW₁ hd₁ hf₁ hf₁').mdifferentiableOn (by simp)).mdifferentiableAt
    ((Stab.splitChart f₁ hW₁ hd₁).open_source.mem_nhds hq)).hasMFDerivAt

/-- **Split paths of one path on biholomorphic surfaces are intertwined**, when the product piece of
the second is smaller and the path is `i` on the tuples with a point in the difference. -/
theorem intertwinesPaths_splitPath (hW₁ : IsOpen W₁) (hd₁ : Disjoint f₁.target W₁)
    (hW₂ : IsOpen W₂) (hd₂ : Disjoint f₂.target W₂)
    (hf₁ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₁ f₁.source)
    (hf₁' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₁.symm f₁.target)
    (hf₂ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂ f₂.source)
    (hf₂' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂.symm f₂.target) (σ : S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂)
    (hsrc : f₂.source ⊆ f₁.source) (hval : ∀ x ∈ f₂.source, σ (f₁ x) = f₂ x)
    (hWW : MapsTo σ W₁ W₂) (hχ : ∀ e, χ₂ (σ e) = χ₁ e) (hχ0 : ∀ e ∉ W₁, χ₁ e = 0)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
      (∃ a ∈ points x, a ∈ f₁.source \ f₂.source) → ∀ v : Fin d → ℂ, J s x v = Complex.I • v) :
    IntertwinesPaths σ (Stab.splitPath f₁ hW₁ hd₁ χ₁ J) (Stab.splitPath f₂ hW₂ hd₂ χ₂ J) := by
  set Φ₁ := Stab.splitChart (d := d) f₁ hW₁ hd₁
  set Φ₂ := Stab.splitChart (d := d) f₂ hW₂ hd₂
  set F := Transport.symMap (d := d + 1) σ
  refine ⟨F, fun x => ?_, fun s hs y v => ?_⟩
  · obtain ⟨p, rfl⟩ := mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (Transport.symMap_mk σ p).symm⟩
  have hF := Conjugation.hasMFDerivAt_real (F.mdifferentiable (by simp) y)
  have hFI : ∀ u : Fin (d + 1) → ℂ, mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) F y
      (Complex.I • u) = Complex.I • (show Fin (d + 1) → ℂ from
        mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) F y u) := fun u => by
    rw [hF.mfderiv]
    exact (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) F y).map_smul Complex.I u
  -- the value of the map on glued tuples
  have hglue : ∀ x : SymmetricProductSpace S d, (∀ a ∈ points x, a ∈ f₂.source) → ∀ e,
      F (Φ₁ (x, e)) = Φ₂ (x, σ e) := fun x hx e => by
    obtain ⟨p, rfl⟩ := mk_surjective x
    have hp : ∀ k, σ (f₁ (p k)) = f₂ (p k) := fun k => hval _ (hx _ (mem_points_mk.2 ⟨k, rfl⟩))
    rw [Stab.splitChart_apply, Stab.splitChart_apply, map_mk, map_mk, appendPoint_mk,
      appendPoint_mk]
    refine (Transport.symMap_mk σ _).trans (congrArg SymmetricProductSpace.mk (funext fun i => ?_))
    refine Fin.cases rfl (fun k => hp k) i
  by_cases hcase : F y ∈ Φ₂.target ∧ σ.symm (Φ₂.symm (F y)).2 ∈ W₁
  · -- both paths are products
    obtain ⟨x, e, hx, he, rfl⟩ : ∃ (x : SymmetricProductSpace S d) (e : S₁),
        (∀ a ∈ points x, a ∈ f₂.source) ∧ e ∈ W₁ ∧ Φ₁ (x, e) = y := by
      obtain ⟨hx, -⟩ := (Stab.mem_splitChart_source f₂ hW₂ hd₂).1 (Φ₂.map_target hcase.1)
      refine ⟨_, _, hx, hcase.2, F.injective ((hglue _ hx _).trans ?_)⟩
      rw [σ.apply_symm_apply]
      exact Φ₂.right_inv hcase.1
    have h₁ : (x, e) ∈ Φ₁.source :=
      (Stab.mem_splitChart_source f₁ hW₁ hd₁).2 ⟨fun a ha => hsrc (hx a ha), he⟩
    have h₂ : (x, σ e) ∈ Φ₂.source := (Stab.mem_splitChart_source f₂ hW₂ hd₂).2 ⟨hx, hWW he⟩
    have hσ := Conjugation.hasMFDerivAt_real (σ.mdifferentiable (by simp) e)
    have hσI : ∀ τ : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ e (Complex.I * τ) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ e τ) := fun τ => by
      rw [hσ.mfderiv]
      exact (mfderiv 𝓘(ℂ) 𝓘(ℂ) σ e).map_smul Complex.I τ
    -- the derivative of the map on glued tuples
    have hD : ∀ (u : Fin d → ℂ) (τ : ℂ),
        mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) F (Φ₁ (x, e))
          (Stab.splitDeriv f₁ hW₁ hd₁ (x, e) (u, τ)) =
        Stab.splitDeriv f₂ hW₂ hd₂ (x, σ e) (u, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ e τ) := fun u τ => by
      have c₁ := HasMFDerivAt.comp (x, e) hF (hasMFDerivAt_splitChart hW₁ hd₁ hf₁ hf₁' h₁)
      have hprod : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
          (Prod.map (id : SymmetricProductSpace S d → _) σ) (x, e) _ :=
        HasMFDerivAt.prodMap (p := (x, e)) (hasMFDerivAt_id x) hσ
      have c₂ := HasMFDerivAt.comp (x, e) (hasMFDerivAt_splitChart hW₂ hd₂ hf₂ hf₂' h₂) hprod
      have heq : F ∘ Φ₁ =ᶠ[𝓝 (x, e)] Φ₂ ∘ Prod.map id σ := by
        have hc : Continuous (Prod.map (id : SymmetricProductSpace S d → _) σ) :=
          continuous_id.prodMap σ.continuous
        filter_upwards [(Φ₂.open_source.preimage hc).mem_nhds h₂] with q hq
        exact hglue q.1 ((Stab.mem_splitChart_source f₂ hW₂ hd₂).1 hq).1 q.2
      have hu := ContinuousLinearMap.ext_iff.1
        (hasMFDerivAt_unique c₁ (c₂.congr_of_eventuallyEq heq)) (u, τ)
      rw [hF.mfderiv]
      refine Eq.trans hu (congrArg (Stab.splitDeriv f₂ hW₂ hd₂ (x, σ e)) (Prod.ext ?_ rfl))
      show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (id : SymmetricProductSpace S d → _) x u = u
      rw [mfderiv_id]
      rfl
    obtain ⟨⟨u, τ⟩, rfl⟩ : ∃ q, Stab.splitDeriv f₁ hW₁ hd₁ (x, e) q = v :=
      ⟨_, (Stab.splitDeriv_inverse f₁ hW₁ hd₁ hf₁ hf₁' h₁).2 v⟩
    rw [hD, hglue x hx e]
    refine (congrArg _ (Stab.splitPath_apply f₁ hW₁ hd₁ hf₁ hf₁' s h₁ u τ)).trans
      ((hD _ _).trans ?_)
    refine Eq.trans ?_ (Stab.splitPath_apply f₂ hW₂ hd₂ hf₂ hf₂' s h₂ _ _).symm
    rw [hσI, hχ]
  · -- both paths are `i`
    have e₁ : Stab.splitPath f₁ hW₁ hd₁ χ₁ J s y v = Complex.I • (show Fin (d + 1) → ℂ from v) := by
      refine Stab.splitPath_apply_of_eq f₁ hW₁ hd₁ hf₁ hf₁' (fun hy => ?_) v
      obtain ⟨hx, he⟩ := (Stab.mem_splitChart_source f₁ hW₁ hd₁).1 (Φ₁.map_target hy)
      by_cases hx₂ : ∀ a ∈ points (Φ₁.symm y).1, a ∈ f₂.source
      · have h₂ : ((Φ₁.symm y).1, σ (Φ₁.symm y).2) ∈ Φ₂.source :=
          (Stab.mem_splitChart_source f₂ hW₂ hd₂).2 ⟨hx₂, hWW he⟩
        have hy₂ : Φ₂ ((Φ₁.symm y).1, σ (Φ₁.symm y).2) = F y := by
          rw [← hglue _ hx₂]
          exact congrArg F (Φ₁.right_inv hy)
        refine absurd ⟨hy₂ ▸ Φ₂.map_source h₂, ?_⟩ hcase
        rw [← hy₂, Φ₂.left_inv h₂]
        exact (σ.symm_apply_apply _).symm ▸ he
      · push Not at hx₂
        obtain ⟨a, ha, ha₂⟩ := hx₂
        rw [show Scaling.modelMap (J s (Φ₁.symm y).1) = Scaling.mulI (Fin d → ℂ) from
          ContinuousLinearMap.ext (hJ s hs _ ⟨a, ha, hx a ha, ha₂⟩), Scaling.scaleToI_mulI]
    have e₂ : ∀ u : Fin (d + 1) → ℂ, Stab.splitPath f₂ hW₂ hd₂ χ₂ J s (F y) u = Complex.I • u := by
      refine Stab.splitPath_apply_of_eq f₂ hW₂ hd₂ hf₂ hf₂' fun hy => ?_
      have h0 := hχ0 _ fun he => hcase ⟨hy, he⟩
      rw [← hχ, σ.apply_symm_apply] at h0
      exact h0 ▸ Scaling.scaleToI_zero _
    rw [e₁]
    exact (hFI v).trans (e₂ _).symm

end Split

open FloerAnalysis.StabilisationExample FloerTheory.StageEdges

/-- The turn of the torus is an involution. -/
theorem torusShift_torusShift (y : AngleTorus) : torusShift (torusShift y) = y := by
  have h : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  refine Prod.ext ?_ ?_
  · exact (mul_assoc y.1 _ _).trans ((congrArg (y.1 * ·) h).trans (mul_one _))
  · exact (mul_assoc y.2 _ _).trans ((congrArg (y.2 * ·) h).trans (mul_one _))

/-- The step in the radius on the torus of the model. -/
def modelCutoff (y : AngleTorus) : ℝ := steepStep (neckRadius torusCoordinate (torusShift y))

/-- The step is smooth. -/
theorem contMDiff_modelCutoff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ modelCutoff :=
  (contMDiff_steepStep_neckRadius closedBall_subset_target
    (IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1))).comp
    (ModuliTransport.contMDiff_real contMDiff_torusShift)

/-- The step vanishes near the puncture. -/
theorem modelCutoff_eq_zero {e : AngleTorus}
    (he : e ∈ (Stab.torusCoordinates.coord 0).symm '' ball 0 (7 / 2)) : modelCutoff e = 0 := by
  obtain ⟨v, hv, rfl⟩ := he
  have hvt : v ∈ (Stab.torusCoordinates.coord 0).target :=
    Stab.torusCoordinates_target ▸ ball_subset_ball (by norm_num) hv
  obtain ⟨h1, h2⟩ := coord_torusShift (torusShift ((Stab.torusCoordinates.coord 0).symm v))
  rw [torusShift_torusShift] at h1 h2
  rw [(Stab.torusCoordinates.coord 0).right_inv hvt] at h2
  have h3 := (h1.1 ((Stab.torusCoordinates.coord 0).map_target hvt)).1
  rw [modelCutoff, (steepStep_neckRadius closedBall_subset_target _).1 h3]
  refine steepStep_of_le ?_
  have h4 := mem_ball_zero_iff.1 hv
  rw [h2, norm_mul, Complex.norm_ofNat] at h4
  linarith

/-- The step is one off the coordinate at the puncture. -/
theorem modelCutoff_eq_one {e : AngleTorus} (he : e ∉ (Stab.torusCoordinates.coord 0).source) :
    modelCutoff e = 1 := by
  have h1 := (coord_torusShift (torusShift e)).1
  rw [torusShift_torusShift] at h1
  rw [h1, not_and, not_lt] at he
  by_cases hs : torusShift e ∈ torusCoordinate.source
  · rw [modelCutoff, (steepStep_neckRadius closedBall_subset_target _).1 hs,
      steepStep_of_one_le (he hs)]
  · rw [modelCutoff, neckRadius, if_neg, steepStep_of_one_le le_rfl]
    rintro ⟨v, hv, hve⟩
    exact hs (hve ▸ torusCoordinate.map_target (closedBall_subset_target hv))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {z : OpenPartialHomeomorph S ℂ} {ε : ℝ}

/-- **The path on the connected sum is the split path of the model.** -/
theorem exists_modelSum_intertwinesPaths (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hε : ε ∈ Ioc (0 : ℝ) (1 / 16))
    (hε' : ε ∈ Ioo (0 : ℝ) (1 / 4)) {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] {e₁ : OpenPartialHomeomorph S S'}
    {e₂ : OpenPartialHomeomorph AngleTorus S'} (h : IsPlumbing z torusCoordinate ε e₁ e₂) {d : ℕ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
      (∃ a ∈ points x, a ∈ z.symm '' closedBall 0 1) → ∀ v : Fin d → ℂ, J s x v = Complex.I • v) :
    ∃ F : Stab.ModelSurface (neckCoordinates hzm hz hε) ≃ₜ S', MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F.symm ∧
      (∀ x ∈ e₁.source, F (Stab.oldMap (neckCoordinates hzm hz hε) x) = e₁ x) ∧
      (∀ y, torusShift y ∈ (Stab.newMap (neckCoordinates hzm hz hε)).source →
        F (Stab.newMap (neckCoordinates hzm hz hε) (torusShift y)) = e₂ y) ∧
      IntertwinesPaths F (Stab.neckBasePath (neckCoordinates hzm hz hε) modelCutoff J)
        (steepPath hz closedBall_subset_target hε' h J) := by
  set c := neckCoordinates hzm hz hε
  have hc : (c.coord 0).target = ball 0 4 := neckCoordinates_target hzm hz hε
  obtain ⟨F, hF, hF', hF₁, hF₂⟩ := exists_modelSum hzm hz hε h
  refine ⟨F, hF, hF', hF₁, hF₂, ?_⟩
  let σ : Stab.ModelSurface c ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨F.toEquiv, (Transport.contMDiff_omega hF).of_le le_top,
      (Transport.contMDiff_omega hF').of_le le_top⟩
  obtain ⟨hf, hf'⟩ := Stab.contMDiffOn_oldPiece c
  obtain ⟨hg, hg'⟩ := contMDiffOn_outerPart hz hε' h
  have hε0 := hε.1
  have hε16 := hε.2
  have hsq : 2 * ε ≤ √ε := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq' : √ε ≤ 1 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hnew : ∀ y ∈ (Stab.newMap c).source, F (Stab.newMap c y) = e₂ (torusShift y) :=
      fun y hy => by
    have := hF₂ (torusShift y)
    rw [torusShift_torusShift] at this
    exact this hy
  have he₂ : ∀ y ∈ (Stab.newMap c).source, torusShift y ∈ e₂.source := fun y hy => by
    rw [← torusShift_torusShift y, torusShift_mem_newMap_source c hc] at hy
    rw [h.2.1]
    rintro ⟨v, hv, hvy⟩
    have hvt := closedBall_subset_target
      (closedBall_subset_closedBall (show ε ≤ 1 by linarith) hv)
    rw [← hvy, torusCoordinate.right_inv hvt] at hy
    linarith [hy (torusCoordinate.map_target hvt), mem_closedBall_zero_iff.1 hv]
  refine intertwinesPaths_splitPath (Stab.isOpen_torusBand c) (Stab.disjoint_oldPiece_torusBand c)
    (isOpen_torusSide closedBall_subset_target hε' h) (disjoint_outerPart_torusSide hz hε' h)
    hf hf' hg hg' σ ?_ (fun x hx => hF₁ x hx.1) ?_ (fun e => ?_) (fun e he => ?_) ?_
  · rw [Stab.oldPiece_source, outerPart_source hz hε' h]
    refine compl_subset_compl.2 ((image_neckCoordinates_subset hzm hz hε (by norm_num)).trans
      (image_mono (closedBall_subset_closedBall ?_)))
    linarith
  · rintro _ ⟨y, ⟨hy, hy3⟩, rfl⟩
    refine ⟨torusShift y, ?_, (hnew y hy).symm⟩
    rintro ⟨v, hv, hvy⟩
    have hv' := mem_closedBall_zero_iff.1 hv
    have hvt := closedBall_subset_target (mem_closedBall_zero_iff.2 (by linarith : ‖v‖ ≤ 1))
    obtain ⟨h1, h2⟩ := coord_torusShift (torusShift y)
    rw [torusShift_torusShift, ← hvy, torusCoordinate.right_inv hvt] at h1 h2
    refine hy3 ⟨_, mem_closedBall_zero_iff.2 ?_, (Stab.torusCoordinates.coord 0).left_inv
      (h1.2 ⟨torusCoordinate.map_target hvt, by linarith⟩)⟩
    rw [h2, norm_mul, Complex.norm_ofNat]
    linarith
  · rw [Stab.torusFunction]
    split_ifs with he
    · have hy := (Stab.newMap c).map_target he
      have hσ : σ e = e₂ (torusShift ((Stab.newMap c).symm e)) := by
        rw [← hnew _ hy, (Stab.newMap c).right_inv he]
        rfl
      rw [hσ, steepCutoff, indicator_of_mem (e₂.map_source (he₂ _ hy)), e₂.left_inv (he₂ _ hy)]
      rfl
    · by_cases ht : σ e ∈ e₂.target
      · rw [steepCutoff, indicator_of_mem ht]
        have hn : torusShift (e₂.symm (σ e)) ∉ (Stab.newMap c).source := fun hy => he (by
          have h1 := hF₂ _ hy
          rw [e₂.right_inv ht] at h1
          exact F.injective h1 ▸ (Stab.newMap c).map_source hy)
        rw [torusShift_mem_newMap_source c hc, Classical.not_imp, not_lt] at hn
        rw [(steepStep_neckRadius closedBall_subset_target _).1 hn.1, steepStep_of_le]
        linarith [hn.2]
      · exact indicator_of_notMem ht _
  · exact (Stab.contMDiff_torusFunction hc contMDiff_modelCutoff
      fun e he => modelCutoff_eq_zero he).2 e fun h' => he (Stab.torusCore_subset_band c hc h')
  · rintro s hs x ⟨a, ha, -, ha₂⟩
    rw [outerPart_source hz hε' h, notMem_compl_iff] at ha₂
    exact hJ s hs x ⟨a, ha, image_mono (closedBall_subset_closedBall (by linarith)) ha₂⟩

attribute [local instance] TorusNeckSum.topology TorusNeckSum.chartedSpace
  TorusNeckSum.riemannSurface TorusNeckSum.nonempty

/-- **The connected sums of the datum are models of long necks**, with the path of the datum. -/
theorem exists_model_steepDatum {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {z : OpenPartialHomeomorph D.Surface ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
    (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (ε : Ioo (0 : ℝ) (1 / 4)) (hε : ε.1 ∈ Ioc (0 : ℝ) (1 / 16)) :
    ∃ F : Stab.ModelSurface (neckCoordinates hzm hz hε) ≃ₜ
        (steepDatum hzm hz hdisj hnear hJ).ConnectedSum ε,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F.symm ∧
      (∀ x ∈ ((steepDatum hzm hz hdisj hnear hJ).oldPart ε).source,
        F (Stab.oldMap (neckCoordinates hzm hz hε) x) =
          (steepDatum hzm hz hdisj hnear hJ).oldPart ε x) ∧
      (∀ y, torusShift y ∈ (Stab.newMap (neckCoordinates hzm hz hε)).source →
        F (Stab.newMap (neckCoordinates hzm hz hε) (torusShift y)) =
          (steepDatum hzm hz hdisj hnear hJ).newPart ε y) ∧
      IntertwinesPaths F (Stab.neckBasePath (neckCoordinates hzm hz hε) modelCutoff J)
        ((steepDatum hzm hz hdisj hnear hJ).path ε) := by
  have := compactSpace_surface D
  refine exists_modelSum_intertwinesPaths hzm hz hε ε.2 (torusNeckSum hzm hz ε).isPlumbing
    fun s hs x hx v => hJ.2.1 s hs x ?_ v
  obtain ⟨a, ha, had⟩ := hx
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
  exact hnear p ⟨k, had⟩

end FurtherTheory.FloerNaturality.Placement

end
