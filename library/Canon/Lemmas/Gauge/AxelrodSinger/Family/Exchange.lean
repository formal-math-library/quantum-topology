/-
The exchange of the points near the diagonal, with a parameter.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.FamilyForms
import Canon.Lemmas.Gauge.AxelrodSinger.Family.FamilyPrimitive
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValueAngular

/-!
# The exchange of the points in polar coordinates with parameter

In polar coordinates `(y, r, u)` of a pair of points the exchanged pair is `(y + r u, r, -u)`.  At
the face the place is kept and the angular form changes sign, so a form with the value `θ` of the
place less a multiple of the angular form becomes a form with the value `θ` plus that multiple.

## Main definitions and results

* `Gauge.AxelrodSinger.familyExchange`: the exchange in the coordinates.
* `Gauge.AxelrodSinger.hasFaceValue_exchange`: the value of the exchanged form.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The exchange of the points in polar coordinates with parameter. -/
def familyExchange (q : ℝ × PolarSpace) : ℝ × PolarSpace :=
  (q.1, q.2.1 + q.2.2.1 • q.2.2.2, q.2.2.1, -q.2.2.2)

theorem contDiff_familyExchange : ContDiff ℝ ∞ familyExchange :=
  contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).add
    (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).smul
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).neg))

/-- The reversal of the direction. -/
def directionReversal : ℝ × PolarSpace →L[ℝ] ℝ × PolarSpace :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))))

@[simp] theorem directionReversal_apply (q : ℝ × PolarSpace) :
    directionReversal q = (q.1, q.2.1, q.2.2.1, -q.2.2.2) := rfl

theorem fderiv_familyExchange (q w : ℝ × PolarSpace) :
    fderiv ℝ familyExchange q w =
      (w.1, w.2.1 + (q.2.2.1 • w.2.2.2 + w.2.2.1 • q.2.2.2), w.2.2.1, -w.2.2.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × PolarSpace => q.2.2.1) _ q :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2.2)).comp q
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))))
  have h2 : HasFDerivAt (fun q : ℝ × PolarSpace => q.2.2.2) _ q :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2.2)).comp q
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))))
  have hy : HasFDerivAt (fun q : ℝ × PolarSpace => q.2.1) _ q :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
  have h : HasFDerivAt familyExchange _ q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk ((hy.add (h1.smul h2)).prodMk (h1.prodMk h2.neg))
  rw [h.fderiv]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The exchanged coordinates are those of the exchanged pair. -/
theorem familyChartPair_familyExchange (x₀ : M) (q : ℝ × PolarSpace) :
    familyChartPair x₀ (familyExchange q) =
      ((familyChartPair x₀ q).1, (familyChartPair x₀ q).2.swap) := by
  simp [familyChartPair, familyExchange, chartPair, Manifold.polarMap, Prod.swap]

omit [IsManifold (𝓡 3) ∞ M] in
theorem familyExchange_mem {x₀ : M} {U : Set M} {q : ℝ × PolarSpace}
    (hq : q ∈ univ ×ˢ chartPairDomain x₀ U) :
    familyExchange q ∈ univ ×ˢ chartPairDomain x₀ U := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hq
  have hc := congrArg Prod.snd (familyChartPair_familyExchange x₀ q)
  simp only [familyChartPair] at hc
  refine ⟨mem_univ _, h2, ?_, ?_, ?_, neg_ne_zero.2 h5⟩
  · show (q.2.1 + q.2.2.1 • q.2.2.2) + q.2.2.1 • -q.2.2.2 ∈ _
    simpa using h1
  · show (chartPair x₀ (familyExchange q).2).1 ∈ U
    rw [hc]
    exact h4
  · show (chartPair x₀ (familyExchange q).2).2 ∈ U
    rw [hc]
    exact h3

/-- The direction of polar coordinates with parameter is differentiable. -/
theorem differentiableAt_familyDirection (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (x₀ : M) {q : ℝ × PolarSpace} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    DifferentiableAt ℝ
      (fun y : ℝ × PolarSpace => framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2)) q := by
  have h := ((contMDiffAt_framingTransition hd _).comp q
    (contMDiffAt_faceMap hτ x₀ hq)).mdifferentiableAt (by simp)
  rw [show framingTransition τ ∘ faceMap τ x₀ =
    fun y => framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2) from
      funext (framingTransition_faceMap x₀)] at h
  exact mdifferentiableAt_iff_differentiableAt.1 h

/-- The connection of polar coordinates with parameter is differentiable. -/
theorem differentiableAt_familyConnection (hd : IsFamilyData o τ α) (x₀ : M)
    {q : ℝ × PolarSpace} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    DifferentiableAt ℝ (familyConnection α x₀) q := by
  have h1 : DifferentiableAt ℝ (fun z : ℝ × E₃ => (α (z.1, (extChartAt (𝓡 3) x₀).symm z.2)).comp
      ((ContinuousLinearMap.fst ℝ ℝ E₃).prod ((tangentCoordChange (𝓡 3) x₀
        ((extChartAt (𝓡 3) x₀).symm z.2) ((extChartAt (𝓡 3) x₀).symm z.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ E₃)))) (q.1, q.2.1) :=
    ((hd.smooth_form x₀).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds
      ⟨mem_univ _, hq⟩)).differentiableAt (by simp)
  have h2 := (DifferentiableAt.comp (f := fun y : ℝ × PolarSpace => (y.1, y.2.1)) q h1
    (differentiableAt_fst.prodMk (differentiableAt_fst.comp _ differentiableAt_snd))).clm_comp
      (differentiableAt_const (c := (ContinuousLinearMap.fst ℝ ℝ PolarSpace).prod
        ((ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃)).comp (ContinuousLinearMap.snd ℝ ℝ PolarSpace))))
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

/-- **The angular form of the reversed direction**, with parameter. -/
theorem angularForm_directionReversal (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (x₀ : M) {q : ℝ × PolarSpace} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hu : q.2.2.2 ≠ 0) :
    (angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2)) (familyConnection α x₀)
        (directionReversal q)).compContinuousLinearMap directionReversal =
      -angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
        (familyConnection α x₀) q := by
  have hG : (fun y => framedDirection x₀ (τ (directionReversal y).1)
      ((directionReversal y).2.1, (directionReversal y).2.2.2)) =
        fun y => -framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2) := funext fun y => by
    show framedDirection x₀ (τ y.1) (y.2.1, -y.2.2.2) = _
    simp only [framedDirection]
    exact (congrArg _ (map_neg _ _)).trans (map_neg _ _)
  have hα : (fun y => (familyConnection α x₀ (directionReversal y)).comp directionReversal) =
      familyConnection α x₀ := funext fun y => rfl
  rw [← angularForm_comp_linear directionReversal
    (differentiableAt_familyDirection hd hτ x₀ (q := directionReversal q) hq)
    (framedDirection_ne_zero _ x₀ (z := q.2.1) (u := -q.2.2.2) hq (neg_ne_zero.2 hu))
    (differentiableAt_familyConnection hd x₀ (q := directionReversal q) hq), hG, hα,
    angularForm_neg]

/-- **The value of the exchanged form.**  If on the face a form has the value of a form `θ` of the
place less `c` times the angular form, the exchanged form has that of `θ` plus `c` times the
angular form. -/
theorem hasFaceValue_exchange (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (x₀ : M) {U : Set M} (hU : IsOpen U)
    (θ : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) y [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ)
    {η : (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] ℝ}
    (h : HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
      familyFace η fun q =>
        (show (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ from
          Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) θ q) -
          c • angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
            (familyConnection α x₀) q) :
    HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
      familyFace
      (Manifold.pullback familyModel familyModel (fun z : ℝ × (M × M) => (z.1, z.2.swap)) η)
      fun q =>
        (show (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ from
          Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) θ q) +
          c • angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
            (familyConnection α x₀) q := by
  have hdom : IsOpen ((univ : Set ℝ) ×ˢ chartPairDomain x₀ U) :=
    isOpen_univ.prod (isOpen_chartPairDomain x₀ hU)
  have hR : ∀ q : ℝ × PolarSpace, q.2.2.1 = 0 → familyExchange q = directionReversal q :=
    fun q h0 => by simp [familyExchange, h0]
  have hdR : ∀ q : ℝ × PolarSpace, q.2.2.1 = 0 → ∀ w,
      fderiv ℝ familyExchange q (familyFace w) = directionReversal (familyFace w) :=
    fun q h0 w => by simp [fderiv_familyExchange, h0]
  obtain ⟨F, hF, hFp, hFf⟩ := h.comp (R := familyExchange)
    (dom' := univ ×ˢ chartPairDomain x₀ U) (ℓ' := familyDepth) (π' := familyFace) hdom
    (fun q hq _ => (contMDiffAt_familyChartPair hq.2.1 hq.2.2.1).mdifferentiableAt (by simp))
    contDiff_familyExchange.contDiffOn (fun q hq => familyExchange_mem hq)
    (fun q _ hpos => hpos) fun q _ h0 => ⟨h0, fun w => by
      rw [hdR q h0]
      exact familyFace_of_depth_eq_zero rfl⟩
  have hswap : ContMDiff familyModel familyModel ∞ fun z : ℝ × (M × M) => (z.1, z.2.swap) :=
    contMDiff_fst.prodMk ((contMDiff_snd.comp contMDiff_snd).prodMk
      (contMDiff_fst.comp contMDiff_snd))
  refine ⟨F, hF, fun q hq hpos => ?_, fun q hq h0 => ?_⟩
  · rw [hFp q hq hpos, pullback_pullback_at ((hswap _).mdifferentiableAt (by simp))
      ((contMDiffAt_familyChartPair hq.2.1 hq.2.2.1).mdifferentiableAt (by simp)) η]
    exact pullback_eq_of_eventuallyEq η
      (Eventually.of_forall fun y => familyChartPair_familyExchange x₀ y)
  · rw [hFf q hq h0]
    refine ContinuousAlternatingMap.ext fun w => ?_
    set v : Fin 2 → ℝ × PolarSpace := fun i => familyFace (w i)
    have hNd : (fun i => fderiv ℝ familyExchange q (v i)) = fun i => directionReversal (v i) :=
      funext fun i => hdR q h0 (w i)
    have hp : Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) θ
        (directionReversal q) (fun i => directionReversal (v i)) =
          Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) θ q v := by
      refine (pullback_apply (familyPlace x₀) θ _ _).trans
        (Eq.trans ?_ (pullback_apply (familyPlace x₀) θ _ _).symm)
      rw [(hasMFDerivAt_familyPlace (q := directionReversal q) hq.2.1).mfderiv,
        (hasMFDerivAt_familyPlace hq.2.1).mfderiv]
      rfl
    have ha := congrArg (fun A : (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ => A v)
      (angularForm_directionReversal hd hτ x₀ hq.2.1 hq.2.2.2.2.2)
    show (Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) θ
        (familyExchange q) fun i => fderiv ℝ familyExchange q (v i)) -
      c * (angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
        (familyConnection α x₀) (familyExchange q) fun i => fderiv ℝ familyExchange q (v i)) =
      Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) θ q v +
        c * angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
          (familyConnection α x₀) q v
    rw [hNd, hR q h0, hp]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      ContinuousAlternatingMap.neg_apply] at ha
    rw [ha]
    ring

end Gauge.AxelrodSinger

end
