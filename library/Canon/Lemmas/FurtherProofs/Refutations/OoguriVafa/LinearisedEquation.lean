/-
The linearised Cauchy-Riemann equation in the coordinates of an embedded manifold.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.FieldsAlong
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# The linearised equation in coordinates

The linearised equation of a holomorphic curve is defined in charts.  A map to a complex vector
space whose differential is complex linear carries it to the Cauchy-Riemann equation there.

## Main results

* `FurtherProofs.OoguriVafa.mvfderiv_linearisedEquation`: the linearised equation in coordinates.
-/

open Set Filter Manifold SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : X → V} {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {T : V →L[ℝ] V}

/-- An almost complex structure is smooth in the chart at a point. -/
theorem contDiffAt_structureInChart (hJ : IsAlmostComplexStructure J) (x₀ : X) :
    ContDiffAt ℝ ∞ (structureInChart J x₀) (extChartAt 𝓘(ℝ, E) x₀ x₀) := by
  have h := ContMDiffAt.comp_of_eq ((contMDiffAt_hom_bundle _).1 (hJ.contMDiff x₀)).2
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds ((extChartAt 𝓘(ℝ, E) x₀).map_source
        (mem_extChartAt_source x₀)))) (extChartAt_to_inv (I := 𝓘(ℝ, E)) x₀)
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_extChartAt_symm x₀).preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀).mem_nhds (by simp))] with y hy
  exact (inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id id J (by simpa using hy)
    (by simpa using hy)).symm

/-- A map whose differential is complex linear near a point has, in the chart there, a differential
that is linear for the structure in this chart. -/
theorem eventually_fderiv_structureInChart {x₀ : X} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f x₀)
    (hfJ : ∀ᶠ x in 𝓝 x₀, ∀ v, mvfderiv 𝓘(ℝ, E) f x (J x v) = T (mvfderiv 𝓘(ℝ, E) f x v)) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) x₀ x₀), ∀ a,
      fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, E) x₀).symm y)) z (structureInChart J x₀ z a) =
        T (fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, E) x₀).symm y)) z a) := by
  have h0 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).tendsto
  rw [extChartAt_to_inv] at h0
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds
    ((extChartAt 𝓘(ℝ, E) x₀).map_source (mem_extChartAt_source x₀)), h0.eventually hfJ,
    h0.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp)))]
    with z hz hzJ hzf a
  set x := (extChartAt 𝓘(ℝ, E) x₀).symm z with hx
  have hxs : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have h := mvfderiv_eq_fderiv hzf hxs
  rw [hx, (extChartAt 𝓘(ℝ, E) x₀).right_inv hz, ← hx] at h
  have h1 : tangentCoordChange 𝓘(ℝ, E) x x₀ x (tangentCoordChange 𝓘(ℝ, E) x₀ x x a) = a :=
    (tangentCoordChange_comp ⟨⟨hxs, mem_extChartAt_source x⟩, hxs⟩).trans
      (tangentCoordChange_self hxs)
  exact (h _).symm.trans ((hzJ _).trans (congrArg T ((h _).trans (congrArg (fderiv ℝ _ z) h1))))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}
  {w : S → E}

/-- The derivative of a differential, at a moving point and in a moving direction. -/
theorem hasMFDerivAt_fderiv_apply {F : E → V} {c s : S → E}
    {A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {p : S} {H : E →L[ℝ] E →L[ℝ] V}
    (hc : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) c p A) (hs : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) s p B)
    (hF : HasFDerivAt (fderiv ℝ F) H (c p)) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, V) (fun q => fderiv ℝ F (c q) (s q)) p
      ((fderiv ℝ F (c p)).comp B + (H.comp A).flip (s p)) := by
  have h : HasFDerivAt (fun q : E × E => fderiv ℝ F q.1 q.2)
      ((fderiv ℝ F (c p)).comp (ContinuousLinearMap.snd ℝ E E) +
        (H.comp (ContinuousLinearMap.fst ℝ E E)).flip (s p)) (c p, s p) :=
    HasFDerivAt.clm_apply (c := fun q : E × E => fderiv ℝ F q.1)
      (hF.comp (c p, s p) (hasFDerivAt_fst (p := (c p, s p))))
      (hasFDerivAt_snd (p := (c p, s p)))
  exact h.hasMFDerivAt.comp p (f := fun q => (c q, s q)) ⟨hc.1.prodMk hs.1, hc.2.prodMk hs.2⟩

/-- **The linearised equation in coordinates.**  A map to a vector space whose differential is
complex linear near a point of a holomorphic curve carries the linearised equation there to the
Cauchy-Riemann equation. -/
theorem mvfderiv_linearisedEquation (hJ : IsAlmostComplexStructure J) {p : S}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f (u p))
    (hfJ : ∀ᶠ x in 𝓝 (u p), ∀ v, mvfderiv 𝓘(ℝ, E) f x (J x v) = T (mvfderiv 𝓘(ℝ, E) f x v))
    (hu : ∀ v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hw : IsSmoothAlong u w) (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv 𝓘(ℝ, E) f (u p) (linearisedEquation J u w p v) =
      mvfderiv (𝓡∂ 2) (fun q => mvfderiv 𝓘(ℝ, E) f (u q) (w q)) p v +
      T (mvfderiv (𝓡∂ 2) (fun q => mvfderiv 𝓘(ℝ, E) f (u q) (w q)) p (turn v)) := by
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  set y := extChartAt 𝓘(ℝ, E) (u p) (u p) with hy
  set F : E → V := fun z => f ((extChartAt 𝓘(ℝ, E) (u p)).symm z)
  set H : E →L[ℝ] E →L[ℝ] V := fderiv ℝ (fderiv ℝ F) y
  set N := structureInChart J (u p) with hN
  have hFs : ContDiffAt ℝ ∞ F y := contDiffAt_comp_extChartAt_symm hf le_rfl hx
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hsymm : ∀ a b, H a b = H b a := fun a b =>
    (hFs.isSymmSndFDerivAt (by simpa [minSmoothness_of_isRCLikeNormedField] using h2)).eq a b
  have hdF : HasFDerivAt (fderiv ℝ F) H y :=
    ((hFs.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)).hasFDerivAt
  have hN0 : N y = structureAt J (u p) := by
    refine ContinuousLinearMap.ext fun a => ?_
    simp only [hN, hy, structureInChart, (extChartAt 𝓘(ℝ, E) (u p)).left_inv hx,
      ContinuousLinearMap.comp_apply, tangentCoordChange_self hx]
  have hNd : HasFDerivAt N (fderiv ℝ N y) y :=
    ((contDiffAt_structureInChart hJ (u p)).differentiableAt (by simp)).hasFDerivAt
  -- the differential is complex linear near the point; this is differentiated
  have hTJ : ∀ᶠ z in 𝓝 y, ∀ a, fderiv ℝ F z (N z a) = T (fderiv ℝ F z a) :=
    eventually_fderiv_structureInChart hf hfJ
  have key : ∀ a b, fderiv ℝ F y (fderiv ℝ N y a b) + H a (N y b) = T (H a b) := fun a b => by
    have h3 := hdF.clm_apply (hNd.clm_apply (hasFDerivAt_const b y))
    have h4 := T.hasFDerivAt.comp y (hdF.clm_apply (hasFDerivAt_const b y))
    simpa using congrArg (fun L : E →L[ℝ] V => L a)
      (h3.unique (h4.congr_of_eventuallyEq (hTJ.mono fun z hz => hz b)))
  -- the field in the coordinates
  have hus := (contMDiff_field_iff.1 hw p).1.mdifferentiableAt (by simp)
  have hc : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) (fun q => extChartAt 𝓘(ℝ, E) (u p) (u q)) p
      (curveDeriv (E := E) u p) := by
    have h3 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E))
      (mem_chart_source _ (u p))).hasMFDerivAt.comp p hus.hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h3
    exact h3
  have hd := (hasMFDerivAt_fderiv_apply hc
      ((contMDiff_field_iff.1 hw p).2.mdifferentiableAt (by simp)).hasMFDerivAt
      hdF).congr_of_eventuallyEq (f₁ := fun q => mvfderiv 𝓘(ℝ, E) f (u q) (w q)) (by
    filter_upwards [hus.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (u p)).mem_nhds hx), hus.continuousAt.eventually
        ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp)))]
      with q hq hq'
    exact mvfderiv_eq_fderiv hq' hq _)
  have hdv : ∀ a, mvfderiv (𝓡∂ 2) (fun q => mvfderiv 𝓘(ℝ, E) f (u q) (w q)) p a =
      fderiv ℝ F y (alongDeriv u w p a) + H (curveDeriv u p a) (w p) := fun a =>
    (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] V => L a) hd.mfderiv).trans
      (congrArg (fun b => fderiv ℝ F y (alongDeriv u w p a) + H (curveDeriv u p a) b)
        (tangentCoordChange_self hx))
  have hf0 : ∀ a, mvfderiv 𝓘(ℝ, E) f (u p) a = fderiv ℝ F y a := fun a =>
    (mvfderiv_eq_fderiv (hf.of_le (by simp)) hx a).trans
      (congrArg (fderiv ℝ F y) (tangentCoordChange_self hx))
  have hk := key (w p) (curveDeriv u p (turn v))
  have hJJ : N y (curveDeriv u p (turn v)) = -curveDeriv u p v := by
    rw [hN0, hu]
    exact congrArg (fun L : E →L[ℝ] E => L (curveDeriv u p v)) (hJ.comp_self (u p))
  rw [hJJ, map_neg] at hk
  refine (hf0 _).trans (.trans ?_ (congrArg₂ (fun a b => a + T b) (hdv v) (hdv (turn v))).symm)
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply, map_add, ← hN0,
    hTJ.self_of_nhds, hsymm _ (w p), ← hk]
  abel

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
