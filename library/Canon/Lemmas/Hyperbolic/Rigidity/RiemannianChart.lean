/-
Charts of a manifold of curvature minus one into hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.HyperboloidLength
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Riemannian.ConstantCurvature
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Charts into hyperbolic space

Let `g` be a Riemannian metric of constant curvature `-1` on a manifold `M`, and let `X` be a
model of hyperbolic space with coordinates `c : X → E`.

* `Hyperbolic.exists_isMetricChart`: every point has a chart into `E` that carries `g` to the
  metric of the hyperboloid.
* `Hyperbolic.IsMetricChart.exists_isometric_ball`: such a chart, read in `X`, maps a small ball of
  the Riemannian distance isometrically onto a ball of `X`.
-/

open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace ENNReal Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

open HyperboloidCoord (lift lorentzProd IsModel)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The partial homeomorphism `Ξ` is smooth with a smooth inverse and carries the metric `g` to
the metric of the hyperboloid. -/
structure IsMetricChart (Ξ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Ξ Ξ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Ξ.symm Ξ.target
  metric_eq : ∀ p ∈ Ξ.source, ∀ v w : TangentSpace (𝓡 n) p,
    HyperboloidCoord.metric (Ξ p) (mfderiv (𝓡 n) (𝓡 n) Ξ p v) (mfderiv (𝓡 n) (𝓡 n) Ξ p w) =
      g.inner p v w

/-- **Every point of a manifold of curvature `-1` has a chart into the hyperboloid.** -/
theorem exists_isMetricChart (hg : Riemannian.HasConstantCurvature g (-1)) (x : M) :
    ∃ Ξ, IsMetricChart g Ξ ∧ x ∈ Ξ.source := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he
  have hea : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hG := Riemannian.isMetricOn_chartMetric g hea
  have hxe : x ∈ e.source := mem_chart_source _ x
  obtain ⟨V, ψ, hVo, hxV, hVU, hψ, hψg⟩ := exists_develop hG (fun y hy => hg e hea y hy)
    (e.map_source hxe)
  have hequiv : ∀ y ∈ V, ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt ψ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y := by
    intro y hy
    have hinj : Function.Injective (fderiv ℝ ψ y).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hu0 => ?_
      have h := hG.pos y (hVU hy) u hu0
      rw [hψg y hy, show fderiv ℝ ψ y u = 0 from hu, map_zero] at h
      exact lt_irrefl _ h
    refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
    exact ((hψ.differentiable (by simp)) y).hasFDerivAt
  obtain ⟨L, hL⟩ := hequiv _ hxV
  set P := (hψ.contDiffAt.toOpenPartialHomeomorph ψ hL (by simp)).restrOpen V hVo with hP
  have hPf : ⇑P = ψ := rfl
  have hPV : P.source ⊆ V := fun y hy => hy.2
  have hPsymm : ContDiffOn ℝ ∞ P.symm P.target := fun z hz => by
    obtain ⟨L', hL'⟩ := hequiv _ (hPV (P.map_target hz))
    exact (P.contDiffAt_symm hz (by rw [hPf]; exact hL') (by rw [hPf]; exact hψ.contDiffAt))
      |>.contDiffWithinAt
  have hmem : x ∈ (e.trans P).source :=
    ⟨hxe, hψ.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp), hxV⟩
  refine ⟨e.trans P, ⟨?_, ?_, ?_⟩, hmem⟩
  · exact (hψ.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hea)).mono
        fun p hp => hp.1))
  · exact (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hea)).comp
      (hPsymm.contMDiffOn.mono fun z hz => hz.1) fun z hz => hz.2
  · intro p hp v w
    have hpe : p ∈ e.source := hp.1
    have hdm : MDifferentiableAt (𝓡 n) (𝓡 n) e p :=
      (mdifferentiable_of_mem_atlas (I := 𝓡 n) hea).mdifferentiableAt hpe
    have hd : mfderiv (𝓡 n) (𝓡 n) (ψ ∘ e) p =
        (fderiv ℝ ψ (e p)).comp (mfderiv (𝓡 n) (𝓡 n) e p) := by
      rw [mfderiv_comp p (hψ.contMDiff.mdifferentiableAt (by simp)) hdm, mfderiv_eq_fderiv]
      rfl
    show HyperboloidCoord.metric (ψ (e p)) (mfderiv (𝓡 n) (𝓡 n) (ψ ∘ e) p v)
      (mfderiv (𝓡 n) (𝓡 n) (ψ ∘ e) p w) = g.inner p v w
    rw [hd]
    exact (hψg (e p) (hPV hp.2) _ _).symm.trans
      (Riemannian.chartMetric_apply_mfderiv g hea hpe v w)

namespace IsMetricChart

variable {g} {Ξ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hΞ : IsMetricChart g Ξ)

include hΞ

/-- The inverse of a metric chart carries the metric of the hyperboloid to `g`. -/
theorem metric_symm_eq {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Ξ.target)
    (a b : EuclideanSpace ℝ (Fin n)) :
    g.inner (Ξ.symm v) (mfderiv (𝓡 n) (𝓡 n) Ξ.symm v a) (mfderiv (𝓡 n) (𝓡 n) Ξ.symm v b) =
      HyperboloidCoord.metric v a b := by
  have hm : Ξ.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hΞ.contMDiffOn.mdifferentiableOn (by simp), hΞ.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) Ξ.symm v
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) Ξ (Ξ.symm v)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ _ := hm.comp_symm_deriv hv
  have key : ∀ a, B (A a) = a := fun a => congrArg (fun L : _ →L[ℝ] _ => L a) hBA
  calc g.inner (Ξ.symm v) (A a) (A b)
      = HyperboloidCoord.metric (Ξ (Ξ.symm v)) (B (A a)) (B (A b)) :=
        (hΞ.metric_eq _ (Ξ.map_target hv) _ _).symm
    _ = HyperboloidCoord.metric v a b := by rw [key a, key b, Ξ.right_inv hv]

variable {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)}

/-- **A metric chart is isometric on small balls** of the Riemannian distance. -/
theorem exists_isometric_ball [T2Space M] (hm : IsModel c) {x : M} (hx : x ∈ Ξ.source) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ r : ℝ, 0 < r ∧
      (∀ a, riemannianEDist (𝓡 n) x a < ENNReal.ofReal r ↔
        a ∈ Ξ.source ∧ dist (hm.toHomeomorph.symm (Ξ a)) (hm.toHomeomorph.symm (Ξ x)) < r) ∧
      ∀ a b, riemannianEDist (𝓡 n) x a < ENNReal.ofReal r →
        riemannianEDist (𝓡 n) x b < ENNReal.ofReal r →
        riemannianEDist (𝓡 n) a b =
          ENNReal.ofReal (dist (hm.toHomeomorph.symm (Ξ a)) (hm.toHomeomorph.symm (Ξ b))) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : ProperSpace X := hm.properSpace
  set H := hm.toHomeomorph with hH
  set χ : M → X := fun a => H.symm (Ξ a) with hχ
  have hnorm : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
      ‖v‖ₑ = ENNReal.ofReal √(g.inner p v v) := fun p v => by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hcd : ∀ v w, dist (H.symm v) (H.symm w) =
      Real.arcosh (lorentzProd (lift v) (lift w)) := fun v w => by
    rw [← Real.arcosh_cosh (x := dist _ _) dist_nonneg, ← hm.lorentzProd_lift]
    exact congrArg₂ (fun a b => Real.arcosh (lorentzProd (lift a) (lift b)))
      (H.apply_symm_apply v) (H.apply_symm_apply w)
  obtain ⟨R, hR, hRt⟩ : ∃ R : ℝ, 0 < R ∧ closedBall (χ x) R ⊆ H ⁻¹' Ξ.target := by
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((Ξ.open_target.preimage H.continuous).mem_nhds (x := χ x)
        (by simpa [hχ] using Ξ.map_source hx))
    exact ⟨R, hR, hsub⟩
  set K : Set M := Ξ.symm '' (H '' closedBall (χ x) R) with hK
  have hKc : IsClosed K := ((((isCompact_closedBall _ _).image H.continuous)).image_of_continuousOn
    (Ξ.continuousOn_symm.mono (by rintro _ ⟨z, hz, rfl⟩; exact hRt hz))).isClosed
  have hKmem : ∀ a ∈ K, a ∈ Ξ.source ∧ dist (χ a) (χ x) ≤ R := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨Ξ.map_target (hRt hz), ?_⟩
    simpa [hχ, Ξ.right_inv (hRt hz)] using hz
  set O : Set M := Ξ.source ∩ χ ⁻¹' ball (χ x) R with hO
  have hOo : IsOpen O :=
    (H.symm.continuous.comp_continuousOn Ξ.continuousOn).isOpen_inter_preimage Ξ.open_source
      isOpen_ball
  have hOK : O ⊆ K := fun a ha =>
    ⟨Ξ a, ⟨χ a, ball_subset_closedBall ha.2, H.apply_symm_apply _⟩, Ξ.left_inv ha.1⟩
  -- a path in `K` is at least as long as the distance of its ends in the model
  have hlen : ∀ (γ : ℝ → M) (t₁ : ℝ), 0 ≤ t₁ → ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 t₁) →
      MapsTo γ (Icc 0 t₁) K →
      ENNReal.ofReal (dist (χ (γ 0)) (χ (γ t₁))) ≤ pathELength (𝓡 n) γ 0 t₁ := by
    intro γ t₁ ht₁ hγ hγK
    rcases ht₁.eq_or_lt with rfl | ht₁'
    · simp
    have hsrc : MapsTo γ (Icc 0 t₁) Ξ.source := fun t ht => (hKmem _ (hγK ht)).1
    have hσ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (Ξ ∘ γ) (Icc 0 t₁) :=
      (hΞ.contMDiffOn.of_le (by simp)).comp hγ hsrc
    rw [hcd, pathELength_eq_lintegral_mfderivWithin_Icc]
    refine (HyperboloidCoord.ofReal_arcosh_le_lintegral (σ := Ξ ∘ γ) ht₁
      (contMDiffOn_iff_contDiffOn.1 hσ)).trans
      (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_))
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) t₁) t :=
      (uniqueDiffOn_Icc ht₁' t ht).uniqueMDiffWithinAt
    have hc : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (Ξ ∘ γ) (Icc 0 t₁) t =
        (mfderiv (𝓡 n) (𝓡 n) Ξ (γ t)).comp
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 t₁) t) :=
      mfderiv_comp_mfderivWithin t
        ((hΞ.contMDiffOn.contMDiffAt (Ξ.open_source.mem_nhds (hsrc ht))).mdifferentiableAt
          (by simp)) ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
    have hd : derivWithin (Ξ ∘ γ) (Icc 0 t₁) t = mfderiv (𝓡 n) (𝓡 n) Ξ (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 t₁) t 1) := by
      rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin, hc]
      rfl
    rw [hnorm, hd]
    exact congrArg (fun s => ENNReal.ofReal √s) (hΞ.metric_eq _ (hsrc ht) _ _)
  -- a short path that starts near `x` stays in the chart
  have hstay : ∀ (γ : ℝ → M) (ρ : ℝ), ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1) → γ 0 ∈ O →
      dist (χ (γ 0)) (χ x) + ρ ≤ R → pathELength (𝓡 n) γ 0 1 < ENNReal.ofReal ρ →
      γ 1 ∈ O ∧ ENNReal.ofReal (dist (χ (γ 0)) (χ (γ 1))) ≤ pathELength (𝓡 n) γ 0 1 := by
    intro γ ρ hγ h0 hρ hlt
    have hall : MapsTo γ (Icc 0 1) O := by
      by_contra hnot
      obtain ⟨t, ht, htO⟩ : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ O := by
        simpa [MapsTo, and_assoc] using hnot
      have hclosed : IsClosed (Icc 0 1 ∩ γ ⁻¹' Oᶜ) :=
        hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hOo.isClosed_compl
      obtain ⟨t₁, ⟨ht₁, ht₁O⟩, hmin⟩ :=
        (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast ⟨t, ht, htO⟩
      have ht₁0 : 0 < t₁ := ht₁.1.lt_of_ne fun h => ht₁O (h ▸ h0)
      have hbefore : MapsTo γ (Ico 0 t₁) K := fun s hs => hOK <| by_contra fun hsO =>
        (not_le.2 hs.2) (hmin ⟨⟨hs.1, hs.2.le.trans ht₁.2⟩, hsO⟩)
      have hupto : MapsTo γ (Icc 0 t₁) K := by
        have := hbefore.closure_of_continuousOn (f := γ) (by
          rw [closure_Ico ht₁0.ne]
          exact hγ.continuousOn.mono (Icc_subset_Icc le_rfl ht₁.2))
        rwa [closure_Ico ht₁0.ne, hKc.closure_eq] at this
      obtain ⟨hs, hd⟩ := hKmem _ (hupto (right_mem_Icc.2 ht₁0.le))
      have hexit : R ≤ dist (χ (γ t₁)) (χ x) := not_lt.1 fun h => ht₁O ⟨hs, h⟩
      have h1 := (hlen γ t₁ ht₁0.le (hγ.mono (Icc_subset_Icc le_rfl ht₁.2)) hupto).trans
        (pathELength_mono le_rfl ht₁.2)
      have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 (h1.trans_lt hlt)
      linarith [dist_triangle (χ (γ t₁)) (χ (γ 0)) (χ x), dist_comm (χ (γ t₁)) (χ (γ 0))]
    exact ⟨hall (right_mem_Icc.2 zero_le_one),
      hlen γ 1 zero_le_one hγ fun t ht => hOK (hall ht)⟩
  -- the geodesics of the model give short paths
  have hshort : ∀ a b, a ∈ Ξ.source → b ∈ Ξ.source →
      dist (χ a) (χ x) + dist (χ a) (χ b) ≤ R →
      riemannianEDist (𝓡 n) a b ≤ ENNReal.ofReal (dist (χ a) (χ b)) := by
    intro a b ha hb hab
    obtain ⟨σ, hσ, hσ0, hσ1, hσd⟩ := HyperboloidCoord.exists_geodesic (Ξ a) (Ξ b)
    have hmem : MapsTo σ (Icc 0 1) Ξ.target := fun t ht => by
      have hd : dist (χ a) (H.symm (σ t)) = t * dist (χ a) (χ b) := by
        rw [hcd, hcd, (hσd t ht).2, Real.arcosh_cosh]
        exact mul_nonneg ht.1 (Real.arcosh_nonneg (HyperboloidCoord.one_le_lorentzProd_lift _ _))
      have := @hRt (H.symm (σ t)) (mem_closedBall.2 <| by
        linarith [dist_triangle (H.symm (σ t)) (χ a) (χ x), dist_comm (χ a) (H.symm (σ t)),
          mul_le_of_le_one_left (dist_nonneg (x := χ a) (y := χ b)) ht.2])
      simpa using this
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (Ξ.symm ∘ σ) (Icc 0 1) :=
      (hΞ.contMDiffOn_symm.of_le (by simp)).comp (hσ.of_le (by simp)).contMDiff.contMDiffOn hmem
    refine (riemannianEDist_le_pathELength hγ
      (by simp [hσ0, Ξ.left_inv ha]) (by simp [hσ1, Ξ.left_inv hb]) zero_le_one).trans ?_
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    refine le_trans (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (dist (χ a) (χ b)))
      measurableSet_Icc fun t ht => ?_) (by simp)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    have hc : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (Ξ.symm ∘ σ) (Icc 0 1) t =
        (mfderiv (𝓡 n) (𝓡 n) Ξ.symm (σ t)).comp
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) σ (Icc 0 1) t) :=
      mfderiv_comp_mfderivWithin t
        ((hΞ.contMDiffOn_symm.contMDiffAt (Ξ.open_target.mem_nhds (hmem ht))).mdifferentiableAt
          (by simp)) (hσ.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt hu
    have hd : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (Ξ.symm ∘ σ) (Icc 0 1) t 1 =
        mfderiv (𝓡 n) (𝓡 n) Ξ.symm (σ t) (deriv σ t) := by
      have hu' : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) σ (Icc 0 1) t 1 : EuclideanSpace ℝ (Fin n)) =
          deriv σ t := by
        rw [mfderivWithin_eq_fderivWithin]
        exact fderivWithin_derivWithin.trans
          ((hσ.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
      rw [hc]
      exact congrArg (mfderiv (𝓡 n) (𝓡 n) Ξ.symm (σ t)) hu'
    rw [hd, hnorm]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hcd]
    refine Eq.trans (congrArg Real.sqrt (hΞ.metric_symm_eq (hmem ht) _ _)) ?_
    exact (congrArg Real.sqrt (hσd t ht).1).trans (Real.sqrt_sq (Real.arcosh_nonneg
      (HyperboloidCoord.one_le_lorentzProd_lift _ _)))
  have hxO : x ∈ O := ⟨hx, mem_ball_self hR⟩
  set r := R / 4 with hr
  have hr0 : 0 < r := by positivity
  have hiff : ∀ a, riemannianEDist (𝓡 n) x a < ENNReal.ofReal r ↔
      a ∈ Ξ.source ∧ dist (χ a) (χ x) < r := by
    intro a
    constructor
    · intro h
      obtain ⟨γ, h0, h1, hγ, hlt⟩ := exists_lt_of_riemannianEDist_lt h
      obtain ⟨h2, h3⟩ := hstay γ r hγ (by rw [h0]; exact hxO)
        (by rw [h0, dist_self]; linarith) hlt
      rw [h1] at h2 h3
      rw [h0, dist_comm] at h3
      exact ⟨h2.1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 (h3.trans_lt hlt)⟩
    · rintro ⟨h1, h2⟩
      refine (hshort x a hx h1 (by rw [dist_self, zero_add, dist_comm]; linarith)).trans_lt ?_
      rw [dist_comm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 h2
  refine ⟨r, hr0, hiff, fun a b ha hb => ?_⟩
  obtain ⟨has, had⟩ := (hiff a).1 ha
  obtain ⟨hbs, hbd⟩ := (hiff b).1 hb
  have hab : dist (χ a) (χ b) < 2 * r := by
    linarith [dist_triangle_right (χ a) (χ b) (χ x)]
  have hle := hshort a b has hbs (by linarith)
  refine le_antisymm hle (le_of_forall_gt fun ρ hρ => ?_)
  obtain ⟨γ, h0, h1, hγ, hlt⟩ := exists_lt_of_riemannianEDist_lt (lt_min hρ
    (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hab)))
  obtain ⟨-, h3⟩ := hstay γ (2 * r) hγ (by rw [h0]; exact ⟨has, lt_of_lt_of_le had (by linarith)⟩)
    (by rw [h0]; linarith) (hlt.trans_le (min_le_right _ _))
  rw [h0, h1] at h3
  exact (h3.trans_lt hlt).trans_le (min_le_left _ _)

end IsMetricChart

end Hyperbolic

end
