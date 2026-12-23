/-
A manifold covered by hyperbolic space through a local isometry is complete.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.CoverIsometry
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicQuotient
import Canon.Lemmas.Riemannian.Geometrisation.MetricCover

/-!
# The converse of the Killing–Hopf theorem

A complete manifold of curvature `-1` is covered by hyperbolic space through a local isometry.
Conversely a manifold with such a covering is complete and has curvature `-1`.

* `Hyperbolic.HyperboloidCoord.ofReal_arcosh_le_riemannianEDist`: the distance of the hyperboloid
  is at most the Riemannian distance of its metric.
* `Hyperbolic.IsDevelopingCover.isComplete`: a manifold with a developing cover is complete.
* `Hyperbolic.IsDevelopingCover.hasConstantCurvature`: it has curvature `-1`.
* `Hyperbolic.exists_isDevelopingCover_of_deck`: a smooth quotient of hyperbolic space by isometries
  has a metric for which the quotient map is a developing cover.
-/

open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff ENNReal Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

variable {n : ℕ}

/-- A local isometry to the hyperboloid does not increase distances. -/
theorem HyperboloidCoord.ofReal_arcosh_le_riemannianEDist {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {h : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x)} {φ : N → EuclideanSpace ℝ (Fin n)}
    (hφ : ContMDiff (𝓡 n) (𝓡 n) 1 φ)
    (hh : ∀ x a, h.inner x a a =
      HyperboloidCoord.metric (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x a) (mfderiv (𝓡 n) (𝓡 n) φ x a))
    (x y : N) :
    letI : Bundle.RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    ENNReal.ofReal (Real.arcosh (HyperboloidCoord.lorentzProd (HyperboloidCoord.lift (φ x))
      (HyperboloidCoord.lift (φ y)))) ≤ riemannianEDist (𝓡 n) x y := by
  let _ : Bundle.RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hL
  refine le_trans ?_ hlen.le
  rw [← hγ0, ← hγ1, pathELength_eq_lintegral_mfderivWithin_Icc]
  refine (HyperboloidCoord.ofReal_arcosh_le_lintegral (σ := φ ∘ γ) zero_le_one
    (contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn hγ))).trans
      (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_))
  have hc : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (φ ∘ γ) (Icc 0 1) t =
      (mfderiv (𝓡 n) (𝓡 n) φ (γ t)).comp (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 1) t) :=
    mfderiv_comp_mfderivWithin t (hφ.mdifferentiableAt one_ne_zero)
      ((hγ t ht).mdifferentiableWithinAt one_ne_zero)
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hd : derivWithin (φ ∘ γ) (Icc 0 1) t = mfderiv (𝓡 n) (𝓡 n) φ (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 1) t 1) := by
    rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin, hc]
    rfl
  rw [← ofReal_norm, norm_eq_sqrt_real_inner, hd]
  exact congrArg (fun s => ENNReal.ofReal √s) (hh _ _).symm

namespace IsDevelopingCover

variable {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)}
  {hm : HyperboloidCoord.IsModel c} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {Φ : EuclideanSpace ℝ (Fin n) → M}

/-- A manifold covered by hyperbolic space through a local isometry has curvature `-1`. -/
theorem hasConstantCurvature (hΦ : IsDevelopingCover hm g Φ) :
    Riemannian.HasConstantCurvature g (-1) := by
  obtain ⟨h, hh, hhc⟩ := HyperboloidCoord.exists_hyperbolicMetric n
  exact hhc.of_comap_surjective hΦ.contMDiff hΦ.surjective fun v a b =>
    (hh v a b).trans (hΦ.metric_eq v a b).symm

/-- **A manifold covered by hyperbolic space through a local isometry is complete.** -/
theorem isComplete [T2Space M] (hΦ : IsDevelopingCover hm g Φ) : Riemannian.IsComplete g := by
  obtain ⟨h, hh, -⟩ := HyperboloidCoord.exists_hyperbolicMetric n
  have hp : Riemannian.IsPullbackMetric g h Φ :=
    ⟨hΦ.isLocalDiffeomorph, fun v a b => (hh v a b).trans (hΦ.metric_eq v a b).symm⟩
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : Bundle.RiemannianBundle (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x) :=
    ⟨h.toRiemannianMetric⟩
  have : ProperSpace X := hm.properSpace
  intro u hu
  obtain ⟨N, hN⟩ := hu 1 one_pos
  obtain ⟨a, ha⟩ := hΦ.surjective (u N)
  set H := hm.toHomeomorph
  -- the sequence stays in the image of a closed ball
  have hK : ∀ m ≥ N, u m ∈ Φ '' (H '' closedBall (H.symm a) 1) := fun m hm' => by
    obtain ⟨b, hb, hab⟩ := hp.exists_lift_riemannianEDist_lt hΦ.isCoveringMap (a := a) (y := u m)
      (r := ENNReal.ofReal 1) (ha ▸ hN N le_rfl m hm')
    refine ⟨b, ⟨H.symm b, ?_, H.apply_symm_apply b⟩, hb⟩
    have h1 := (HyperboloidCoord.ofReal_arcosh_le_riemannianEDist (φ := id) contMDiff_id
      (fun v a => by rw [mfderiv_id]; exact hh v a a) a b).trans_lt hab
    rw [ENNReal.ofReal_lt_ofReal_iff one_pos] at h1
    rw [mem_closedBall, dist_comm, ← Real.arcosh_cosh (x := dist _ _) dist_nonneg,
      ← hm.lorentzProd_lift]
    refine le_of_eq_of_le ?_ h1.le
    exact congrArg₂ (fun a b => Real.arcosh (HyperboloidCoord.lorentzProd
      (HyperboloidCoord.lift a) (HyperboloidCoord.lift b))) (H.apply_symm_apply a)
        (H.apply_symm_apply b)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := Riemannian.isContinuousRiemannianBundle g
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hc : CauchySeq u := EMetric.cauchySeq_iff.2 <|
    (Riemannian.forall_ofReal_iff (P := fun r => ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      riemannianEDist (𝓡 n) (u m) (u k) < r)
      (fun a b hab ⟨N, hN⟩ => ⟨N, fun m hm k hk => (hN m hm k hk).trans_le hab⟩)).1 hu
  obtain ⟨x, -, hx⟩ := (((isCompact_closedBall (H.symm a) 1).image H.continuous).image
    hΦ.isCoveringMap.continuous).exists_clusterPt (f := map u atTop)
    (le_principal_iff.2 (mem_map.2 ((eventually_ge_atTop N).mono hK)))
  exact ⟨x, Riemannian.tendsto_riemannianEDist_of_tendsto g (le_nhds_of_cauchy_adhp hc hx)⟩

end IsDevelopingCover

/-- **The hyperbolic metric of a quotient of hyperbolic space.**  If any two points with the same
image under a smooth covering by hyperbolic space are exchanged by an isometry that the covering does
not see, the manifold has a metric for which the covering is a local isometry. -/
theorem exists_isDevelopingCover_of_deck {X : Type*} [MetricSpace X]
    {c : X → EuclideanSpace ℝ (Fin n)} [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (hm : HyperboloidCoord.IsModel c) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {Φ : EuclideanSpace ℝ (Fin n) → M} (hΦ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ Φ)
    (hc : IsCoveringMap Φ) (hs : Function.Surjective Φ)
    (hdeck : ∀ p q, Φ (c p) = Φ (c q) → ∃ γ : X ≃ᵢ X, γ p = q ∧ ∀ x, Φ (c (γ x)) = Φ (c x)) :
    ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x), IsDevelopingCover hm g Φ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨h, hh, -⟩ := HyperboloidCoord.exists_hyperbolicMetric n
  have hinv : ∀ a b, Φ a = Φ b → ∀ v w v' w' : EuclideanSpace ℝ (Fin n),
      (mfderiv (𝓡 n) (𝓡 n) Φ a v : EuclideanSpace ℝ (Fin n)) = mfderiv (𝓡 n) (𝓡 n) Φ b v' →
      (mfderiv (𝓡 n) (𝓡 n) Φ a w : EuclideanSpace ℝ (Fin n)) = mfderiv (𝓡 n) (𝓡 n) Φ b w' →
      h.inner a v w = h.inner b v' w' := by
    intro a b hab v w v' w' hv hw
    obtain ⟨x, rfl⟩ := hm.surjective a
    obtain ⟨y, rfl⟩ := hm.surjective b
    obtain ⟨γ, rfl, hγ⟩ := hdeck x y hab
    obtain ⟨F, hF, hFc, hFm⟩ := hm.exists_contDiff_apply γ
    have hΦF : Φ ∘ F = Φ := funext fun z => by
      obtain ⟨u, rfl⟩ := hm.surjective z
      rw [Function.comp_apply, hFc, hγ]
    rw [← hFc] at hv hw ⊢
    have hd : ∀ u, mfderiv (𝓡 n) (𝓡 n) Φ (c x) u =
        mfderiv (𝓡 n) (𝓡 n) Φ (F (c x)) (fderiv ℝ F (c x) u) := fun u => by
      have h1 := mfderiv_comp (c x) (hΦ.mdifferentiable hn (F (c x)))
        (hF.contMDiff.mdifferentiableAt hn)
      rw [hΦF, mfderiv_eq_fderiv] at h1
      exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h1
    have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) Φ (F (c x))) :=
      (hΦ.mfderivToContinuousLinearEquiv hn _).injective
    refine (hh _ v w).trans (Eq.trans ?_ (hh _ v' w').symm)
    rw [← hinj ((hd v).symm.trans hv), ← hinj ((hd w).symm.trans hw)]
    exact (hFm _ v w).symm
  obtain ⟨g, hg⟩ := Riemannian.exists_metric_of_surjective h hΦ hs hinv
  refine ⟨g, hc, hs, hΦ.contMDiff, fun v => ?_, fun v a b => (hg v a b).trans (hh v a b), hdeck⟩
  obtain ⟨P, hP, hPeq⟩ := hΦ v
  refine ⟨P.symm, P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds ?_), ?_⟩
  · rw [hPeq hP]
    exact P.map_source hP
  · filter_upwards [P.open_source.mem_nhds hP] with w hw
    rw [hPeq hw]
    exact P.left_inv hw

end Hyperbolic
