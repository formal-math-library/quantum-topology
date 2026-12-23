/-
Local isometries of hyperbolic space into a complete hyperbolic manifold.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.CoverIsometry
import Canon.Lemmas.Hyperbolic.Rigidity.DevelopingCoverLift
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Riemannian.Geometrisation.HyperboloidCurvature

/-!
# Local isometries are developing covers

A smooth map of hyperbolic space into itself that preserves the metric is an isometry.  So two
local isometries from hyperbolic space to a complete connected manifold of curvature `-1` differ by
an isometry of hyperbolic space, and each of them is a covering.

* `Hyperbolic.HyperboloidCoord.IsModel.exists_isometryEquiv_of_metric_eq`: a local isometry of
  hyperbolic space is an isometry.
* `Hyperbolic.IsDevelopingCover.exists_isometryEquiv_comp_eq`: two local isometries to a hyperbolic
  manifold differ by an isometry.
* `Hyperbolic.IsDevelopingCover.of_metric_eq`: a local isometry is a developing cover.
-/

open Set Filter Metric Manifold
open scoped Topology ContDiff ENNReal Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

open HyperboloidCoord (metric IsModel)

variable {n : ℕ} {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)}

namespace HyperboloidCoord

/-- A smooth map that preserves the metric of the hyperboloid preserves the distances near each
point. -/
theorem IsModel.exists_ball_dist_eq (hm : IsModel c)
    {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hτ : ContDiff ℝ ∞ τ)
    (hτm : ∀ v a b, metric (τ v) (fderiv ℝ τ v a) (fderiv ℝ τ v b) = metric v a b) (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball x r, ∀ b ∈ ball x r,
      dist (hm.toHomeomorph.symm (τ (c a))) (hm.toHomeomorph.symm (τ (c b))) = dist a b := by
  obtain ⟨h, hh, -⟩ := exists_hyperbolicMetric n
  set H := hm.toHomeomorph
  have hH : ∀ a, H.symm (c a) = a := H.symm_apply_apply
  have hinj : Function.Injective (fderiv ℝ τ (c x)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hu0 => ?_
    have hpos : 0 < metric (c x) u u := (h.pos (c x) u hu0).trans_eq (hh _ _ _)
    rw [← hτm, hu, map_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨P, hP, hPeq⟩ := isLocalDiffeomorphAt_of_hasFDerivAt_bijective (x := c x)
    (.of_forall fun y => hτ.contDiffAt) (hτ.differentiable (by simp) _).hasFDerivAt
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ τ (c x)).toLinearMap)).1 hinj⟩
  have hΞ : IsMetricChart h P.toOpenPartialHomeomorph :=
    ⟨P.contMDiffOn_toFun, P.contMDiffOn_invFun, fun p hp v w => by
      have he : P =ᶠ[𝓝 p] τ := (hPeq.eventuallyEq_of_mem (P.open_source.mem_nhds hp)).symm
      have hd : mfderiv (𝓡 n) (𝓡 n) P p = fderiv ℝ τ p := by
        rw [he.mfderiv_eq, mfderiv_eq_fderiv]
      have hp' : P p = τ p := he.self_of_nhds
      refine Eq.trans ?_ (hh p v w).symm
      refine Eq.trans ?_ (hτm p v w)
      change metric (P p) (mfderiv (𝓡 n) (𝓡 n) P p v) (mfderiv (𝓡 n) (𝓡 n) P p w) = _
      rw [hd, hp']
      rfl⟩
  have hid : IsMetricChart h (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) :=
    ⟨contMDiffOn_id, contMDiffOn_id, fun p _ v w => by
      refine Eq.trans ?_ (hh p v w).symm
      change metric p (mfderiv (𝓡 n) (𝓡 n) id p v) (mfderiv (𝓡 n) (𝓡 n) id p w) = _
      rw [mfderiv_id]
      rfl⟩
  obtain ⟨r, hr, hri, hrd⟩ := hΞ.exists_isometric_ball hm hP
  obtain ⟨s, hs, hsi, hsd⟩ := hid.exists_isometric_ball hm (mem_univ (c x))
  have hs' : ∀ a ∈ ball x (min r s), _ := fun a ha => (hsi (c a)).2 ⟨mem_univ _, by
    change dist (H.symm (c a)) (H.symm (c x)) < s
    rw [hH, hH]
    exact lt_of_lt_of_le ha (min_le_right _ _)⟩
  have hx : x ∈ ball x (min r s) := mem_ball_self (lt_min hr hs)
  have hr' : ∀ a ∈ ball x (min r s), _ := fun a ha =>
    (hsd (c x) (c a) (hs' x hx) (hs' a ha)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by
      change dist (H.symm (c x)) (H.symm (c a)) < r
      rw [hH, hH, dist_comm]
      exact lt_of_lt_of_le ha (min_le_left _ _)))
  have hP' : ∀ a ∈ ball x (min r s), P (c a) = τ (c a) := fun a ha =>
    (hPeq ((hri (c a)).1 (hr' a ha)).1).symm
  refine ⟨min r s, lt_min hr hs, fun a ha b hb => ?_⟩
  have h1 := (hrd (c a) (c b) (hr' a ha) (hr' b hb)).symm.trans
    (hsd (c a) (c b) (hs' a ha) (hs' b hb))
  rw [ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg] at h1
  change dist (H.symm (P (c a))) (H.symm (P (c b))) = dist (H.symm (c a)) (H.symm (c b)) at h1
  rwa [hP' a ha, hP' b hb, hH, hH] at h1

open KillingHopf in
/-- **A local isometry of hyperbolic space is an isometry.**  A smooth map that preserves the metric
of the hyperboloid is an isometry of the model. -/
theorem IsModel.exists_isometryEquiv_of_metric_eq [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (hm : IsModel c) {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hτ : ContDiff ℝ ∞ τ)
    (hτm : ∀ v a b, metric (τ v) (fderiv ℝ τ v a) (fderiv ℝ τ v b) = metric v a b) :
    ∃ γ : X ≃ᵢ X, ∀ x, c (γ x) = τ (c x) := by
  set H := hm.toHomeomorph
  have hγ : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ γ : X ≃ᵢ X, ∀ a ∈ ball x r, H.symm (τ (c a)) = γ a :=
      fun x => by
    obtain ⟨r, hr, hd⟩ := hm.exists_ball_dist_eq hτ hτm x
    exact ⟨r, hr, hm.exists_isometryEquiv_eqOn isOpen_ball ⟨x, mem_ball_self hr⟩
      (φ := fun a => H.symm (τ (c a))) hd⟩
  have hiso : ∀ γ : X ≃ᵢ X, LocIsoOn γ univ := fun γ x _ =>
    ⟨1, one_pos, fun a _ b _ => γ.dist_eq a b, γ.image_ball x 1⟩
  have hφ : LocIsoOn (fun a => H.symm (τ (c a))) univ := fun x _ => by
    obtain ⟨r, hr, γ, hγ⟩ := hγ x
    exact ⟨r, hr, IsoOnBall.congr ⟨fun a _ b _ => γ.dist_eq a b, γ.image_ball x r⟩ hr hγ⟩
  obtain ⟨x₀, -⟩ := hm.surjective 0
  obtain ⟨r, hr, γ, hγ₀⟩ := hγ x₀
  have : ContractibleSpace X := H.contractibleSpace
  have h := LocIsoOn.eqOn hm isPreconnected_univ hφ (hiso γ) (mem_univ x₀)
    (eventually_of_mem (ball_mem_nhds x₀ hr) hγ₀)
  refine ⟨γ, fun x => ?_⟩
  rw [← h (mem_univ x)]
  exact H.apply_symm_apply _

end HyperboloidCoord

namespace IsDevelopingCover

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {hm : IsModel c} {Φ Ψ : EuclideanSpace ℝ (Fin n) → M}

/-- **Two local isometries from hyperbolic space differ by an isometry.**  A smooth map from
hyperbolic space that pulls the metric back to the metric of the hyperboloid is the developing cover
after an isometry. -/
theorem exists_isometryEquiv_comp_eq [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (hΨ : IsDevelopingCover hm g Ψ) (hΦ : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ)
    (hΦm : ∀ v a b : EuclideanSpace ℝ (Fin n), g.inner (Φ v) (mfderiv (𝓡 n) (𝓡 n) Φ v a)
      (mfderiv (𝓡 n) (𝓡 n) Φ v b) = metric v a b) :
    ∃ γ : X ≃ᵢ X, ∀ x, Φ (c x) = Ψ (c (γ x)) := by
  set H := hm.toHomeomorph
  obtain ⟨hsc, hlpc⟩ := simplyConnectedSpace hm
  obtain ⟨o, -⟩ := hm.surjective 0
  obtain ⟨w, hw⟩ := hΨ.surjective (Φ (c o))
  obtain ⟨q, rfl⟩ := hm.surjective w
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hΨ.isCoveringMap_comp.existsUnique_continuousMap_lifts
    (⟨fun x => Φ (c x), hΦ.continuous.comp hm.continuous⟩ : C(X, M)) o q hw
  have hF' : ∀ x, Ψ (c (F x)) = Φ (c x) := congrFun hF
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => c (F (H.symm v)) with hτd
  have hτc : Continuous τ := hm.continuous.comp (F.continuous.comp H.symm.continuous)
  have hτ' : ∀ v, Ψ (τ v) = Φ v := fun v =>
    (hF' (H.symm v)).trans (congrArg Φ (H.apply_symm_apply v))
  have hτs : ContDiff ℝ ∞ τ := contMDiff_iff_contDiff.1 fun v => by
    obtain ⟨s, hs, hev⟩ := hΨ.exists_localInverse (τ v)
    rw [hτ'] at hs
    refine (hs.comp v (hΦ v)).congr_of_eventuallyEq ?_
    filter_upwards [(hτc.tendsto v).eventually hev] with w hw
    rw [Function.comp_apply, ← hτ', hw]
  have hτm : ∀ v a b, metric (τ v) (fderiv ℝ τ v a) (fderiv ℝ τ v b) = metric v a b :=
      fun v a b => by
    let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) Φ v
    let C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) Ψ (τ v)
    have h1 : mfderiv (𝓡 n) (𝓡 n) (Ψ ∘ τ) v = C.comp (fderiv ℝ τ v) := by
      rw [mfderiv_comp v ((hΨ.contMDiff _).mdifferentiableAt (by simp))
        (hτs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    rw [show Ψ ∘ τ = Φ from funext hτ'] at h1
    have hk : ∀ u, C (fderiv ℝ τ v u) = A u := fun u =>
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h1.symm
    have hpt : ∀ (y : M), y = Ψ (τ v) → ∀ a b : EuclideanSpace ℝ (Fin n),
        g.inner y a b = g.inner (Ψ (τ v)) a b := by
      rintro _ rfl a b
      rfl
    calc metric (τ v) (fderiv ℝ τ v a) (fderiv ℝ τ v b)
        = g.inner (Ψ (τ v)) (C (fderiv ℝ τ v a)) (C (fderiv ℝ τ v b)) :=
          (hΨ.metric_eq _ _ _).symm
      _ = g.inner (Ψ (τ v)) (A a) (A b) := by rw [hk a, hk b]
      _ = g.inner (Φ v) (A a) (A b) := (hpt _ (hτ' v).symm _ _).symm
      _ = metric v a b := hΦm _ _ _
  obtain ⟨γ, hγ⟩ := hm.exists_isometryEquiv_of_metric_eq hτs hτm
  exact ⟨γ, fun x => by rw [hγ, hτ']⟩

/-- A developing cover after an isometry of the model is a developing cover. -/
theorem of_isometryEquiv [Nontrivial (EuclideanSpace ℝ (Fin n))] (hΨ : IsDevelopingCover hm g Ψ)
    {γ : X ≃ᵢ X} (hγ : ∀ x, Φ (c x) = Ψ (c (γ x))) : IsDevelopingCover hm g Φ := by
  set H := hm.toHomeomorph
  obtain ⟨F, hF, hFc, hFm⟩ := hm.exists_contDiff_apply γ
  obtain ⟨G, hG, hGc, -⟩ := hm.exists_contDiff_apply γ.symm
  obtain rfl : Φ = Ψ ∘ F := funext fun v => by
    obtain ⟨x, rfl⟩ := hm.surjective v
    rw [hγ, Function.comp_apply, hFc]
  have hGF : ∀ v, G (F v) = v := fun v => by
    obtain ⟨x, rfl⟩ := hm.surjective v
    rw [hFc, hGc, γ.symm_apply_apply]
  have he : F = H.symm.trans (γ.toHomeomorph.trans H) := funext fun v => by
    obtain ⟨x, rfl⟩ := hm.surjective v
    exact (hFc x).trans (congrArg (fun y => c (γ y)) (H.symm_apply_apply x).symm)
  refine ⟨?_, ?_, hΨ.contMDiff.comp hF.contMDiff, fun v => ?_, fun v a b => ?_, fun p q hpq => ?_⟩
  · rw [he]
    exact hΨ.isCoveringMap.comp_homeomorph _
  · rw [he]
    exact hΨ.surjective.comp (Homeomorph.surjective _)
  · obtain ⟨s, hs, hev⟩ := hΨ.exists_localInverse (F v)
    refine ⟨G ∘ s, hG.contMDiff.contMDiffAt.comp _ hs, ?_⟩
    filter_upwards [(hF.continuous.tendsto v).eventually hev] with w hw
    rw [Function.comp_apply, Function.comp_apply, hw, hGF]
  · have hd : mfderiv (𝓡 n) (𝓡 n) (Ψ ∘ F) v =
        (mfderiv (𝓡 n) (𝓡 n) Ψ (F v)).comp (fderiv ℝ F v) := by
      rw [mfderiv_comp v (hΨ.contMDiff.mdifferentiableAt (by simp))
        (hF.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    rw [hd]
    exact (hΨ.metric_eq (F v) _ _).trans (hFm v a b)
  · rw [hγ, hγ] at hpq
    obtain ⟨δ, hδ, hδΨ⟩ := hΨ.exists_deck _ _ hpq
    refine ⟨(γ.trans δ).trans γ.symm, ?_, fun x => ?_⟩
    · change γ.symm (δ (γ p)) = q
      rw [hδ, γ.symm_apply_apply]
    · change (Ψ ∘ F) (c (γ.symm (δ (γ x)))) = _
      rw [hγ, γ.apply_symm_apply, hδΨ, ← hγ]

/-- **A local isometry from hyperbolic space is a developing cover**, when the manifold has one. -/
theorem of_metric_eq [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (hΨ : IsDevelopingCover hm g Ψ) (hΦ : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ)
    (hΦm : ∀ v a b : EuclideanSpace ℝ (Fin n), g.inner (Φ v) (mfderiv (𝓡 n) (𝓡 n) Φ v a)
      (mfderiv (𝓡 n) (𝓡 n) Φ v b) = metric v a b) :
    IsDevelopingCover hm g Φ := by
  obtain ⟨γ, hγ⟩ := hΨ.exists_isometryEquiv_comp_eq hΦ hΦm
  exact hΨ.of_isometryEquiv hγ

end IsDevelopingCover

end Hyperbolic
