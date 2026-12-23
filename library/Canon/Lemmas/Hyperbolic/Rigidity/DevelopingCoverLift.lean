/-
Lifts of isometries to hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.DeckIsometries
import Canon.Lemmas.Hyperbolic.Rigidity.RiemannianCover
import Canon.Riemannian.Isometry

/-!
# Lifts of isometries

Let `Φ` be a developing cover of a hyperbolic manifold `(M, g)` by a model `X`.

* `Hyperbolic.IsDevelopingCover.exists_isometryEquiv_eq_of_lift`: a lift of an isometry of
  manifolds is an isometry of the model.
-/

open Set Filter MeasureTheory Metric Manifold
open scoped Topology ContDiff RealInnerProductSpace ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

open HyperboloidCoord (lift lorentzProd IsModel)

variable {n : ℕ} {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)}

namespace HyperboloidCoord.IsModel

/-- A smooth map that preserves the hyperboloid metric does not increase distances. -/
theorem dist_symm_le (hm : IsModel c) {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hτ : ContDiff ℝ ∞ τ)
    (hτm : ∀ v a b, metric (τ v) (fderiv ℝ τ v a) (fderiv ℝ τ v b) = metric v a b) (p q : X) :
    dist (hm.toHomeomorph.symm (τ (c p))) (hm.toHomeomorph.symm (τ (c q))) ≤ dist p q := by
  set H := hm.toHomeomorph
  have hcd : ∀ a b : X, dist a b = Real.arcosh (lorentzProd (lift (c a)) (lift (c b))) :=
    fun a b => by rw [hm.lorentzProd_lift, Real.arcosh_cosh dist_nonneg]
  obtain ⟨σ, hσ, hσ0, hσ1, hσd⟩ := exists_geodesic (c p) (c q)
  have hc : ContDiffOn ℝ 1 (τ ∘ σ) (Icc 0 1) := ((hτ.comp hσ).of_le (by simp)).contDiffOn
  have h := ofReal_arcosh_le_lintegral zero_le_one hc
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal √(metric ((τ ∘ σ) t)
      (derivWithin (τ ∘ σ) (Icc 0 1) t) (derivWithin (τ ∘ σ) (Icc 0 1) t)) =
      ENNReal.ofReal (dist p q) := fun t ht => by
    have hd : HasDerivAt (τ ∘ σ) (fderiv ℝ τ (σ t) (deriv σ t)) t :=
      ((hτ.differentiable (by simp)) (σ t)).hasFDerivAt.comp_hasDerivAt t
        ((hσ.differentiable (by simp)) t).hasDerivAt
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), Function.comp_apply,
      hτm, (hσd t ht).1, Real.sqrt_sq (Real.arcosh_nonneg (one_le_lorentzProd_lift _ _)), hcd]
  rw [setLIntegral_congr_fun measurableSet_Icc hbound] at h
  simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one, Function.comp_apply, hσ0, hσ1] at h
  rw [hcd, show c (H.symm (τ (c p))) = τ (c p) from H.apply_symm_apply _,
    show c (H.symm (τ (c q))) = τ (c q) from H.apply_symm_apply _]
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h

end HyperboloidCoord.IsModel

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {hm : IsModel c} {Φ : EuclideanSpace ℝ (Fin n) → M} {Ψ : EuclideanSpace ℝ (Fin n) → N}

namespace IsDevelopingCover

/-- The developing cover as a covering map of the model. -/
theorem isCoveringMap_comp (hΦ : IsDevelopingCover hm g Φ) : IsCoveringMap fun x => Φ (c x) :=
  hΦ.isCoveringMap.comp_homeomorph hm.toHomeomorph

/-- A lift of an isometry does not increase distances in the model. -/
theorem dist_lift_le (hΦ : IsDevelopingCover hm g Φ) (hΨ : IsDevelopingCover hm h Ψ)
    {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hf : Riemannian.IsIsometry g h f) (F : C(X, X))
    (hF : ∀ x, Ψ (c (F x)) = f (Φ (c x))) (p q : X) : dist (F p) (F q) ≤ dist p q := by
  set H := hm.toHomeomorph
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => c (F (H.symm v)) with hτd
  have hτc : Continuous τ := hm.continuous.comp (F.continuous.comp H.symm.continuous)
  have hτ' : ∀ v, Ψ (τ v) = f (Φ v) := fun v => by
    rw [hτd, hF, show c (H.symm v) = v from H.apply_symm_apply v]
  have hτs : ContDiff ℝ ∞ τ := contMDiff_iff_contDiff.1 fun v => by
    obtain ⟨s, hs, hev⟩ := hΨ.exists_localInverse (τ v)
    rw [hτ'] at hs
    refine (hs.comp v ((f.contMDiff.comp hΦ.contMDiff) v)).congr_of_eventuallyEq ?_
    filter_upwards [(hτc.tendsto v).eventually hev] with w hw
    rw [Function.comp_apply, Function.comp_apply, ← hτ', hw]
  have hτm : ∀ v a b, HyperboloidCoord.metric (τ v) (fderiv ℝ τ v a) (fderiv ℝ τ v b) =
      HyperboloidCoord.metric v a b := fun v a b => by
    let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) Φ v
    let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) f (Φ v)
    let C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) Ψ (τ v)
    have h1 : mfderiv (𝓡 n) (𝓡 n) (Ψ ∘ τ) v = C.comp (fderiv ℝ τ v) := by
      rw [mfderiv_comp v ((hΨ.contMDiff _).mdifferentiableAt (by simp))
        (hτs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    have h2 : mfderiv (𝓡 n) (𝓡 n) (f ∘ Φ) v = B.comp A :=
      mfderiv_comp v ((f.contMDiff _).mdifferentiableAt (by simp))
        ((hΦ.contMDiff v).mdifferentiableAt (by simp))
    have key : C.comp (fderiv ℝ τ v) = B.comp A := by
      have h12 : Ψ ∘ τ = f ∘ Φ := funext hτ'
      rw [h12] at h1
      exact h1.symm.trans h2
    have hk : ∀ u, C (fderiv ℝ τ v u) = B (A u) := fun u =>
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) key
    have hpt : ∀ (y : N), y = Ψ (τ v) → ∀ a b : EuclideanSpace ℝ (Fin n),
        h.inner y a b = h.inner (Ψ (τ v)) a b := by
      rintro _ rfl a b
      rfl
    calc HyperboloidCoord.metric (τ v) (fderiv ℝ τ v a) (fderiv ℝ τ v b)
        = h.inner (Ψ (τ v)) (C (fderiv ℝ τ v a)) (C (fderiv ℝ τ v b)) :=
          (hΨ.metric_eq _ _ _).symm
      _ = h.inner (Ψ (τ v)) (B (A a)) (B (A b)) := by rw [hk a, hk b]
      _ = h.inner (f (Φ v)) (B (A a)) (B (A b)) := (hpt _ (hτ' v).symm _ _).symm
      _ = g.inner (Φ v) (A a) (A b) := hf _ _ _
      _ = HyperboloidCoord.metric v a b := hΦ.metric_eq _ _ _
  have hl : ∀ x, H.symm (τ (c x)) = F x := fun x => by
    rw [hτd]
    show H.symm (c (F (H.symm (c x)))) = F x
    rw [show H.symm (c x) = x from H.symm_apply_apply x]
    exact H.symm_apply_apply (F x)
  have := hm.dist_symm_le hτs hτm p q
  rwa [hl, hl] at this

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- A path-connected model is simply connected. -/
theorem simplyConnectedSpace (hm : IsModel c) :
    SimplyConnectedSpace X ∧ LocallyPathConnectedSpace X := by
  have : ContractibleSpace X := hm.toHomeomorph.contractibleSpace
  exact ⟨inferInstance, hm.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace⟩

/-- **A lift of an isometry of hyperbolic manifolds is an isometry of the model.** -/
theorem exists_isometryEquiv_eq_of_lift (hΦ : IsDevelopingCover hm g Φ)
    (hΨ : IsDevelopingCover hm h Ψ) {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hf : Riemannian.IsIsometry g h f)
    (F : C(X, X)) (hF : ∀ x, Ψ (c (F x)) = f (Φ (c x))) :
    ∃ γ : X ≃ᵢ X, ∀ x, γ x = F x := by
  obtain ⟨hsc, hlpc⟩ := simplyConnectedSpace hm
  have hfs : Riemannian.IsIsometry h g f.symm := fun y v w => by
    let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) f.symm y
    let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) f (f.symm y)
    have h1 : mfderiv (𝓡 n) (𝓡 n) (f ∘ f.symm) y = A.comp B :=
      mfderiv_comp y ((f.contMDiff _).mdifferentiableAt (by simp))
        ((f.symm.contMDiff y).mdifferentiableAt (by simp))
    have h0 : (⇑f ∘ ⇑f.symm) = id := funext f.apply_symm_apply
    rw [h0, mfderiv_id] at h1
    have hk : ∀ u : EuclideanSpace ℝ (Fin n), A (B u) = u := fun u =>
      (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h1).symm
    have hpt : ∀ (y' : N), y' = y → ∀ a b : EuclideanSpace ℝ (Fin n),
        h.inner y' a b = h.inner y a b := by
      rintro _ rfl a b
      rfl
    calc g.inner (f.symm y) (B v) (B w)
        = h.inner (f (f.symm y)) (A (B v)) (A (B w)) := (hf _ _ _).symm
      _ = h.inner y (A (B v)) (A (B w)) := hpt _ (f.apply_symm_apply y) _ _
      _ = h.inner y v w := by rw [hk v, hk w]
  obtain ⟨o, -⟩ := hm.surjective 0
  obtain ⟨F', ⟨hF'0, hF'⟩, -⟩ := hΦ.isCoveringMap_comp.existsUnique_continuousMap_lifts
    ((⟨f.symm, f.symm.continuous⟩ : C(N, M)).comp ⟨_, hΨ.isCoveringMap_comp.continuous⟩)
    (F o) o (by
      show Φ (c o) = f.symm (Ψ (c (F o)))
      rw [hF, f.symm_apply_apply])
  have hF'' : ∀ x, Φ (c (F' x)) = f.symm (Ψ (c x)) := congrFun hF'
  have hleft : ∀ x, F' (F x) = x := congrFun <|
    hΦ.isCoveringMap_comp.eq_of_comp_eq (F'.continuous.comp F.continuous) continuous_id
      (funext fun x => by
        show Φ (c (F' (F x))) = Φ (c x)
        rw [hF'', hF, f.symm_apply_apply]) o hF'0
  have hright : ∀ x, F (F' x) = x := congrFun <|
    hΨ.isCoveringMap_comp.eq_of_comp_eq (F.continuous.comp F'.continuous) continuous_id
      (funext fun x => by
        show Ψ (c (F (F' x))) = Ψ (c x)
        rw [hF, hF'', f.apply_symm_apply]) (F o) (by
          show F (F' (F o)) = F o
          rw [hleft])
  refine ⟨{ toFun := F, invFun := F', left_inv := hleft, right_inv := hright,
            isometry_toFun := Isometry.of_dist_eq fun p q => le_antisymm
              (dist_lift_le hΦ hΨ hf F hF p q) ?_ }, fun x => rfl⟩
  simpa only [hleft] using dist_lift_le hΨ hΦ hfs F' hF'' (F p) (F q)

end IsDevelopingCover

end Hyperbolic

end
