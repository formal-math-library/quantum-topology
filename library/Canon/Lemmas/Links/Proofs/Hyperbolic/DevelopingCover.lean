import Canon.Lemmas.Hyperbolic.Rigidity.DevelopingCoverLift
import Canon.Lemmas.Links.Hyperbolic.UniversalCovering
import Canon.Lemmas.Links.Proofs.Hyperbolic.IsometricChart

/-!
# The universal covering of a hyperbolic manifold: the two definitions agree

A complete hyperbolic manifold is covered by hyperbolic space through a local isometry. In
`Published.Hyperbolic.IsUniversalCovering` hyperbolic space is the upper sheet of the hyperboloid in
`ℝⁿ⁺¹`. In `Hyperbolic.IsDevelopingCover` it is `ℝⁿ`, the space of the first `n` coordinates on the
sheet, and the fibres are required to be orbits of isometries of a model of hyperbolic space. This
last condition follows from the others, because hyperbolic space is simply connected.

## Main results

* `Published.Links.DevelopingCover.isDevelopingCover_iff`: the two notions agree.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Bundle Hyperbolic.HyperboloidCoord
open Published.Links.IsometricChart

namespace Published.Links.DevelopingCover

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A smooth local homeomorphism with smooth local inverses is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_localInverse {Φ : EuclideanSpace ℝ (Fin n) → M}
    (hΦ : IsLocalHomeomorph Φ) (hs : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ)
    (hinv : ∀ v, ∃ s : M → EuclideanSpace ℝ (Fin n),
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ s (Φ v) ∧ ∀ᶠ w in 𝓝 v, s (Φ w) = w) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ Φ := by
  intro v
  obtain ⟨e, hv, rfl⟩ := hΦ v
  refine ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, hs.contMDiffOn, fun y hy => ?_⟩, hv,
    fun _ _ => rfl⟩
  obtain ⟨s, hs', hev⟩ := hinv (e.symm y)
  rw [e.right_inv hy] at hs'
  refine (hs'.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(e.symm.continuousAt hy).eventually hev, e.open_target.mem_nhds hy] with z hz hz'
  rw [e.right_inv hz'] at hz
  exact hz.symm

variable {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)} (hm : IsModel c)

include hm in
/-- An isometric diffeomorphism of the upper sheet of the hyperboloid is, in the first `n`
coordinates, an isometry of every model of hyperbolic space. -/
theorem exists_isometryEquiv
    (φ : SpaceForm.upperSheet n ≃ₘ⟮𝓡 n, 𝓡 n⟯ SpaceForm.upperSheet n)
    (hφ : ∀ (z : SpaceForm.upperSheet n) (v w : TangentSpace (𝓡 n) z),
      SpaceForm.hyperbolicMetric (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z w) =
        SpaceForm.hyperbolicMetric z v w) :
    ∃ γ : X ≃ᵢ X, ∀ x, c (γ x) = sheetDiffeomorph n (φ ((sheetDiffeomorph n).symm (c x))) := by
  set D := sheetDiffeomorph n with hD
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => D (φ (D.symm v))
  set σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => D (φ.symm (D.symm v))
  have hτ : ContDiff ℝ ∞ τ :=
    contMDiff_iff_contDiff.1 (D.contMDiff.comp (φ.contMDiff.comp D.symm.contMDiff))
  have hσ : ContDiff ℝ ∞ σ :=
    contMDiff_iff_contDiff.1 (D.contMDiff.comp (φ.symm.contMDiff.comp D.symm.contMDiff))
  have hτσ : ∀ v, τ (σ v) = v := fun v => by simp [τ, σ]
  have hστ : ∀ v, σ (τ v) = v := fun v => by simp [τ, σ]
  have hτm : ∀ v a b, metric (τ v) (fderiv ℝ τ v a) (fderiv ℝ τ v b) = metric v a b := by
    intro v a b
    have hD' := D.contMDiff.mdifferentiable (by simp)
    have hDs := D.symm.contMDiff.mdifferentiable (by simp)
    have hφ' := φ.contMDiff.mdifferentiable (by simp)
    have h1 : fderiv ℝ τ v = (mfderiv (𝓡 n) (𝓡 n) D (φ (D.symm v))).comp
        ((mfderiv (𝓡 n) (𝓡 n) φ (D.symm v)).comp (mfderiv (𝓡 n) (𝓡 n) D.symm v)) :=
      mfderiv_eq_fderiv.symm.trans ((hD' _).hasMFDerivAt.comp v
        ((hφ' _).hasMFDerivAt.comp v (hDs v).hasMFDerivAt)).mfderiv
    have h2 : (mfderiv (𝓡 n) (𝓡 n) D (D.symm v)).comp (mfderiv (𝓡 n) (𝓡 n) D.symm v) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← mfderiv_comp v (hD' _) (hDs v), show D ∘ D.symm = id from funext D.apply_symm_apply,
        mfderiv_id]
      rfl
    have h3 : ∀ w, mfderiv (𝓡 n) (𝓡 n) D (D.symm v) (mfderiv (𝓡 n) (𝓡 n) D.symm v w) = w :=
      fun w => DFunLike.congr_fun h2 w
    have h4 := metric_sheetDiffeomorph (D.symm v) (mfderiv (𝓡 n) (𝓡 n) D.symm v a)
      (mfderiv (𝓡 n) (𝓡 n) D.symm v b)
    rw [← hD, D.apply_symm_apply] at h4
    rw [h1]
    refine (metric_sheetDiffeomorph (φ (D.symm v)) _ _).trans ((hφ (D.symm v) _ _).trans ?_)
    refine h4.symm.trans ?_
    exact congrArg₂ (fun x y => metric v x y) (h3 a) (h3 b)
  have hσm : ∀ v a b, metric (σ v) (fderiv ℝ σ v a) (fderiv ℝ σ v b) = metric v a b := by
    intro v a b
    have h : (fderiv ℝ τ (σ v)).comp (fderiv ℝ σ v) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp v (hτ.differentiable (by simp) _) (hσ.differentiable (by simp) _),
        show τ ∘ σ = id from funext hτσ, fderiv_id]
    have h' : ∀ w, fderiv ℝ τ (σ v) (fderiv ℝ σ v w) = w := fun w => DFunLike.congr_fun h w
    have key := hτm (σ v) (fderiv ℝ σ v a) (fderiv ℝ σ v b)
    rw [h', h', hτσ] at key
    exact key.symm
  set H := hm.toHomeomorph
  have hc : ∀ v, c (H.symm v) = v := H.apply_symm_apply
  have hc' : ∀ x, H.symm (c x) = x := H.symm_apply_apply
  refine ⟨⟨⟨fun x => H.symm (τ (c x)), fun x => H.symm (σ (c x)), fun x => ?_, fun x => ?_⟩,
    Isometry.of_dist_eq fun x y => le_antisymm (hm.dist_symm_le hτ hτm x y) ?_⟩, fun x => hc _⟩
  · dsimp only
    rw [hc, hστ, hc']
  · dsimp only
    rw [hc, hτσ, hc']
  · have h := hm.dist_symm_le hσ hσm (H.symm (τ (c x))) (H.symm (τ (c y)))
    rw [hc, hc, hστ, hστ, hc', hc'] at h
    exact h

variable [IsManifold (𝓡 n) ∞ M] (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **The two notions of a universal covering agree.** A map `Φ` from `ℝⁿ` to a Riemannian manifold
satisfies `Hyperbolic.IsDevelopingCover` exactly when the map from the upper sheet of the
hyperboloid that applies `Φ` to the first `n` coordinates satisfies
`Published.Hyperbolic.IsUniversalCovering`. -/
theorem isDevelopingCover_iff (Φ : EuclideanSpace ℝ (Fin n) → M) :
    _root_.Hyperbolic.IsDevelopingCover hm g Φ ↔
      Published.Hyperbolic.IsUniversalCovering g (Φ ∘ sheetDiffeomorph n) := by
  set D := sheetDiffeomorph n
  have hD' : MDifferentiable (𝓡 n) (𝓡 n) D := D.contMDiff.mdifferentiable (by simp)
  have hd : MDifferentiable (𝓡 n) (𝓡 n) Φ → ∀ x u w,
      g.inner (Φ (D x)) (mfderiv (𝓡 n) (𝓡 n) (Φ ∘ D) x u) (mfderiv (𝓡 n) (𝓡 n) (Φ ∘ D) x w) =
        g.inner (Φ (D x)) (mfderiv (𝓡 n) (𝓡 n) Φ (D x) (mfderiv (𝓡 n) (𝓡 n) D x u))
          (mfderiv (𝓡 n) (𝓡 n) Φ (D x) (mfderiv (𝓡 n) (𝓡 n) D x w)) := fun h x u w => by
    rw [mfderiv_comp x (h _) (hD' x)]
    rfl
  constructor
  · intro h
    have hl := isLocalDiffeomorph_of_localInverse h.isCoveringMap.isLocalHomeomorph h.contMDiff
      h.exists_localInverse
    refine ⟨h.isCoveringMap.comp_homeomorph D.toHomeomorph, h.surjective.comp D.surjective,
      fun x => (D.isLocalDiffeomorph x).comp (𝓡 n) M (hl (D x)), fun x v w => ?_⟩
    exact (hd (h.contMDiff.mdifferentiable (by simp)) x v w).trans
      ((h.metric_eq _ _ _).trans (metric_sheetDiffeomorph x v w))
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hΦ : Φ = (Φ ∘ D) ∘ D.symm := funext fun v => congrArg Φ (D.apply_symm_apply v).symm
    have hl : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ Φ := by
      rw [hΦ]
      exact fun v => (D.symm.isLocalDiffeomorph v).comp (𝓡 n) M (h3 (D.symm v))
    refine ⟨?_, h2.of_comp, hl.contMDiff, fun v => ?_, fun v a b => ?_, fun p q hpq => ?_⟩
    · rw [hΦ]
      exact h1.comp_homeomorph D.symm.toHomeomorph
    · exact ⟨(hl v).localInverse, (hl v).localInverse_contMDiffAt,
        (hl v).localInverse_eventuallyEq_left⟩
    · obtain ⟨x, rfl⟩ := D.surjective v
      obtain ⟨u, rfl⟩ := (D.mfderivToContinuousLinearEquiv (by simp) x).surjective a
      obtain ⟨w, rfl⟩ := (D.mfderivToContinuousLinearEquiv (by simp) x).surjective b
      exact (hd (hl.mdifferentiable (by simp)) x u w).symm.trans
        ((h4 x u w).trans (metric_sheetDiffeomorph x u w).symm)
    · have hc : ∀ x, Φ (D (D.symm (c x))) = Φ (c x) := fun x =>
        congrArg Φ (D.apply_symm_apply (c x))
      obtain ⟨φ, hφ, hφp, hφm⟩ := Published.Hyperbolic.IsUniversalCovering.exists_isometry
        ⟨h1, h2, h3, h4⟩ ⟨h1, h2, h3, h4⟩ (x := D.symm (c p)) (y := D.symm (c q))
        ((hc p).trans (hpq.trans (hc q).symm))
      obtain ⟨γ, hγ⟩ := exists_isometryEquiv hm φ hφm
      exact ⟨γ, hm.injective ((hγ p).trans ((congrArg D hφp).trans (D.apply_symm_apply _))),
        fun x => (congrArg Φ (hγ x)).trans ((hφ _).trans (hc x))⟩

end Published.Links.DevelopingCover
