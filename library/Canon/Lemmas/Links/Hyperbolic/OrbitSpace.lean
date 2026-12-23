import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Published.Hyperbolic.UniversalCovering

/-!
# Orbit spaces of hyperbolic space

A group of linear maps of `ℝⁿ⁺¹` that preserve the Lorentz form and the upper sheet of the
hyperboloid acts on hyperbolic `n`-space by isometries. If the action is free and properly
discontinuous, its orbit space is a hyperbolic manifold, and the orbit map is its universal
covering.
-/

open scoped Manifold ContDiff Topology
open Bundle SpaceForm Riemannian Riemannian.LocalModels

noncomputable section

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The parametrisation of the upper sheet by the open unit ball is smooth. -/
theorem contDiffAt_sheetParam {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    ContDiffAt ℝ ∞ (sheetParam (n := n)) y := by
  have h : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => 1 - ‖z‖ ^ 2) y :=
    contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  exact ((h1.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul
    (FinRealProjectiveSpace.contDiff_affineLift _).contDiffAt

/-- The inclusion of the upper sheet in `ℝⁿ⁺¹` is smooth. -/
theorem contMDiff_val_upperSheet :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) := by
  have h1 : (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) =
      sheetParam ∘ centralChart n := by
    funext q
    exact (sheetParam_centralProj q.2).symm
  rw [h1]
  intro p
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (centralChart n) p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) p)
  exact ContMDiffAt.comp p (contDiffAt_sheetParam (norm_centralProj_lt p.2)).contMDiffAt h2

/-- The central projection is smooth where the last coordinate does not vanish. -/
theorem contDiffAt_centralProj {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x (Fin.last n) ≠ 0) :
    ContDiffAt ℝ ∞ (centralProj (n := n)) x := by
  have h : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n + 1)) => fun i : Fin n =>
      x i.castSucc / x (Fin.last n)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff.contDiffAt).div
      ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff.contDiffAt) hx
  exact (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).contDiffAt.comp x h

/-- A map from the upper sheet to itself is smooth if it is the restriction of a linear map. -/
theorem contMDiff_of_linear {f : upperSheet n → upperSheet n}
    {A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ x, (f x : EuclideanSpace ℝ (Fin (n + 1))) = A x) : ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
  have hf : f = (centralChart n).symm ∘ fun x => centralProj (A x.1) := by
    funext x
    rw [Function.comp_apply, ← h]
    exact ((centralChart n).left_inv (Set.mem_univ (f x))).symm
  intro x
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x : upperSheet n => centralProj (A x.1)) x := by
    have hl : A x.1 (Fin.last n) ≠ 0 := by
      rw [← h]
      exact (f x).2.2.ne'
    exact ((contDiffAt_centralProj hl).comp x.1 A.contDiff.contDiffAt).contMDiffAt.comp x
      (contMDiff_val_upperSheet x)
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (centralChart n).symm (centralProj (A x.1)) := by
    rw [← h]
    exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x))
      ((centralChart n).map_source (Set.mem_univ (f x)))
  rw [hf]
  exact ContMDiffAt.comp x h2 h1

/-- If a map `f` of the upper sheet is locally the restriction of a linear map `A` that preserves
the Lorentz form, then in the central projection the derivative of `f` preserves the metric. -/
theorem centralMetric_fderiv_of_linear {z : upperSheet n}
    {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hA : ∀ u v, lorentzForm n (A u) (A v) = lorentzForm n u v)
    (hd : DifferentiableAt ℝ τ (centralChart n z)) (hb : ‖τ (centralChart n z)‖ < 1)
    (h : ∀ᶠ y in 𝓝 (centralChart n z), sheetParam (τ y) = A (sheetParam y))
    (u v : EuclideanSpace ℝ (Fin n)) :
    centralMetric (-1) (τ (centralChart n z)) (fderiv ℝ τ (centralChart n z) u)
      (fderiv ℝ τ (centralChart n z) v) = centralMetric (-1) (centralChart n z) u v := by
  have hz : ‖centralChart n z‖ < 1 := norm_centralProj_lt z.2
  have h1 : (fderiv ℝ sheetParam (τ (centralChart n z))).comp (fderiv ℝ τ (centralChart n z)) =
      A.comp (fderiv ℝ sheetParam (centralChart n z)) := by
    have h' : sheetParam ∘ τ =ᶠ[𝓝 (centralChart n z)] A ∘ sheetParam := h
    rw [← fderiv_comp _ (differentiableAt_sheetParam hb) hd, h'.fderiv_eq]
    exact (A.hasFDerivAt.comp _ (differentiableAt_sheetParam hz).hasFDerivAt).fderiv
  rw [← lorentzForm_fderiv_sheetParam hb, ← lorentzForm_fderiv_sheetParam hz,
    ← hA (fderiv ℝ sheetParam (centralChart n z) u)]
  exact congrArg₂ (fun a b => lorentzForm n a b) (DFunLike.congr_fun h1 u) (DFunLike.congr_fun h1 v)

/-- The upper sheet of the hyperboloid is locally compact. -/
theorem locallyCompactSpace_upperSheet : LocallyCompactSpace (upperSheet n) :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) _

attribute [local instance] locallyCompactSpace_upperSheet

/-- Let a group `G` act freely and properly discontinuously on hyperbolic `n`-space by linear maps
that preserve the Lorentz form. Then the orbit space is a smooth manifold with a Riemannian metric
for which the orbit map is a universal covering by hyperbolic space. -/
theorem exists_isUniversalCovering_quotientMk (G : Type*) [Group G] [MulAction G (upperSheet n)]
    [ProperlyDiscontinuousSMul G (upperSheet n)] [ContinuousConstSMul G (upperSheet n)]
    [IsCancelSMul G (upperSheet n)]
    (hG : ∀ k : G, ∃ A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      (∀ u v, lorentzForm n (A u) (A v) = lorentzForm n u v) ∧
        ∀ x : upperSheet n, ((k • x : upperSheet n) : EuclideanSpace ℝ (Fin (n + 1))) = A x) :
    ∃ (_ : IsManifold (𝓡 n) ∞ (MulAction.orbitRel.Quotient G (upperSheet n)))
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : MulAction.orbitRel.Quotient G (upperSheet n) => TangentSpace (𝓡 n) x)),
      IsUniversalCovering g (Quotient.mk (MulAction.orbitRel G (upperSheet n))) := by
  set f : upperSheet n → MulAction.orbitRel.Quotient G (upperSheet n) :=
    Quotient.mk (MulAction.orbitRel G (upperSheet n)) with hf
  have hcov : IsCoveringMap f :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G)
      (E := upperSheet n)).isCoveringMap
  have hloc : IsLocalHomeomorph f := hcov.isLocalHomeomorph
  have hsurj : Function.Surjective f := Quotient.mk_surjective
  have hsmul : ∀ k : G, ContMDiff (𝓡 n) (𝓡 n) ∞ (k • · : upperSheet n → upperSheet n) := fun k =>
    contMDiff_of_linear (hG k).choose_spec.2
  have hM : IsManifold (𝓡 n) ∞ (MulAction.orbitRel.Quotient G (upperSheet n)) :=
    MulAction.isManifold_orbitRelQuotient hsmul
  have hdiff : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := MulAction.isLocalDiffeomorph_quotientMk hsmul
  -- the metric is preserved by the composition of the projection with a local section
  have key : ∀ (y₀ z : upperSheet n), f z ∈ (hloc.localInverseAt y₀).source → ∀ u v,
      centralMetric (-1) (centralChart n (hloc.localInverseAt y₀ (f z)))
        (fderiv ℝ (centralChart n ∘ hloc.localInverseAt y₀ ∘ f ∘ (centralChart n).symm)
          (centralChart n z) u)
        (fderiv ℝ (centralChart n ∘ hloc.localInverseAt y₀ ∘ f ∘ (centralChart n).symm)
          (centralChart n z) v) = centralMetric (-1) (centralChart n z) u v := by
    intro y₀ z hz u v
    have hfz : f (hloc.localInverseAt y₀ (f z)) = f z := hloc.apply_localInverseAt_of_mem hz
    obtain ⟨k, hk⟩ : ∃ k : G, k • z = hloc.localInverseAt y₀ (f z) := Quotient.eq''.1 hfz
    obtain ⟨A, hA, hkA⟩ := hG k
    have h1 : ∀ᶠ z' in 𝓝 z, hloc.localInverseAt y₀ (f z') = k • z' :=
      hloc.localInverseAt_comp_eventuallyEq (φ := (k • ·)) (continuous_const_smul k).continuousAt hk
        (Filter.Eventually.of_forall fun z' => Quotient.eq''.2 ⟨k, rfl⟩)
        ((hloc.localInverseAt y₀).map_source hz)
    have hz1 : ‖centralChart n z‖ < 1 := norm_centralProj_lt z.2
    have hcz : (centralChart n).symm (centralChart n z) = z :=
      (centralChart n).left_inv (Set.mem_univ z)
    have h2 : ∀ᶠ y in 𝓝 (centralChart n z),
        hloc.localInverseAt y₀ (f ((centralChart n).symm y)) = k • (centralChart n).symm y := by
      have hc : ContinuousAt (centralChart n).symm (centralChart n z) :=
        (centralChart n).continuousAt_symm ((centralChart n).map_source (Set.mem_univ z))
      rw [ContinuousAt, hcz] at hc
      exact hc.eventually h1
    have h3 : ∀ᶠ y in 𝓝 (centralChart n z), ‖y‖ < 1 :=
      (continuous_norm.continuousAt).eventually (Iio_mem_nhds hz1)
    have hcent : ∀ x : upperSheet n, centralChart n x = centralProj x.1 := fun _ => rfl
    have h4 : centralChart n ∘ hloc.localInverseAt y₀ ∘ f ∘ (centralChart n).symm
        =ᶠ[𝓝 (centralChart n z)] fun y => centralProj (A (sheetParam y)) := by
      filter_upwards [h2, h3] with y hy hy1
      simp only [Function.comp_apply]
      rw [hy, hcent, hkA, centralChart_symm_apply hy1]
    have h5 : (centralChart n ∘ hloc.localInverseAt y₀ ∘ f ∘ (centralChart n).symm)
        (centralChart n z) = centralChart n (hloc.localInverseAt y₀ (f z)) := by
      simp only [Function.comp_apply, hcz]
    rw [← h5]
    refine centralMetric_fderiv_of_linear hA ?_ ?_ ?_ u v
    · refine DifferentiableAt.congr_of_eventuallyEq ?_ h4
      have hl : A (sheetParam (centralChart n z)) (Fin.last n) ≠ 0 := by
        rw [← centralChart_symm_apply hz1, hcz, ← hkA]
        exact (k • z).2.2.ne'
      have hAs : ContDiffAt ℝ ∞ (fun y => A (sheetParam y)) (centralChart n z) :=
        A.contDiff.contDiffAt.comp (centralChart n z) (contDiffAt_sheetParam hz1)
      exact (ContDiffAt.comp (centralChart n z) (contDiffAt_centralProj hl) hAs).differentiableAt
        (by simp)
    · rw [h5]
      exact norm_centralProj_lt (hloc.localInverseAt y₀ (f z)).2
    · filter_upwards [h2, h3] with y hy hy1
      simp only [Function.comp_apply]
      rw [hy, ← centralChart_symm_apply hy1, ← hkA]
      exact sheetParam_centralProj (k • (centralChart n).symm y).2
  have hatlas : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n))
      (MulAction.orbitRel.Quotient G (upperSheet n)), ∃ y₀ : upperSheet n,
        e = (hloc.localInverseAt y₀).trans (centralChart n) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  have hball : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n))
      (MulAction.orbitRel.Quotient G (upperSheet n)), ∀ y ∈ e.target,
        (0 : ℝ) < 1 + -1 * ‖y‖ ^ 2 := by
    rintro e he y hy
    obtain ⟨y₀, rfl⟩ := hatlas e he
    have : ‖y‖ < 1 := mem_ball_zero_iff.1 hy.1
    nlinarith [norm_nonneg y]
  have hg : IsLocalMetric fun _ : OpenPartialHomeomorph
      (MulAction.orbitRel.Quotient G (upperSheet n)) (EuclideanSpace ℝ (Fin n)) =>
        centralMetric (-1 : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun e he y hy => (contDiffAt_centralMetric (hball e he y hy).ne').contDiffWithinAt
    · exact fun e he y hy u v => centralMetric_symm (-1) y u v
    · exact fun e he y hy u hu => centralMetric_pos (hball e he y hy) hu
    · intro e he e' he' x hx hx' u v
      obtain ⟨y₀, rfl⟩ := hatlas e he
      obtain ⟨y₁, rfl⟩ := hatlas e' he'
      have hx1 : x ∈ (hloc.localInverseAt y₀).source := hx.1
      have hx2 : x ∈ (hloc.localInverseAt y₁).source := hx'.1
      have hfx : f (hloc.localInverseAt y₀ x) = x := hloc.apply_localInverseAt_of_mem hx1
      have h := key y₁ (hloc.localInverseAt y₀ x) (by rwa [hfx]) u v
      rw [hfx] at h
      have he : (((hloc.localInverseAt y₁).trans (centralChart n)) ∘
          ((hloc.localInverseAt y₀).trans (centralChart n)).symm) =
          centralChart n ∘ hloc.localInverseAt y₁ ∘ f ∘ (centralChart n).symm := by
        funext y
        simp only [OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.coe_trans,
          Function.comp_apply, hloc.localInverseAt_symm]
      rw [he]
      exact h.symm
  refine ⟨hM, metric hg, hcov, hsurj, hdiff, fun x v w => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hatlas _ (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (f x))
  have hx : f x ∈ (hloc.localInverseAt y₀).source := by
    have h := mem_chart_source (EuclideanSpace ℝ (Fin n)) (f x)
    rw [hy₀] at h
    exact h.1
  have hd : (mfderiv (𝓡 n) (𝓡 n) f x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      fderiv ℝ (centralChart n ∘ hloc.localInverseAt y₀ ∘ f ∘ (centralChart n).symm)
        (centralChart n x) := by
    rw [(hdiff.mdifferentiable (by simp) x).mfderiv]
    simp only [writtenInExtChartAt, extChartAt, hy₀, mfld_simps, fderivWithin_univ]
    rfl
  have h1 : (metric hg).inner (f x) =
      centralMetric (-1) (centralChart n (hloc.localInverseAt y₀ (f x))) := by
    change centralMetric (-1) (chartAt (EuclideanSpace ℝ (Fin n)) (f x) (f x)) = _
    rw [hy₀]
    rfl
  refine Eq.trans ?_ ((key y₀ x hx v w).trans ?_)
  · rw [h1, ← hd]
    rfl
  · exact DFunLike.congr_fun (DFunLike.congr_fun (hyperbolicMetric_eq x).symm v) w

end Published.Hyperbolic

end
