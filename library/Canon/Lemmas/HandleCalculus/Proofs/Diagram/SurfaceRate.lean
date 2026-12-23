/-
How fast the height of the model grows along the outward direction of a tube near the surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.Opening
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.PlaneCoordinate
import Canon.Lemmas.HandleCalculus.Trisection.Basic

/-!
# The rate near the surface

Let `f` be a map of the model onto the piece `c` of a trisection, straightened to the sector in
charts, and `Φ` a sector tube.  Near the surface the constant field of the tube against the
bisector of the sector, pulled back by `f` to the interior of the model, raises the height of
the model at a positive rate, bounded below near each point of the surface.

* `HandleCalculus.IsPieceMap`: the hypotheses on `f`.
* `HandleCalculus.tubeVector`: the field.
* `HandleCalculus.IsSectorTube.exists_surface_rate`: the bound.
-/

open Set Function Topology Filter Trisection
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T : Fin 3 → Set M} {Φ : S × EuclideanSpace ℝ (Fin 2) → M} {c : Fin 3} {k : ℕ}
  {f : EuclideanSpace ℝ (Fin 4) → M}

/-- The piece clause of a trisection, for the map `f`. -/
structure IsPieceMap (T : Fin 3 → Set M) (c : Fin 3) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 4) → M) : Prop where
  /-- The map is continuous on the model. -/
  continuousOn : ContinuousOn f (model k)
  /-- It is injective there. -/
  injOn : InjOn f (model k)
  /-- It covers the piece. -/
  image_eq : f '' model k = T c
  /-- Off the surface it is a local diffeomorphism. -/
  isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (model k \ f ⁻¹' ⋂ c', T c')
  /-- Over the surface it closes a straight angle in charts. -/
  corner : ∀ q ∈ model k, f q ∈ ⋂ c', T c' →
    ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
      a ⁻¹' model k = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
      IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x)

/-- A point over the surface is on the boundary of the model. -/
theorem IsPieceMap.notMem_interior (hf : IsPieceMap T c k f) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ model k) (hfq : f q ∈ ⋂ c', T c') : q ∉ interior (model k) := by
  obtain ⟨a, φ, ha, -, ha0, hpre, -, -⟩ := hf.corner q hq hfq
  intro hint
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior (a ⁻¹' model k) :=
    preimage_interior_subset_interior_preimage ha.continuous (by rwa [mem_preimage, ha0])
  rw [hpre] at h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  have hm := hball (show (-(r / 2)) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ Metric.ball 0 r by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
    linarith)
  have := interior_subset hm
  simp at this
  linarith

/-- The interior of the model goes to the interior of the piece. -/
theorem IsPieceMap.mem_interior_piece (hf : IsPieceMap T c k f) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ interior (model k)) : f q ∈ interior (T c) := by
  have hqm := interior_subset hq
  obtain ⟨P, hP, he⟩ := hf.isLocalDiffeomorphOn
    ⟨q, hqm, fun h => hf.notMem_interior hqm h hq⟩
  refine interior_maximal ?_ (P.toOpenPartialHomeomorph.isOpen_image_source_inter
    (isOpen_interior (s := model k))) ⟨q, ⟨hP, hq⟩, (he hP).symm⟩
  rintro _ ⟨x, ⟨hx, hxi⟩, rfl⟩
  rw [← hf.image_eq]
  exact ⟨x, interior_subset hxi, he hx⟩

/-- The vector of the tube against the bisector of the sector `c`. -/
def tubeVector (Φ : S × EuclideanSpace ℝ (Fin 2) → M) (c : Fin 3)
    (z : S × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ z
    ((0, outward c) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))

/-- A linear map which keeps the three rays is a multiple of the identity. -/
theorem exists_smul_of_mapsTo_rays (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ d, ∃ s : ℝ, 0 ≤ s ∧ L (rayDir d) = s • rayDir d) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ v, L v = s • v := by
  choose s hs0 hs using hL
  obtain ⟨h1, h2, h3, h4⟩ := SphereTrisection.sin_cos_third
  have e2 : 2 * π * (2 : ℝ) / 3 = 4 * π / 3 := by ring
  have hsum : rayDir 2 = -rayDir 0 - rayDir 1 := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [rayDir, polar, SphereTrisection.startAngle, e2, h1, h2, h3, h4] <;>
      norm_num
  have e : s 2 • rayDir 2 = -(s 0 • rayDir 0) - s 1 • rayDir 1 := by
    rw [← hs 2, hsum, map_sub, map_neg, hs 0, hs 1]
  have h3' : (0 : ℝ) < √3 := by positivity
  have ey := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
  have ex := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
  simp [rayDir, polar, SphereTrisection.startAngle, e2, h1, h2, h3, h4] at ex ey
  have h12 : s 2 = s 1 := by nlinarith
  have h02 : s 0 = s 2 := by linarith
  refine ⟨s 2, hs0 2, fun v => ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_eq_add_rayDir v
  rw [map_add, map_smul, map_smul, hs, hs, h02, ← h12]
  module

/-- The height in a chart of the boundary of the model: it falls to first order into the model
and is stationary along the boundary. -/
theorem exists_heightSlope {a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a)
    (hapre : a ⁻¹' model k = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3})
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ μ > 0, ∀ u v, fderiv ℝ (fun x => Model.height k (a (splitPlane.symm x))) (x₀, 0) (u, v) =
      -μ * (v : EuclideanSpace ℝ (Fin 2)) 1 := by
  let Hc : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x => Model.height k (a (splitPlane.symm x))
  have has : ContDiff ℝ ∞ a := contMDiff_iff_contDiff.1 hal.contMDiff
  have hHc : ContDiff ℝ ∞ Hc :=
    (Model.contDiff_height k).comp (has.comp splitPlane.symm.contDiff)
  have hthree : ∀ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (splitPlane.symm x : EuclideanSpace ℝ (Fin 4)) 3 = x.2 1 := fun x => by
    simp [splitPlane]
  have hHle : ∀ x, 0 ≤ x.2 1 → Hc x ≤ 0 := fun x hx => Model.mem_model_iff.1 (by
    rw [← mem_preimage, hapre, mem_ofPred_eq, hthree]; exact hx)
  have hH0 : ∀ x, x.2 1 = 0 → Hc x = 0 := fun x hx => by
    refine le_antisymm (hHle x hx.ge) (not_lt.1 fun hlt => ?_)
    have hnh : ∀ᶠ t in 𝓝 (0 : ℝ), Hc (x + t • (0, EuclideanSpace.single 1 1)) < 0 :=
      ((hHc.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).tendsto'
        0 (Hc x) (by simp)).eventually (eventually_lt_nhds hlt)
    obtain ⟨t, ht, ht0⟩ := ((hnh.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
    have := (Set.ext_iff.1 hapre (splitPlane.symm (x + t • (0, EuclideanSpace.single 1 1)))).1
      (Model.mem_model_iff.2 ht.le)
    rw [mem_ofPred_eq, hthree] at this
    simp [hx] at this
    exact absurd this (not_le.2 ht0)
  set X₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (x₀, 0) with hX₀
  set D₀ := fderiv ℝ Hc X₀ with hD₀
  set μ := -D₀ (0, EuclideanSpace.single 1 1) with hμ
  have hline : ∀ v, HasDerivAt (fun t : ℝ => Hc (X₀ + t • v)) (D₀ v) 0 := fun v => by
    have hl : HasDerivAt (fun t : ℝ => X₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add X₀
    exact ((hHc.differentiable (by simp)) X₀).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hD : ∀ u v, D₀ (u, v) = -μ * v 1 := fun u v => by
    have e : ((u, v) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
        (u, EuclideanSpace.single 0 (v 0)) + v 1 • (0, EuclideanSpace.single 1 1) := by
      refine Prod.ext (by simp) (PiLp.ext fun i => ?_)
      fin_cases i <;> simp
    rw [e, map_add, map_smul, hμ, neg_neg, smul_eq_mul]
    have hz : D₀ (u, EuclideanSpace.single 0 (v 0)) = 0 :=
      (hline _).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun t => hH0 _ (by simp [X₀])))
    rw [hz]; simp [mul_comm]
  have hμpos : 0 < μ := by
    have h1 : D₀ (0, EuclideanSpace.single 1 1) ≤ 0 := by
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 (hline _)).mono_left
        (nhdsGT_le_nhdsNE 0)) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [zero_add, zero_smul, add_zero, hH0 X₀ (by simp [X₀]), sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (hHle _ (by simp [X₀]; positivity))
    rcases (neg_nonneg.2 h1).eq_or_lt with h0 | h0
    swap
    · exact h0
    have hz : D₀ = 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      show D₀ (w.1, w.2) = 0
      rw [hD, show μ = 0 from h0.symm]
      simp
    exfalso
    set q₁ := a (splitPlane.symm X₀)
    have hne := Model.fderiv_height_ne_zero (q := q₁) (hH0 X₀ (by simp [X₀]))
    apply hne
    ext v
    obtain ⟨v', hv'⟩ : ∃ v', fderiv ℝ a (splitPlane.symm X₀) v' = v := by
      have := ((hal (splitPlane.symm X₀)).bijective_mfderiv (by simp)).2 v
      rw [mfderiv_eq_fderiv] at this
      exact this
    have e := congrArg (fun F => F (splitPlane v')) hz
    rw [hD₀, show Hc = Model.height k ∘ a ∘ splitPlane.symm from rfl,
      fderiv_comp X₀ ((Model.contDiff_height k).differentiable (by simp) _)
        ((has.comp splitPlane.symm.contDiff).differentiable (by simp) _),
      fderiv_comp X₀ (has.differentiable (by simp) _) splitPlane.symm.differentiableAt] at e
    rw [splitPlane.symm.fderiv] at e
    simpa [hv', q₁] using e
  exact ⟨μ, hμpos, hD⟩

variable [IsManifold (𝓡 2) ∞ S]

/-- **The rate near a point of the surface.** -/
theorem IsSectorTube.exists_surface_rate (h : IsSectorTube T Φ) (hf : IsPieceMap T c k f) (y : S) :
    ∃ V ∈ 𝓝 ((y, 0) : S × EuclideanSpace ℝ (Fin 2)), ∃ m > 0,
      ∀ q ∈ interior (model k), ∀ z ∈ V, f q = Φ z →
        ∃ w, mfderiv (𝓡 4) (𝓡 4) f q w = tubeVector Φ c z ∧
          m ≤ fderiv ℝ (Model.height k) q w := by
  have hcore : Φ (y, 0) ∈ ⋂ c', T c' := by rw [h.iInter_eq]; exact ⟨(y, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨q₀, hq₀, hfq₀⟩ := hf.image_eq.symm.subset (mem_iInter.1 hcore c)
  obtain ⟨a, φ, ha, hal, ha0, hapre, hφ, hfa⟩ := hf.corner q₀ hq₀ (hfq₀ ▸ hcore)
  set cy := chartAt (EuclideanSpace ℝ (Fin 2)) y with hcy
  let ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M := fun p => Φ (cy.symm p.1, p.2)
  let lift : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      S × EuclideanSpace ℝ (Fin 2) := fun p => (cy.symm p.1, p.2)
  let O₁ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := cy.target ×ˢ univ
  have hO₁ : IsOpen O₁ := cy.open_target.prod isOpen_univ
  have hlift : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      ((𝓡 2).prod (𝓡 2)) ∞ lift O₁ :=
    ((contMDiffOn_chart_symm (x := y)).comp contDiff_fst.contMDiff.contMDiffOn
      fun p hp => hp.1).prodMk contDiff_snd.contMDiff.contMDiffOn
  have hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡 4) ∞ ψ O₁ :=
    h.isLocalDiffeomorph.contMDiff.comp_contMDiffOn hlift
  set χ := (hφ.1.toOpenPartialHomeomorph φ).symm with hχ
  have hχφ : ∀ x, χ (φ x) = x := fun x => hφ.1.toOpenPartialHomeomorph_left_inv
  have hχs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ χ (range φ) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨Θ, hx, he⟩ := hφ.2.1 x
    have hΘ : φ x ∈ Θ.target := by rw [he hx]; exact Θ.map_source hx
    refine ((Θ.contMDiffOn_invFun.contMDiffAt (Θ.open_target.mem_nhds hΘ)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [Θ.open_target.mem_nhds hΘ] with p hp
    have h1 : φ (Θ.symm p) = p := (he (Θ.map_target hp)).trans (Θ.right_inv hp)
    conv_lhs => rw [← h1]
    exact hχφ _
  set O := O₁ ∩ ψ ⁻¹' range φ with hOdef
  have hO : IsOpen O := hψ.continuousOn.isOpen_inter_preimage hO₁ hφ.1.isOpen_range
  set p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (cy y, 0) with hp₀
  have hψ₀ : ψ p₀ = Φ (y, 0) := by simp [ψ, p₀, hcy]
  have hφ0 : φ 0 = Φ (y, 0) := by
    rw [← hfq₀, ← ha0, hfa 0 (by simp), cornerMap_zero]
  have hp₀O : p₀ ∈ O := ⟨⟨mem_chart_target _ y, mem_univ _⟩, ⟨0, hφ0.trans hψ₀.symm⟩⟩
  let τ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun p => splitPlane (χ (ψ p))
  have hτ : ContDiffOn ℝ ∞ τ O := contMDiffOn_iff_contDiffOn.1
    (splitPlane.contDiff.contMDiff.comp_contMDiffOn
      (hχs.comp (hψ.mono inter_subset_left) fun p hp => hp.2))
  have hφτ : ∀ p ∈ O, φ (splitPlane.symm (τ p)) = ψ p := fun p hp => by
    obtain ⟨x, hx⟩ := hp.2
    simp only [τ, ← hx, hχφ, ContinuousLinearEquiv.symm_apply_apply]
  have hsec : ∀ p ∈ O, ∀ d, (τ p).2 ∈ sector d ↔ p.2 ∈ sector d := fun p hp d => by
    have h1 : splitPlane.symm (τ p) ∈ sectorBlock d ↔ ψ p ∈ T d := by
      rw [← hφ.2.2 d, mem_preimage, hφτ p hp]
    rw [mem_sectorBlock_iff, ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [h1]
    show lift p ∈ Φ ⁻¹' T d ↔ _
    rw [h.preimage_eq]
    simp [lift]
  have hzero : ∀ p ∈ O, ((τ p).2 = 0 ↔ p.2 = 0) := fun p hp => by
    rw [← SphereTrisection.mem_sector_inter_iff, ← SphereTrisection.mem_sector_inter_iff,
      hsec p hp, hsec p hp, hsec p hp]
  have hτd : ∀ p ∈ O, HasFDerivAt τ (fderiv ℝ τ p) p := fun p hp =>
    ((hτ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
  -- the linear part across the surface
  set A := fderiv ℝ τ p₀ with hA
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (A.comp (ContinuousLinearMap.inr ℝ _ _))
  have hcurve : ∀ v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t : ℝ => (τ (p₀ + t • v)).2) (A v).2 0 := fun v => by
    have hl : HasDerivAt (fun t : ℝ => p₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
    exact ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt 0
      ((hτd p₀ hp₀O).comp_hasDerivAt_of_eq 0 hl (by simp)))
  have hnear : ∀ v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ∀ᶠ t in 𝓝 (0 : ℝ), p₀ + t • v ∈ O := fun v =>
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 p₀
      (by simp [p₀])).eventually (hO.mem_nhds hp₀O)
  have hray : ∀ d, ∃ s : ℝ, 0 ≤ s ∧ L (rayDir d) = s • rayDir d := fun d => by
    refine eq_smul_rayDir_of_hasDerivAt (σ := fun _ => 0) (hcurve (0, rayDir d)) ?_ d
      tendsto_const_nhds ?_
    · simpa using (hzero p₀ hp₀O).2 rfl
    · filter_upwards [nhdsWithin_le_nhds (hnear (0, rayDir d)), self_mem_nhdsWithin]
        with t ht (ht0 : 0 < t)
      have hr := smul_rayDir_mem_ray d ht0.le
      have e : (p₀ + t • ((0, rayDir d) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).2 =
          t • rayDir d := by simp [p₀]
      obtain ⟨s, hs, hse⟩ := mem_ray.1
        (show (τ (p₀ + t • (0, rayDir d))).2 ∈ ray d from
          ⟨(hsec _ ht _).2 (e ▸ hr.1), (hsec _ ht _).2 (e ▸ hr.2)⟩)
      exact ⟨s, by simpa using hs, hse⟩
  obtain ⟨s, hs0, hs⟩ := exists_smul_of_mapsTo_rays L hray
  have hflat : ∀ u, (A (u, 0)).2 = 0 := fun u => by
    refine (hcurve (u, 0)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq ?_)
    filter_upwards [hnear (u, 0)] with t ht
    exact (hzero _ ht).2 (by simp [p₀])
  have hAsurj : Surjective A := by
    refine LinearMap.injective_iff_surjective.1 (show Injective A.toLinearMap from ?_)
    have hψd : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (𝓡 4) ψ p₀) := by
      have hl : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
          ((𝓡 2).prod (𝓡 2)) ∞ lift p₀ := by
        refine ⟨{ toFun := lift
                  invFun := fun z => (cy z.1, z.2)
                  source := O₁
                  target := cy.source ×ˢ univ
                  map_source' := fun p hp => ⟨cy.map_target hp.1, mem_univ _⟩
                  map_target' := fun z hz => ⟨cy.map_source hz.1, mem_univ _⟩
                  left_inv' := fun p hp => by simp [lift, cy.right_inv hp.1]
                  right_inv' := fun z hz => by simp [lift, cy.left_inv hz.1]
                  open_source := hO₁
                  open_target := cy.open_source.prod isOpen_univ
                  contMDiffOn_toFun := hlift
                  contMDiffOn_invFun := ?_ }, hp₀O.1, fun _ _ => rfl⟩
        exact ((contMDiffOn_chart (x := y)).comp contMDiff_fst.contMDiffOn
          fun z hz => hz.1).prodMk_space contMDiff_snd.contMDiffOn
      exact (IsLocalDiffeomorphAt.comp (𝓡 4) M hl
        (h.isLocalDiffeomorph (lift p₀))).bijective_mfderiv (by simp)
    intro v v' hv
    apply hψd.1
    have e : (fun p => φ (splitPlane.symm (τ p))) =ᶠ[𝓝 p₀] ψ :=
      eventually_of_mem (hO.mem_nhds hp₀O) hφτ
    have hc : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (𝓡 4) (splitPlane.symm ∘ τ) p₀ :=
      mdifferentiableAt_iff_differentiableAt.2
        (splitPlane.symm.differentiableAt.comp p₀ (hτd p₀ hp₀O).differentiableAt)
    rw [← e.mfderiv_eq, show (fun p => φ (splitPlane.symm (τ p))) =
      φ ∘ (splitPlane.symm ∘ τ) from rfl, mfderiv_comp p₀
      (hφ.2.1.contMDiff.mdifferentiableAt (by simp)) hc, mfderiv_eq_fderiv,
      fderiv_comp p₀ splitPlane.symm.differentiableAt (hτd p₀ hp₀O).differentiableAt]
    show mfderiv (𝓡 4) (𝓡 4) φ _ (fderiv ℝ splitPlane.symm _ (A v)) = _
    rw [show A v = A v' from hv]
    rfl
  have hspos : 0 < s := by
    refine hs0.lt_of_ne fun h0 => ?_
    obtain ⟨⟨u, v⟩, huv⟩ := hAsurj (0, rayDir 0)
    have e := congrArg Prod.snd huv
    rw [show ((u, v) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = (u, 0) + (0, v) by
      simp, map_add, Prod.snd_add, hflat, zero_add] at e
    have e' : (A (0, v)).2 = s • v := hs v
    rw [e', ← h0, zero_smul] at e
    have e1 := norm_rayDir 0
    rw [show rayDir 0 = 0 from e.symm, norm_zero] at e1
    exact zero_ne_one e1
  -- the height in the chart of the model
  let Hc : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x => Model.height k (a (splitPlane.symm x))
  have has : ContDiff ℝ ∞ a := contMDiff_iff_contDiff.1 hal.contMDiff
  have hHc : ContDiff ℝ ∞ Hc :=
    (Model.contDiff_height k).comp (has.comp splitPlane.symm.contDiff)
  set X₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := ((τ p₀).1, 0) with hX₀
  obtain ⟨μ, hμpos, hD'⟩ := exists_heightSlope (k := k) hal hapre (τ p₀).1
  set D₀ := fderiv ℝ Hc X₀ with hD₀
  have hD : ∀ u v, D₀ (u, v) = -μ * v 1 := hD'
  have hthree : ∀ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (splitPlane.symm x : EuclideanSpace ℝ (Fin 4)) 3 = x.2 1 := fun x => by
    simp [splitPlane]
  -- the neighbourhood
  let e₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, outward c)
  have hδc : ContinuousOn (fun p => fderiv ℝ τ p e₂) O :=
    (hτ.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hδ₀ : upright c (A e₂).2 0 = 0 ∧ upright c (A e₂).2 1 = -s := by
    rw [show (A e₂).2 = s • outward c from hs (outward c), upright_smul, upright_outward]
    simp
  have hu : ∀ i, Continuous fun v : EuclideanSpace ℝ (Fin 2) => upright c v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (planeEquiv.continuous.comp (continuous_const.mul planeEquiv.symm.continuous))
  set C := ‖(A e₂).1‖ + 12 * ‖(A e₂).2‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hca : ContinuousAt (fun p => fderiv ℝ τ p e₂) p₀ := hδc.continuousAt (hO.mem_nhds hp₀O)
  have c1 : ∀ᶠ p in 𝓝 p₀, |upright c (fderiv ℝ τ p e₂).2 0| < s / 24 :=
    (((hu 0).continuousAt.comp hca.snd).abs.eventually (eventually_lt_nhds (by
      show |upright c (A e₂).2 0| < _
      rw [hδ₀.1, abs_zero]; positivity)))
  have c2 : ∀ᶠ p in 𝓝 p₀, upright c (fderiv ℝ τ p e₂).2 1 < -(s / 2) :=
    ((hu 1).continuousAt.comp hca.snd).eventually (eventually_lt_nhds (by
      show upright c (A e₂).2 1 < _
      rw [hδ₀.2]; linarith))
  have c3 : ∀ᶠ p in 𝓝 p₀,
      ‖(fderiv ℝ τ p e₂).1‖ + 12 * ‖(fderiv ℝ τ p e₂).2‖ < C :=
    (hca.fst.norm.add (continuousAt_const.mul hca.snd.norm)).eventually
      (eventually_lt_nhds (by simp [hC, hA]))
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1
    ((hHc.continuous_fderiv (by simp)).continuousAt (x := X₀)) (μ * s / (16 * C)) (by positivity)
  have c4 : ∀ᶠ p in 𝓝 p₀, dist (τ p) X₀ < r := by
    have : τ p₀ = X₀ := Prod.ext rfl ((hzero p₀ hp₀O).2 rfl)
    refine Metric.tendsto_nhds.1 ?_ r hr
    rw [← this]
    exact hτ.continuousOn.continuousAt (hO.mem_nhds hp₀O)
  obtain ⟨W, hWsub, hWo, hp₀W⟩ :=
    _root_.eventually_nhds_iff.1 (c1.and (c2.and (c3.and (c4.and (hO.mem_nhds hp₀O : ∀ᶠ p in 𝓝 p₀,
      p ∈ O)))))
  refine ⟨{z | z.1 ∈ cy.source ∧ (cy z.1, z.2) ∈ W}, ?_, μ * s / 16, by positivity,
    fun q hq z ⟨hzs, hzW⟩ hqz => ?_⟩
  · refine inter_mem ((cy.open_source.preimage continuous_fst).mem_nhds (mem_chart_source _ y)) ?_
    exact ((cy.continuousAt (mem_chart_source _ y)).comp continuousAt_fst).prodMk continuousAt_snd
      |>.preimage_mem_nhds (hWo.mem_nhds hp₀W)
  set p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (cy z.1, z.2) with hpdef
  obtain ⟨g1, g2, g3, g4, hpO⟩ := hWsub p hzW
  have hψp : ψ p = f q := by simp [ψ, p, cy.left_inv hzs, hqz]
  have hqi : f q ∈ interior (T c) := hf.mem_interior_piece hq
  have hin : (τ p).2 ∈ sector c := by
    rw [hsec p hpO]
    have hm : z ∈ Φ ⁻¹' T c := by rw [mem_preimage, ← hqz]; exact interior_subset hqi
    rw [h.preimage_eq] at hm
    exact hm.2
  have hne : (τ p).2 ≠ 0 := fun h0 => hf.notMem_interior (interior_subset hq) (by
    rw [hqz, h.iInter_eq]
    exact ⟨z, ⟨mem_univ _, (hzero p hpO).1 h0⟩, rfl⟩) hq
  have hopen : ∀ p' ∈ O, (τ p').2 ∈ sector c → (τ p').2 ≠ 0 →
      a (splitPlane.symm ((τ p').1, opening c (τ p').2)) ∈ model k ∧
        f (a (splitPlane.symm ((τ p').1, opening c (τ p').2))) = ψ p' := fun p' hp' hi hn => by
    obtain ⟨h1, h2⟩ := closing_opening hi hn
    set x := splitPlane.symm ((τ p').1, opening c (τ p').2) with hx
    have hx3 : 0 ≤ x 3 := by rw [hx, hthree]; exact h1
    refine ⟨(Set.ext_iff.1 hapre x).2 hx3, ?_⟩
    rw [hfa x hx3, ← hφτ p' hp']
    congr 1
    apply planesEquiv.injective
    rw [planesEquiv_cornerMap, show planesEquiv (splitPlane.symm (τ p')) =
      splitPlane (splitPlane.symm (τ p')) from rfl, ContinuousLinearEquiv.apply_symm_apply,
      show planesEquiv x = splitPlane x from rfl, hx, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext rfl h2
  obtain ⟨hqm', hfq'⟩ := hopen p hpO hin hne
  have hq' : q = a (splitPlane.symm ((τ p).1, opening c (τ p).2)) :=
    hf.injOn (interior_subset hq) hqm' (by rw [hfq', hψp])
  set δv := fderiv ℝ τ p e₂ with hδv
  obtain ⟨D, hDd, hDn, hD1⟩ := hasDerivAt_opening_line hin hne δv.2
  have hl : HasDerivAt (fun t : ℝ => p + t • e₂) e₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add p
  have hτl : HasDerivAt (fun t : ℝ => τ (p + t • e₂)) δv 0 :=
    (hτd p hpO).comp_hasDerivAt_of_eq 0 hl (by simp)
  have hopd : HasDerivAt (fun t : ℝ => opening c ((τ (p + t • e₂)).2)) D 0 := by
    have ho := ((contDiffAt_opening (upright_pos hin hne)).differentiableAt (by simp)).hasFDerivAt
    have h1 := ho.comp_hasDerivAt_of_eq 0 hτl.snd (by simp)
    have h2 : HasDerivAt (fun t : ℝ => (τ p).2 + t • δv.2) δv.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δv.2).const_add (τ p).2
    rwa [(ho.comp_hasDerivAt_of_eq 0 h2 (by simp)).unique hDd] at h1
  let Q : ℝ → EuclideanSpace ℝ (Fin 4) := fun t =>
    a (splitPlane.symm ((τ (p + t • e₂)).1, opening c (τ (p + t • e₂)).2))
  have hQ0 : Q 0 = q := by simp [Q, hq']
  have hQd : HasDerivAt Q (fderiv ℝ a (splitPlane.symm ((τ p).1, opening c (τ p).2))
      (splitPlane.symm (δv.1, D))) 0 :=
    (has.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (splitPlane.symm.hasFDerivAt.comp_hasDerivAt 0 (hτl.fst.prodMk hopd)) (by simp)
  refine ⟨fderiv ℝ a (splitPlane.symm ((τ p).1, opening c (τ p).2))
    (splitPlane.symm (δv.1, D)), ?_, ?_⟩
  · -- the two curves in the manifold agree
    have heq : (fun t => f (Q t)) =ᶠ[𝓝 0] fun t => ψ (p + t • e₂) := by
      have hline : Tendsto (fun t : ℝ => p + t • e₂) (𝓝 0) (𝓝 p) := by
        simpa using hl.continuousAt.tendsto
      have hψc : ContinuousAt ψ p := hψ.continuousOn.continuousAt (hO₁.mem_nhds hpO.1)
      filter_upwards [hline.eventually (hO.mem_nhds hpO),
        hline.eventually (hψc.preimage_mem_nhds (isOpen_interior.mem_nhds (hψp ▸ hqi))),
        hline.eventually ((hτd p hpO).continuousAt.snd.eventually_ne hne)]
        with t htO htT htn
      have hti : (τ (p + t • e₂)).2 ∈ sector c := by
        rw [hsec _ htO]
        have hm : lift (p + t • e₂) ∈ Φ ⁻¹' T c := interior_subset (s := T c) htT
        rw [h.preimage_eq] at hm
        exact hm.2
      exact (hopen _ htO hti htn).2
    have hfd : MDifferentiableAt (𝓡 4) (𝓡 4) f q := (hf.isLocalDiffeomorphOn
      ⟨q, interior_subset hq,
        fun hh => hf.notMem_interior (interior_subset hq) hh hq⟩).mdifferentiableAt (by simp)
    have hQm : HasMFDerivAt 𝓘(ℝ) (𝓡 4) Q 0 _ := hQd.hasFDerivAt.hasMFDerivAt
    have hlm : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (fun t : ℝ => p + t • e₂) 0 _ := hl.hasFDerivAt.hasMFDerivAt
    have h1 := ((hQ0.symm ▸ hfd).hasMFDerivAt.comp 0 hQm).mfderiv
    have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (𝓡 4) ψ p :=
      ((hψ p hpO.1).contMDiffAt (hO₁.mem_nhds hpO.1)).mdifferentiableAt (by simp)
    have h2 := ((show p + (0 : ℝ) • e₂ = p by simp).symm ▸ hψd).hasMFDerivAt.comp 0 hlm
    have e := DFunLike.congr_fun ((h1.symm.trans heq.mfderiv_eq).trans h2.mfderiv) (1 : ℝ)
    rw [hQ0, show p + (0 : ℝ) • e₂ = p by simp] at e
    change mfderiv (𝓡 4) (𝓡 4) f q ((1 : ℝ) • _) = mfderiv _ (𝓡 4) ψ p ((1 : ℝ) • e₂) at e
    erw [one_smul, one_smul] at e
    refine e.trans ?_
    show _ = mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ z e₂
    have hll : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        ((𝓡 2).prod (𝓡 2)) lift p :=
      ((hlift p hpO.1).contMDiffAt (hO₁.mem_nhds hpO.1)).mdifferentiableAt (by simp)
    have hzp : lift p = z := by simp [lift, p, cy.left_inv hzs]
    rw [show ψ = Φ ∘ lift from rfl, mfderiv_comp p
      (h.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)) hll, hzp]
    show mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ z (mfderiv _ _ lift p e₂) = _
    congr 1
    have hsig : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) cy.symm p.1 :=
      ((contMDiffOn_chart_symm (x := y) (n := ∞)) _ hpO.1.1).contMDiffAt
        (cy.open_target.mem_nhds hpO.1.1) |>.mdifferentiableAt (by simp)
    have hlf : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        ((𝓡 2).prod (𝓡 2)) lift p _ :=
      (hsig.hasMFDerivAt.comp p (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.hasMFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.hasMFDerivAt
    rw [hlf.mfderiv]
    show ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) cy.symm p.1) e₂.1, e₂.2) = _
    exact Prod.ext (map_zero _) rfl
  · -- the height grows
    have hH1 : HasDerivAt (fun t => Model.height k (Q t))
        (fderiv ℝ (Model.height k) q (fderiv ℝ a (splitPlane.symm ((τ p).1, opening c (τ p).2))
          (splitPlane.symm (δv.1, D)))) 0 :=
      ((Model.contDiff_height k).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hQd hQ0.symm
    have hH2 : HasDerivAt (fun t => Model.height k (Q t))
        (fderiv ℝ Hc ((τ p).1, opening c (τ p).2) (δv.1, D)) 0 :=
      ((hHc.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (hτl.fst.prodMk hopd) (by simp)
    rw [hH1.unique hH2]
    have hnorm : ‖opening c (τ p).2‖ = ‖(τ p).2‖ := by
      have := congrArg norm (closing_opening hin hne).2
      rwa [norm_polar (norm_nonneg _)] at this
    have hdist : dist ((τ p).1, opening c (τ p).2) X₀ < r := by
      refine lt_of_eq_of_lt ?_ g4
      simp [Prod.dist_eq, X₀, hnorm]
    have hclose := hball hdist
    rw [dist_eq_norm] at hclose
    have hop := (fderiv ℝ Hc ((τ p).1, opening c (τ p).2) - D₀).le_opNorm (δv.1, D)
    rw [sub_apply, Real.norm_eq_abs] at hop
    have hsize : ‖((δv.1, D) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))‖ ≤ C := by
      refine max_le ?_ ?_ <;>
        linarith [g3, hDn, norm_nonneg δv.1, norm_nonneg δv.2]
    have herr := mul_le_mul hclose.le hsize (norm_nonneg _) (by positivity)
    rw [show μ * s / (16 * C) * C = μ * s / 16 by field_simp] at herr
    have hlow : D 1 ≤ -(s / 8) := by
      have := hD1 (by linarith)
      linarith
    have := (abs_le.1 (hop.trans herr)).1
    rw [hD δv.1 D] at this
    linarith only [this, mul_le_mul_of_nonneg_left hlow hμpos.le, mul_pos hμpos hspos]

end HandleCalculus
