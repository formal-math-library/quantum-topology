/-
Charts of a surface whose axes are two given curves.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceChart

/-!
# Charts around crossings

Two curves on a surface cross transversally. Then there are arbitrarily small charts of the manifold
in which the surface is a plane and the two curves are its axes.

## Main results

* `exists_curveGerm`: coordinates near the crossing.
* `exists_curveChart`: charts around the crossing.
* `exists_transverseCurve`: every curve on a surface is crossed by another one.
-/

open Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {p : M} {A B : ℝ → M}

/-- Near a crossing of two curves on a surface there are coordinates in which the surface is a plane
and the curves are its axes. -/
theorem exists_curveGerm (o : Manifold.Orientation (𝓡 3) M) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hA : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ A)
    (hB : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ B) (hA0 : A 0 = p) (hB0 : B 0 = p) (hhA : ∀ t, h (A t) = 0)
    (hhB : ∀ t, h (B t) = 0)
    {V W : EuclideanSpace ℝ (Fin 3)} (hV : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) A 0 (1 : ℝ) = V)
    (hW : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) B 0 (1 : ℝ) = W) (hVW : LinearIndependent ℝ ![V, W]) :
    ∃ q : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q 0 ∧
      (∀ᶠ v in 𝓝 0, SignType.sign (h (q v)) = SignType.sign (v 2)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, q (planePoint t) = A t ∧ q (planePoint ⟨0, t⟩) = B t := by
  obtain ⟨χ, hχ, hχ0⟩ := exists_isSurfaceChart o hh (hA0 ▸ hhA 0) hreg
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := hχ.2.2.1.isLocalDiffeomorph hχ.1
  -- a curve in the coordinates of a chart of the surface
  have key : ∀ {A : ℝ → M} {V : EuclideanSpace ℝ (Fin 3)}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ A → A 0 = p →
      (∀ t, h (A t) = 0) → mfderiv 𝓘(ℝ, ℝ) (𝓡 3) A 0 (1 : ℝ) = V →
      ∃ (f : ℝ → EuclideanSpace ℝ (Fin 3)) (f' : EuclideanSpace ℝ (Fin 3)), f 0 = 0 ∧
        (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t ∧ χ (f t) = A t ∧ f t 2 = 0) ∧ HasDerivAt f f' 0 ∧
          f' 2 = 0 ∧ mfderiv (𝓡 3) (𝓡 3) χ 0 f' = V := fun {A V} hA hA0 hhA hV => by
    have hJ : ∀ v, Function.invFun χ (χ v) = v := Function.leftInverse_invFun hχ.2.1
    have hJ' : ∀ x ∈ range χ, χ (Function.invFun χ x) = x := fun x hx => Function.invFun_eq hx
    have hr : ∀ᶠ t in 𝓝 (0 : ℝ), A t ∈ range χ := hA.continuous.continuousAt.eventually_mem
      (hloc.isOpen_range.mem_nhds (by rw [hA0, ← hχ0]; exact mem_range_self 0))
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun t => Function.invFun χ (A t)) t ∧
        χ (Function.invFun χ (A t)) = A t ∧ Function.invFun χ (A t) 2 = 0 := by
      filter_upwards [hr] with t ht
      refine ⟨((contMDiffAt_invFun_of_isLocalDiffeomorph hloc hχ.2.1 ht).comp t
        hA.contMDiffAt).contDiffAt, hJ' _ ht, ?_⟩
      rw [← sign_eq_zero_iff, ← hχ.2.2.2, hJ' _ ht, hhA, sign_zero]
    have h2 : Function.invFun χ (A 0) = 0 := by rw [hA0, ← hχ0, hJ]
    have h3 := (h1.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
    refine ⟨fun t => Function.invFun χ (A t), _, h2, h1, h3, ?_, ?_⟩
    · have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 h3
      exact (h4.congr_of_eventuallyEq (h1.mono fun t ht => ht.2.2.symm)).unique
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · have h5 : ∀ u : EuclideanSpace ℝ (Fin 3), u = 0 → ∀ w : EuclideanSpace ℝ (Fin 3),
          (mfderiv (𝓡 3) (𝓡 3) χ 0 w : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) χ u w := by
        rintro _ rfl w
        rfl
      have h6 := ((hχ.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
        h3.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq (h1.mono fun t ht => ht.2.1.symm)
      refine (h5 _ h2 _).trans (Eq.trans ?_ hV)
      rw [h6.mfderiv]
      exact (congrArg _ (one_smul ℝ _)).symm
  obtain ⟨f, f', hf0, hf, hfd, hf2, hfV⟩ := key hA hA0 hhA hV
  obtain ⟨g, g', hg0, hg, hgd, hg2, hgW⟩ := key hB hB0 hhB hW
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun v => f (v 0) + g (v 1) + v 2 • e
  have hT0 : T 0 = 0 := by simp [T, hf0, hg0]
  have hpr : ∀ i : Fin 3, Tendsto (fun v : EuclideanSpace ℝ (Fin 3) => v i) (𝓝 0) (𝓝 0) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto 0
  have hTs : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ T v := by
    filter_upwards [(hpr 0).eventually hf, (hpr 1).eventually hg] with v h0 h1
    exact ((h0.1.comp v (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt).add
      (h1.1.comp v (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.smul contDiffAt_const)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight f' +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight g' +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e
  have hTd : HasFDerivAt T L 0 := by
    have h1 := ((hfd.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).add (hgd.hasFDerivAt.comp
        (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul_const e)
    exact h1.congr_fderiv (by ext v i; simp [L])
  have hTb : Function.Bijective (fderiv ℝ T 0) := by
    rw [hTd.fderiv]
    have hinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
      have hL : w 0 • f' + w 1 • g' + w 2 • e = 0 := hw
      have h2 : w 2 = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hL
        simpa [hf2, hg2, e] using this
      rw [h2, zero_smul, add_zero] at hL
      have h3 : w 0 • V + w 1 • W = 0 := by
        have h4 : (mfderiv (𝓡 3) (𝓡 3) χ 0 (w 0 • f' + w 1 • g') : EuclideanSpace ℝ (Fin 3)) =
            w 0 • mfderiv (𝓡 3) (𝓡 3) χ 0 f' + w 1 • mfderiv (𝓡 3) (𝓡 3) χ 0 g' :=
          ((mfderiv (𝓡 3) (𝓡 3) χ 0).map_add _ _).trans (congrArg₂ (· + ·)
            ((mfderiv (𝓡 3) (𝓡 3) χ 0).map_smul _ _) ((mfderiv (𝓡 3) (𝓡 3) χ 0).map_smul _ _))
        rw [hL, hfV, hgW] at h4
        exact h4.symm.trans (map_zero _)
      obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 hVW _ _ h3
      ext i
      fin_cases i
      exacts [h0, h1, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  refine ⟨χ ∘ T, ?_, ?_, ?_⟩
  · refine IsLocalDiffeomorphAt.comp (𝓡 3) M (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hTs.mono fun v hv => hv.contMDiffAt) ?_) (hloc _)
    rwa [mfderiv_eq_fderiv]
  · filter_upwards [(hpr 0).eventually hf, (hpr 1).eventually hg] with v h0 h1
    rw [Function.comp_apply, hχ.2.2.2]
    simp [T, h0.2.2, h1.2.2, e]
  · filter_upwards [hf, hg] with t h0 h1
    constructor
    · simp [T, planePoint_apply, hg0, h0.2.1]
    · simp [T, planePoint_apply, hf0, h1.2.1]

/-- A local diffeomorphism of three-space to an oriented manifold preserves the orientation, or it
does so after a reflection of the second coordinate. -/
theorem exists_reflection_preserves (o : Manifold.Orientation (𝓡 3) M)
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) :
    ∃ (s : ℝ) (S : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)), (s = 1 ∨ s = -1) ∧
      (∀ v, S v 0 = v 0 ∧ S v 1 = s * v 1 ∧ S v 2 = v 2) ∧
        (Manifold.Orientation.euclidean 3).Preserves o (ψ ∘ S) := by
  have hpres : ∀ o' : Manifold.Orientation (𝓡 3) M,
      (Manifold.Orientation.euclidean 3).PreservesAt o' ψ 0 →
        (Manifold.Orientation.euclidean 3).Preserves o' ψ := fun o' h1 v =>
    h1.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
      (fun v _ => hψ v) (mem_univ 0) (mem_univ v)
  rcases Manifold.Orientation.preservesAt_or_neg (.euclidean 3) o
    ((hψ 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h1 | h1
  · exact ⟨1, .refl ℝ _, .inl rfl, fun v => by simp, hpres o h1⟩
  · let R := (Submodule.span ℝ {(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection
    refine ⟨-1, R, .inr rfl, fun v => ?_, fun v => ?_⟩
    · simp [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      rw [EuclideanSpace.inner_single_left, map_one]
      ring
    · exact (Manifold.Orientation.preservesAt_neg_left_iff.2 (hpres (-o) h1 (R v))).comp
        (Manifold.Orientation.euclidean_reverses_reflection (EuclideanSpace.single 1 1) (by simp) v)
        (hψ.contMDiff.mdifferentiableAt (by simp))
        (R.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt)

/-- **Charts around a crossing.** Near a crossing of two curves on a surface there are charts of the
surface with these curves as axes, up to the direction of the second one. -/
theorem exists_curveChart (o : Manifold.Orientation (𝓡 3) M) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hA : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ A)
    (hB : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ B) (hA0 : A 0 = p) (hB0 : B 0 = p) (hhA : ∀ t, h (A t) = 0)
    (hhB : ∀ t, h (B t) = 0)
    {V W : EuclideanSpace ℝ (Fin 3)} (hV : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) A 0 (1 : ℝ) = V)
    (hW : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) B 0 (1 : ℝ) = W) (hVW : LinearIndependent ℝ ![V, W]) :
    ∃ R > 0, ∀ δ > 0, ∀ U ∈ 𝓝 p,
      ∃ (r s : ℝ) (a : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M), 0 < r ∧ r ≤ δ ∧
      (s = 1 ∨ s = -1) ∧ IsSurfaceChart o h ψ ∧ range ψ ⊆ U ∧ ContDiff ℝ ∞ a ∧
      (∀ x, 0 < deriv a x) ∧ range a = Ioo (-r) r ∧
      (∀ x : ℝ, ψ (planePoint x) = A (a x) ∧ ψ (planePoint ⟨0, x⟩) = B (s * a x)) ∧
      (∀ t v, |t| < R → A t = ψ v → ∃ x : ℝ, v = planePoint x) ∧
      ∀ t v, |t| < R → B t = ψ v → ∃ y : ℝ, v = planePoint ⟨0, y⟩ := by
  obtain ⟨q, ⟨Φ, hΦ0, hqΦ⟩, hsign, haxis⟩ :=
    exists_curveGerm o hh hreg hA hB hA0 hB0 hhA hhB hV hW hVW
  have hΦo : IsOpen Φ.source := Φ.open_source
  obtain ⟨R₁, hR₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((hΦo.eventually_mem hΦ0).and hsign)
  obtain ⟨R₂, hR₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 haxis
  have hq : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R₁, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q v :=
    fun v hv => ⟨Φ, (h1 v hv).1, hqΦ⟩
  have hqi : InjOn q (ball 0 R₁) := fun v hv w hw e => Φ.toPartialEquiv.injOn (h1 v hv).1
    (h1 w hw).1 ((hqΦ (h1 v hv).1).symm.trans (e.trans (hqΦ (h1 w hw).1)))
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun δ hδ U hU => ?_⟩
  have hq0 : q 0 = p := by
    have := (h2 0 (mem_ball_self hR₂)).1
    rwa [Complex.ofReal_zero, map_zero, hA0] at this
  obtain ⟨R₃, hR₃, h3⟩ := Metric.eventually_nhds_iff_ball.1
    ((hq 0 (mem_ball_self hR₁)).contMDiffAt.continuousAt.eventually_mem (hq0.symm ▸ hU))
  set r := min (min R₁ δ) (min R₂ R₃) with hr
  have hr0 : 0 < r := lt_min (lt_min hR₁ hδ) (lt_min hR₂ hR₃)
  have hr1 : r ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  -- the whole space in a ball
  let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r
  have hu : ∀ v, u v ∈ ball 0 r := fun v => by
    have := u.map_source (x := v) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target 0 hr0] at this
  have hut : ∀ v, u v = (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := fun v => by
    simp [u, OpenPartialHomeomorph.univBall, dif_pos hr0, OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall, smul_smul]
  have hu1 : ∀ v, u v ∈ ball 0 R₁ := fun v => ball_subset_ball hr1 (hu v)
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q ∘ u) := fun v =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M ((partialDiffeomorphUnivBall 0 hr0).isLocalDiffeomorphAt (𝓡 3)
      (𝓡 3) ∞ (by simp [partialDiffeomorphUnivBall])) (hq _ (hu1 v))
  obtain ⟨s, S, hs, hS, hor⟩ := exists_reflection_preserves o hloc
  have hκ : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < r * (√(1 + ‖v‖ ^ 2))⁻¹ := fun v => by positivity
  have hsin : ∀ x, |Real.sin (Real.arctan x)| < 1 := fun x => by
    rw [← sq_lt_one_iff_abs_lt_one]
    have h1 := Real.sin_sq_add_cos_sq (Real.arctan x)
    have h2 := pow_pos (Real.cos_arctan_pos x) 2
    linarith
  have hab : ∀ x, |r * Real.sin (Real.arctan x)| < r := fun x => by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_lt_of_lt_one_right hr0 (hsin x)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hcoord : ∀ v, ∃ κ : ℝ, κ ≠ 0 ∧ u (S v) 0 = κ * v 0 ∧ u (S v) 1 = κ * (s * v 1) ∧
      u (S v) 2 = κ * v 2 := fun v => by
    obtain ⟨e0, e1, e2⟩ := hS v
    refine ⟨_, (hκ (S v)).ne', ?_⟩
    rw [hut, ← e0, ← e1, ← e2]
    exact ⟨rfl, rfl, rfl⟩
  -- the axes
  have hax : ∀ x : ℝ, u (S (planePoint x)) = planePoint ((r * Real.sin (Real.arctan x) : ℝ) : ℂ) ∧
      u (S (planePoint ⟨0, x⟩)) = planePoint ⟨0, s * (r * Real.sin (Real.arctan x))⟩ := fun x => by
    have h3 : ‖planePoint (x : ℂ)‖ ^ 2 = x ^ 2 := by
      rw [norm_planePoint, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h4 : ‖planePoint ⟨0, x⟩‖ ^ 2 = x ^ 2 := by
      rw [norm_planePoint, Complex.sq_norm, Complex.normSq_mk]
      ring
    constructor
    · rw [hut, S.norm_map, h3, Real.sin_arctan]
      obtain ⟨e0, e1, e2⟩ := hS (planePoint x)
      ext i
      fin_cases i
      · show r * (√(1 + x ^ 2))⁻¹ * S (planePoint x) 0 = r * (x / √(1 + x ^ 2))
        rw [e0]
        show r * (√(1 + x ^ 2))⁻¹ * x = _
        ring
      · show r * (√(1 + x ^ 2))⁻¹ * S (planePoint x) 1 = 0
        rw [e1]
        show r * (√(1 + x ^ 2))⁻¹ * (s * 0) = 0
        ring
      · show r * (√(1 + x ^ 2))⁻¹ * S (planePoint x) 2 = 0
        rw [e2, planePoint_apply_two, mul_zero]
    · rw [hut, S.norm_map, h4, Real.sin_arctan]
      obtain ⟨e0, e1, e2⟩ := hS (planePoint ⟨0, x⟩)
      ext i
      fin_cases i
      · show r * (√(1 + x ^ 2))⁻¹ * S (planePoint ⟨0, x⟩) 0 = 0
        rw [e0]
        exact mul_zero _
      · show r * (√(1 + x ^ 2))⁻¹ * S (planePoint ⟨0, x⟩) 1 = s * (r * (x / √(1 + x ^ 2)))
        rw [e1]
        show r * (√(1 + x ^ 2))⁻¹ * (s * x) = _
        ring
      · show r * (√(1 + x ^ 2))⁻¹ * S (planePoint ⟨0, x⟩) 2 = 0
        rw [e2, planePoint_apply_two, mul_zero]
  refine ⟨r, s, fun x => r * Real.sin (Real.arctan x), (q ∘ u) ∘ S, hr0,
    (min_le_left _ _).trans (min_le_right _ _), hs,
    ⟨hloc.contMDiff.comp S.toContinuousLinearEquiv.contDiff.contMDiff, fun v w e => ?_, hor,
      fun v => ?_⟩, ?_, ?_, fun x => ?_, ?_, fun x => ?_, fun t v ht e => ?_, fun t v ht e => ?_⟩
  · exact S.injective (u.injOn (by simp [u]) (by simp [u]) (hqi (hu1 _) (hu1 _) e))
  · show SignType.sign (h (q (u (S v)))) = _
    rw [(h1 _ (hu1 _)).2, hut, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos (hκ _), one_mul,
      (hS v).2.2]
  · rintro _ ⟨v, rfl⟩
    exact h3 _ (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hu _))
  · exact contDiff_const.mul (Real.contDiff_sin.comp Real.contDiff_arctan)
  · rw [((Real.hasDerivAt_arctan x).sin.const_mul r).deriv]
    exact mul_pos hr0 (mul_pos (Real.cos_arctan_pos x) (by positivity))
  · refine subset_antisymm ?_ fun t ht => ?_
    · rintro _ ⟨x, rfl⟩
      exact abs_lt.1 (hab x)
    · have h4 : -1 < t / r := by rw [lt_div_iff₀ hr0]; linarith [ht.1]
      have h5 : t / r < 1 := by rw [div_lt_one hr0]; exact ht.2
      refine ⟨Real.tan (Real.arcsin (t / r)), ?_⟩
      simp only
      rw [Real.arctan_tan (Real.neg_pi_div_two_lt_arcsin.2 h4) (Real.arcsin_lt_pi_div_two.2 h5),
        Real.sin_arcsin h4.le h5.le, mul_div_cancel₀ _ hr0.ne']
  · have h5 : r ≤ R₂ := (min_le_right _ _).trans (min_le_left _ _)
    have h6 := (h2 (r * Real.sin (Real.arctan x))
      (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact (hab x).trans_le h5)).1
    have h7 := (h2 (s * (r * Real.sin (Real.arctan x))) (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, hs1, one_mul]
      exact (hab x).trans_le h5)).2
    exact ⟨(congrArg q (hax x).1).trans h6, (congrArg q (hax x).2).trans h7⟩
  · have h5 := h2 t (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact ht.trans_le (min_le_right _ _))
    have h6 := hqi (by
      rw [mem_ball_zero_iff, norm_planePoint, Complex.norm_real, Real.norm_eq_abs]
      exact ht.trans_le (min_le_left _ _)) (hu1 _) (h5.1.trans e)
    obtain ⟨κ, hκ0, -, e1, e2⟩ := hcoord v
    rw [← h6] at e1 e2
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact (mul_eq_zero.1 ((mul_eq_zero.1 e1.symm).resolve_left hκ0)).resolve_left hs0
    · exact (mul_eq_zero.1 e2.symm).resolve_left hκ0
  · have h5 := h2 t (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact ht.trans_le (min_le_right _ _))
    have h6 := hqi (by
      have h7 : (⟨0, t⟩ : ℂ) = t * Complex.I := Complex.ext (by simp) (by simp)
      rw [mem_ball_zero_iff, norm_planePoint, h7, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact ht.trans_le (min_le_left _ _)) (hu1 _) (h5.2.trans e)
    obtain ⟨κ, hκ0, e0, -, e2⟩ := hcoord v
    rw [← h6] at e0 e2
    refine ⟨v 1, ?_⟩
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 e0.symm).resolve_left hκ0
    · rfl
    · exact (mul_eq_zero.1 e2.symm).resolve_left hκ0

/-- Through every point of a surface there is a curve on the surface which is transverse to a given
vector. -/
theorem exists_transverseCurve (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hp : h p = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    {V : EuclideanSpace ℝ (Fin 3)} (hV : V ≠ 0) :
    ∃ (B : ℝ → M) (W : EuclideanSpace ℝ (Fin 3)), ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ B ∧ B 0 = p ∧
      (∀ t, h (B t) = 0) ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) B 0 (1 : ℝ) = W ∧ LinearIndependent ℝ ![V, W] := by
  obtain ⟨χ, hχ, rfl⟩ := exists_isSurfaceChart o hh hp hreg
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) χ 0
  have hL : Function.Injective L :=
    ((hχ.2.2.1.isLocalDiffeomorph hχ.1 0).mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨e, he⟩ : ∃ e : ℂ, LinearIndependent ℝ ![V, L (planePoint e)] := by
    by_contra! h1
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a • V = L (planePoint 1) := by
      simpa [LinearIndependent.pair_iff' hV] using h1 1
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b • V = L (planePoint Complex.I) := by
      simpa [LinearIndependent.pair_iff' hV] using h1 Complex.I
    have h2 : b • planePoint 1 = a • planePoint Complex.I := hL (by
      rw [map_smul, map_smul, ← ha, ← hb, smul_comm])
    have h3 : b * 0 = a * 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h2
    have h4 : planePoint 1 = 0 := hL (by
      rw [← ha, ← mul_one a, ← h3, mul_zero, zero_smul, map_zero])
    exact one_ne_zero (α := ℝ) (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h4)
  have h1 : ∀ t : ℝ, (t • planePoint e) 2 = 0 := fun t => by simp
  refine ⟨fun t => χ (t • planePoint e), _, hχ.1.comp (contDiff_id.smul contDiff_const).contMDiff,
    congrArg χ (zero_smul ℝ _), fun t => ?_, ?_, he⟩
  · rw [← sign_eq_zero_iff, hχ.2.2.2, h1, sign_zero]
  · have h2 : HasDerivAt (fun t : ℝ => t • planePoint e) (planePoint e) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (planePoint e)
    have h3 := mfderiv_comp_apply_of_eq (g := χ) (f := fun t : ℝ => t • planePoint e) (x := (0 : ℝ))
      (hχ.1.mdifferentiableAt (by simp)) h2.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      (zero_smul ℝ _) (1 : ℝ)
    refine h3.trans ?_
    rw [h2.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact congrArg L (one_smul ℝ (planePoint e))

end FurtherProofs.KuperbergFramed
