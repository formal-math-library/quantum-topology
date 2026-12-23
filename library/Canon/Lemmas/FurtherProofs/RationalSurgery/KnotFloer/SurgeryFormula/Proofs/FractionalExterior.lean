/-
A curve of fractional slope crosses the lower circles transversally off the band.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalBand

/-!
# Off the band

Off the band a curve of band strands runs along parallels of the longitude.  The parallels near
the longitude form a band about it on the surface; the lower circles cross its core transversally,
so by compactness they cross all parallels near enough transversally.  Hence a curve of band
strands with slots near enough to the longitude is transverse to the lower circles as soon as its
strands are steep at their crossings.

## Main definitions

* `KnotFloer.SurgeryFormula.IsParallelGap`: how near the parallels must be.

## Main results

* `KnotFloer.SurgeryFormula.exists_isParallelGap`.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.crosses_lower`: transversality everywhere.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
open HeegaardFloer (velocity CurveFamily.hasDerivAt_velocity)
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- A smooth curve through a point of a band runs there as the band along a path of coordinates,
whose derivative gives its velocity. -/
theorem exists_bandPath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {G : ℝ × ℝ → S} (hG : IsBand G) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {ψ : ℝ} {p : ℝ × ℝ} (hp1 : |p.2| < 1)
    (hp : c (Circle.exp ψ) = G p) :
    ∃ r : ℝ → ℝ × ℝ, r ψ = p ∧ ContDiffAt ℝ ∞ r ψ ∧
      (∀ᶠ x in 𝓝 ψ, c (Circle.exp x) = G (r x)) ∧
      ∀ᶠ x in 𝓝 ψ, velocity c (Circle.exp x) = bandDeriv G (r x) (deriv r x) := by
  have hloc := hG.isLocalDiffeomorphAt p hp1
  set r : ℝ → ℝ × ℝ := fun x => hloc.localInverse (c (Circle.exp x)) with hr
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun x : ℝ => c (Circle.exp x) :=
    hc.contMDiff.comp contMDiff_circleExp
  have hsrc : c (Circle.exp ψ) ∈ hloc.localInverse.source := hp ▸ hloc.localInverse_mem_source
  have hrd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ r ψ :=
    (hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp ψ (hsm ψ)
  have hrc : ContDiffAt ℝ ∞ r ψ := contMDiffAt_iff_contDiffAt.1 hrd
  have hr0 : r ψ = p := by
    rw [hr]
    simp only
    rw [hp]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hnear : ∀ᶠ x in 𝓝 ψ, c (Circle.exp x) = G (r x) := by
    filter_upwards [hsm.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with x hx
    exact (hloc.localInverse_right_inv hx).symm
  refine ⟨r, hr0, hrc, hnear, ?_⟩
  filter_upwards [hnear.eventually_nhds, (hrc.of_le (m := 1) (by simp)).eventually (by simp)]
    with x hx hd
  exact hG.velocity_eq (hsm.of_le (by simp))
    (hd.differentiableAt (by simp)).hasDerivAt hx

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}

/-- The parallels near the angle `θ₀` in the three-manifold. -/
def parallelPlane (T : Knot.Tube K) (θ₀ η : ℝ) (x : ℝ × ℝ) : Y :=
  T 0 (x.1, (Circle.exp (θ₀ + η * clampParam x.2) : ℂ))

variable {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ}

/-- *A parallel gap*: a gap `η` about the longitude and a band `P` about it of the parallels as
far as it, in which the lower circles cross all parallels transversally. -/
structure IsParallelGap (T : Knot.Tube K) (φ : Fin t → E3 → Y) (ι : S → Y)
    (F : WindingFrame S (t + 1)) (σ : ℝ × ℝ → ℝ) (η : ℝ) (P : ℝ × ℝ → S) : Prop
    extends IsSlotGap T φ F σ η where
  isBand : IsBand P
  level_parallel : ∀ p : ℝ × ℝ, |p.2| < 1 →
    ι (P p) = T 0 (p.1, (Circle.exp (F.s₀ + η * p.2) : ℂ))
  transverse : ∀ i (v : Circle) (p : ℝ × ℝ), |p.2| < 1 → F.lower i v = P p →
    ((starRingEnd ℂ) (velocity (F.lower i) v) * bandDeriv P p (1, 0)).im ≠ 0

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

omit [RiemannSurface S] [T2Space X] in
/-- The parallels as far as a gap form a band about the longitude on the surface. -/
theorem exists_parallelBand [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) {θ₀ η : ℝ} (hη : 0 < η) (hηπ : η < π)
    (hfeet : ∀ a c : ℝ, |c - θ₀| ≤ 2 * η →
      T 0 (a, (Circle.exp c : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ P : ℝ × ℝ → S, IsBand P ∧ ∀ x, level C (Φ (P x)) = parallelPlane T θ₀ η x := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (parallelPlane T θ₀ η) := by
    refine (T.contMDiff 0).comp (ContMDiff.prodMk contDiff_fst.contMDiff ?_)
    simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul (contDiff_clampParam.comp contDiff_snd)))).mul
      contDiff_const)).contMDiff
  obtain ⟨γ, hγs, hγ⟩ := exists_contMDiff_lift (X := X) h.isLocalDiffeomorph h.injective hsm (by
    rw [h.range_level, frontier_tunnelBody hφ]
    rintro _ ⟨x, rfl⟩
    refine Or.inl ⟨T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩, fun hm => hfeet _ _ ?_
      (iUnion_mono (fun i => image_mono fun y (hy : y ∈ tunnelFeet) =>
        (⟨hy.1, hy.2.le⟩ : y ∈ closedFeet)) hm)⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hη, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_clampParam_le _) hη.le)
  set P : ℝ × ℝ → S := Φ.symm ∘ γ with hP
  have hPs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ P := Φ.symm.contMDiff.comp hγs
  have hlev : ∀ x, level C (Φ (P x)) = parallelPlane T θ₀ η x := fun x => by
    rw [hP, comp_apply, Φ.apply_symm_apply, hγ]
  have hlevi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  refine ⟨P, ⟨hPs, fun s u => Φ.injective (hlevi ?_), fun x hx => ?_, fun x y hx hy e => ?_⟩, hlev⟩
  · refine (hlev _).trans (Eq.trans ?_ (hlev _).symm)
    exact T.periodic 0 s _
  · have he : parallelPlane T θ₀ η =ᶠ[𝓝 x]
        T 0 ∘ fun y : ℝ × ℝ => (y.1, (Circle.exp (θ₀ + η * y.2) : ℂ)) := by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hx)] with y hy
      simp only [parallelPlane, comp_apply, clampParam_of_abs_le (le_of_lt hy)]
    have hZ : HasFDerivAt (fun y : ℝ × ℝ => (Circle.exp (θ₀ + η * y.2) : ℂ))
        ((ContinuousLinearMap.toSpanSingleton ℝ
          ((Circle.exp (θ₀ + η * x.2) : ℂ) * ((η : ℂ) * Complex.I))).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
      have h1 : HasDerivAt (fun u : ℝ => (Circle.exp (θ₀ + η * u) : ℂ))
          ((Circle.exp (θ₀ + η * x.2) : ℂ) * ((η : ℂ) * Complex.I)) x.2 := by
        simpa only [Circle.coe_exp, mul_one, id_eq] using
          ((((hasDerivAt_id x.2).const_mul η).const_add θ₀).ofReal_comp.mul_const Complex.I).cexp
      exact h1.hasFDerivAt.comp x hasFDerivAt_snd
    have hcomp := ((T.contMDiff 0).mdifferentiable (by simp)
        (x.1, (Circle.exp (θ₀ + η * x.2) : ℂ))).hasMFDerivAt.comp x
      ((hasFDerivAt_fst (p := x)).hasMFDerivAt.prodMk hZ.hasMFDerivAt)
    have hinjY : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (parallelPlane T θ₀ η) x) := by
      rw [he.mfderiv_eq, hcomp.mfderiv]
      refine Injective.comp (g := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0)
        (x.1, (Circle.exp (θ₀ + η * x.2) : ℂ))) (T.mfderiv_injective 0 _) ?_
      intro v w hvw
      have hvw' : ((v : ℝ × ℝ).1,
            ((v : ℝ × ℝ).2) • ((Circle.exp (θ₀ + η * x.2) : ℂ) * ((η : ℂ) * Complex.I))) =
          ((w : ℝ × ℝ).1,
            ((w : ℝ × ℝ).2) • ((Circle.exp (θ₀ + η * x.2) : ℂ) * ((η : ℂ) * Complex.I))) := hvw
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw'
      simp only at h1 h2
      exact Prod.ext h1 (smul_left_injective ℝ (mul_ne_zero (Circle.coe_ne_zero _)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne') Complex.I_ne_zero)) h2)
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P x) := by
      rw [hP, mfderiv_comp x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (hγs.mdifferentiable (by simp) _)]
      refine Injective.comp (g := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) Φ.symm (γ x)) ?_
        (injective_mfderiv_of_level h.isLocalDiffeomorph hγ (hγs.mdifferentiable (by simp) _) hinjY)
      rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (γ x)).injective
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hPs y) ?_
    set A : (ℝ × ℝ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩
  · have e' : torusPoint T x.1 (θ₀ + η * x.2) = torusPoint T y.1 (θ₀ + η * y.2) := by
      have := congrArg (fun p => level C (Φ p)) e
      simp only [hlev, parallelPlane, clampParam_of_abs_le hx.le, clampParam_of_abs_le hy.le]
        at this
      exact this
    obtain ⟨⟨k, hk⟩, m, hm⟩ := torusPoint_eq_iff.1 e'
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have hπ := Real.pi_pos
    have e : η * (x.2 - y.2) = m * (2 * π) := by linarith
    have u1 : η * (x.2 - y.2) < η * 2 := mul_lt_mul_of_pos_left (by linarith) hη
    have u2 : η * -2 < η * (x.2 - y.2) := mul_lt_mul_of_pos_left (by linarith) hη
    have h1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (a := 2 * π) (by linarith) (by linarith)
    have h2 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right (a := 2 * π) (by linarith) (by linarith)
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    obtain rfl : m = 0 := by omega
    exact ⟨mul_left_cancel₀ hη.ne' (by push_cast at hm; linarith), k, by linarith⟩

/-- **A tube frame has a parallel gap.** -/
theorem exists_isParallelGap (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ) :
    ∃ η P, IsParallelGap T φ (level C ∘ Φ) F σ η P := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hlevi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  have hι : Injective (level C ∘ Φ) := hlevi.comp Φ.injective
  obtain ⟨η₀, hgap⟩ := exists_isSlotGap W hι (fun i => continuous_chart hφ i)
  set η₁ := min (η₀ / 4) (π / 2) with hη₁d
  have hη₁ : 0 < η₁ := lt_min (by linarith [hgap.pos]) (by linarith [Real.pi_pos])
  obtain ⟨P₁, hP₁, hlev⟩ := exists_parallelBand (Φ := Φ) h hφ hη₁
    ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos])) fun a c hc =>
      hgap.parallel a c (hc.trans_lt (by linarith [min_le_left (η₀ / 4) (π / 2), hgap.pos]))
  have hlev' : ∀ p : ℝ × ℝ, |p.2| < 1 →
      level C (Φ (P₁ p)) = T 0 (p.1, (Circle.exp (F.s₀ + η₁ * p.2) : ℂ)) := fun p hp => by
    rw [hlev, parallelPlane, clampParam_of_abs_le hp.le]
  -- transversality along the longitude
  have hcore : ∀ i v (x : ℝ), F.lower i v = P₁ (x, 0) →
      ((starRingEnd ℂ) (velocity (F.lower i) v) * bandDeriv P₁ (x, 0) (1, 0)).im ≠ 0 := by
    intro i v x hv
    obtain ⟨u, hu⟩ : ∃ u, (level C ∘ Φ) (F.long u) = T 0 (x, (Circle.exp F.s₀ : ℂ)) := by
      have : T 0 (x, (Circle.exp F.s₀ : ℂ)) ∈ range fun u => (level C ∘ Φ) (F.long u) := by
        rw [W.level_long]
        exact ⟨x, rfl⟩
      exact this
    have hux : F.long u = P₁ (x, 0) := hι (by
      rw [hu, comp_apply, hlev' (x, 0) (by simp)]
      simp)
    obtain ⟨ψ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨r, hr0, hrc, hrn, hrv⟩ :=
      exists_bandPath hP₁ F.isRadius.isSmoothEmbedding (p := (x, 0)) (by simp) hux
    have hsnd : ∀ᶠ z in 𝓝 ψ, (r z).2 = 0 := by
      have hs : ∀ᶠ z in 𝓝 ψ, |(r z).2| < 1 :=
        (continuous_abs.comp continuous_snd).continuousAt.comp hrc.continuousAt
          |>.preimage_mem_nhds (Iio_mem_nhds (by simp only [comp_apply, hr0]; norm_num))
      filter_upwards [hrn, hs] with z hz hz1
      obtain ⟨a, ha⟩ := W.level_long ▸
        mem_range_self (f := fun w => (level C ∘ Φ) (F.long w)) (Circle.exp z)
      simp only [comp_apply] at ha
      rw [hz, hlev' _ hz1] at ha
      obtain ⟨-, m, hm⟩ := torusPoint_eq_iff.1 ha
      obtain ⟨h1, h2⟩ := abs_lt.1 hz1
      have hle : η₁ ≤ π / 2 := min_le_right _ _
      have u1 : η₁ * (r z).2 < η₁ * 1 := mul_lt_mul_of_pos_left h2 hη₁
      have u2 : η₁ * -1 < η₁ * (r z).2 := mul_lt_mul_of_pos_left h1 hη₁
      have h3 : (m : ℝ) < 1 :=
        lt_of_mul_lt_mul_right (a := 2 * π) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have h4 : (-1 : ℝ) < m :=
        lt_of_mul_lt_mul_right (a := 2 * π) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have h3' : m < 1 := by exact_mod_cast h3
      have h4' : -1 < m := by exact_mod_cast h4
      obtain rfl : m = 0 := by omega
      have : η₁ * (r z).2 = 0 := by push_cast at hm; linarith
      exact (mul_eq_zero.1 this).resolve_left hη₁.ne'
    have hd : HasDerivAt r (deriv r ψ) ψ := (hrc.differentiableAt (by simp)).hasDerivAt
    have h2 : (deriv r ψ).2 = 0 :=
      ((hasFDerivAt_snd (p := r ψ)).comp_hasDerivAt ψ hd).unique
        ((hasDerivAt_const ψ (0 : ℝ)).congr_of_eventuallyEq hsnd)
    have hvel := hrv.self_of_nhds
    rw [hr0, show deriv r ψ = (deriv r ψ).1 • ((1, 0) : ℝ × ℝ) from
      Prod.ext (by simp) (by simp [h2]), map_smul] at hvel
    have hne := F.long_transverse i v (Circle.exp ψ) (hv.trans hux.symm)
    rw [hvel] at hne
    intro h0
    refine hne ?_
    rw [Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul, h0, mul_zero]
  -- the good parameters
  set O : Set ((ℝ × ℝ) × ℝ) := {y | |y.2| < 1 → ∀ i, F.lower i (Circle.exp y.1.1) =
    P₁ (y.1.2, y.2) →
    ((starRingEnd ℂ) (velocity (F.lower i) (Circle.exp y.1.1)) *
      bandDeriv P₁ (y.1.2, y.2) (1, 0)).im ≠ 0} ∩ {y | |y.2| < 1}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨⟨z, x⟩, u⟩ ⟨hy, hu : |u| < 1⟩
    have hu' : ∀ᶠ y in 𝓝 ((z, x), u), |y.2| < 1 :=
      (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds hu)
    have key : ∀ i, ∀ᶠ y in 𝓝 ((z, x), u), F.lower i (Circle.exp y.1.1) = P₁ (y.1.2, y.2) →
        ((starRingEnd ℂ) (velocity (F.lower i) (Circle.exp y.1.1)) *
          bandDeriv P₁ (y.1.2, y.2) (1, 0)).im ≠ 0 := by
      intro i
      have hcA : Continuous fun y : (ℝ × ℝ) × ℝ => F.lower i (Circle.exp y.1.1) :=
        (F.lower_isSmoothEmbedding i).isEmbedding.continuous.comp
          (Circle.exp.continuous.comp (continuous_fst.comp continuous_fst))
      have hcB : Continuous fun y : (ℝ × ℝ) × ℝ => P₁ (y.1.2, y.2) :=
        hP₁.contMDiff.continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      by_cases he : F.lower i (Circle.exp z) = P₁ (x, u)
      · obtain ⟨r, hr0, hrc, hrn, hrv⟩ :=
          exists_bandPath hP₁ (F.lower_isSmoothEmbedding i) (p := (x, u)) hu he
        have hne : (deriv r z).2 ≠ 0 := by
          intro h0
          have := hy hu i he
          rw [hrv.self_of_nhds, hr0, show deriv r z = (deriv r z).1 • ((1, 0) : ℝ × ℝ) from
            Prod.ext (by simp) (by simp [h0]), map_smul, Complex.real_smul, map_mul,
            Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul,
            ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, mul_zero] at this
          exact this rfl
        have hdc : ContinuousAt (fun w => (deriv r w).2) z :=
          continuous_snd.continuousAt.comp
            ((hrc.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)
        have hloc := hP₁.isLocalDiffeomorphAt (x, u) hu
        have hin : ∀ᶠ y in 𝓝 ((z, x), u), (y.1.2, y.2) ∈ hloc.localInverse.target :=
          ((continuous_snd.comp continuous_fst).prodMk
            continuous_snd).continuousAt.preimage_mem_nhds
            (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target)
        have hrin : ∀ᶠ y in 𝓝 ((z, x), u), r y.1.1 ∈ hloc.localInverse.target :=
          (hrc.continuousAt.comp' (x := ((z, x), u))
            (continuous_fst.comp continuous_fst).continuousAt).preimage_mem_nhds
            (hloc.localInverse.open_target.mem_nhds (by
              simp only [comp_apply, hr0]
              exact hloc.localInverse_mem_target))
        have hz : Tendsto (fun y : (ℝ × ℝ) × ℝ => y.1.1) (𝓝 ((z, x), u)) (𝓝 z) :=
          (continuous_fst.comp continuous_fst).continuousAt
        filter_upwards [hu', hin, hrin, hz.eventually hrn, hz.eventually hrv,
          hz.eventually (hdc.eventually_ne hne)] with y hy1 hy2 hy3 hy4 hy5 hy6 he'
        have hr : r y.1.1 = (y.1.2, y.2) := by
          have := congrArg hloc.localInverse (hy4.symm.trans he')
          exact ((hloc.localInverse_eqOn_left hy3).symm.trans this).trans
            (hloc.localInverse_eqOn_left hy2)
        rw [hy5, hr]
        exact hP₁.im_conj_mul_ne_zero hy1 (by simpa using hy6)
      · filter_upwards [(hcA.prodMk hcB).continuousAt.preimage_mem_nhds
          (isClosed_diagonal.isOpen_compl.mem_nhds (show (F.lower i (Circle.exp z), P₁ (x, u)) ∈
            (diagonal S)ᶜ from he))] with y hy1 he'
        exact absurd he' hy1
    filter_upwards [hu', eventually_all.2 key] with y h1 h2
    exact ⟨fun _ => h2, h1⟩
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma
    ((isCompact_Icc (a := -π) (b := π)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)))
    (isCompact_singleton (x := (0 : ℝ))) hO (fun y hy => by
      obtain ⟨⟨z, x⟩, u⟩ := y
      obtain ⟨-, rfl : u = 0⟩ := hy
      exact ⟨fun _ i he => hcore i _ x he, show |(0 : ℝ)| < 1 by simp⟩)
  obtain ⟨c, hc, hcB⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  -- shrink the band
  set w := min c 1
  have hw : 0 < w := lt_min hc one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  have hle : η₁ * w ≤ η₀ := by nlinarith [min_le_left (η₀ / 4) (π / 2), hη₁, hgap.pos]
  obtain ⟨P, hP, hlevP⟩ := exists_parallelBand (Φ := Φ) h hφ (θ₀ := F.s₀) (mul_pos hη₁ hw)
    ((mul_le_of_le_one_right hη₁.le hw1).trans_lt
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))) fun a b hb => by
      refine hgap.parallel a b (hb.trans_lt ?_)
      nlinarith [min_le_left (η₀ / 4) (π / 2), hη₁, hgap.pos]
  have hPeq : ∀ p : ℝ × ℝ, |p.2| < 1 → P p = P₁ (p.1, w * p.2) := fun p hp => by
    refine hι ?_
    have h1 : |w * p.2| < 1 := by
      rw [abs_mul, abs_of_pos hw]
      nlinarith [abs_nonneg p.2]
    rw [comp_apply, comp_apply, hlev' _ h1, hlevP, parallelPlane, clampParam_of_abs_le hp.le,
      mul_assoc]
  refine ⟨η₁ * w, P, ⟨⟨mul_pos hη₁ hw, fun a b hb => hgap.parallel a b (hb.trans_le hle),
    fun b s θ k i m hb => hgap.transition b s θ k i m (hb.trans_le hle),
    fun i x hx k => hle.trans (hgap.level i x hx k)⟩, hP, fun p hp => ?_, ?_⟩⟩
  · rw [comp_apply, hlevP, parallelPlane, clampParam_of_abs_le hp.le]
  intro i v p hp hv
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Icc (-π) π, Circle.exp z = v :=
    ⟨Complex.arg (v : ℂ), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, Circle.exp_arg v⟩
  set k := toIcoDiv Real.two_pi_pos 0 p.1
  set x := toIcoMod Real.two_pi_pos 0 p.1
  have hx : p.1 = x + k * (2 * π) := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 p.1
  have h1 : |w * p.2| < 1 := by
    rw [abs_mul, abs_of_pos hw]
    nlinarith [abs_nonneg p.2]
  have hgood := hAB (show ((z, x), w * p.2) ∈ A ×ˢ B from ⟨hA ⟨hz, hmem.1, by linarith [hmem.2]⟩,
    hcB (by
      rw [mem_ball, Real.dist_0_eq_abs, abs_mul, abs_of_pos hw]
      nlinarith [abs_nonneg p.2, min_le_left c 1])⟩)
  have he : F.lower i (Circle.exp z) = P₁ (x, w * p.2) := by
    rw [hv, hPeq p hp, hx]
    exact hP₁.periodic_int k _ _
  have hne := hgood.1 h1 i he
  -- the derivative of the shrunk band along the parallels
  have hder : bandDeriv P p (1, 0) = bandDeriv P₁ (x, w * p.2) (1, 0) := by
    have hq : HasFDerivAt (fun y : ℝ × ℝ => (y.1 - k * (2 * π), w * y.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hasFDerivAt_fst (p := p)).sub_const _).prodMk (hasFDerivAt_snd.const_mul w)
    have hev : P =ᶠ[𝓝 p] fun y => P₁ (y.1 - k * (2 * π), w * y.2) := by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hp)] with y hy
      rw [hPeq y hy]
      conv_lhs => rw [show y.1 = y.1 - k * (2 * π) + k * (2 * π) by ring]
      exact hP₁.periodic_int k _ _
    have hPp : P p = P₁ (x, w * p.2) := hv.symm.trans he
    have hd := hP.hasFDerivAt_bandDeriv p
    have hd₁ := hP₁.hasFDerivAt_bandDeriv (x, w * p.2)
    rw [hPp] at hd
    have hd₁' : HasFDerivAt (chartAt ℂ (P₁ (x, w * p.2)) ∘ P₁) (bandDeriv P₁ (x, w * p.2))
        ((fun y : ℝ × ℝ => (y.1 - k * (2 * π), w * y.2)) p) := by
      simpa [hx] using hd₁
    have hcomp := hd₁'.comp p hq
    have := hd.unique (hcomp.congr_of_eventuallyEq (hev.fun_comp (chartAt ℂ (P₁ (x, w * p.2)))))
    rw [this]
    simp
  rw [hder]
  exact hne

omit [RiemannSurface S] [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- Between two windows the glued function is constant. -/
theorem IsAngleStrands.stackedLevel_gap {q : ℕ} {N : ℤ} {A : ℤ → ℝ → ℝ} (h : IsAngleStrands q N A)
    (hδ : 0 < δ₀) {i : ℤ} {x : ℝ}
    (hx : x - a₀ - i * (2 * π) ∈ Ioo (δ₀ * (7 / 8)) (2 * π - δ₀ * (7 / 8))) :
    stackedLevel N a₀ δ₀ A x = A (N * i) (-1) := by
  rcases lt_or_ge (x - a₀ - i * (2 * π)) π with hlt | hge
  · conv_lhs => rw [show x = a₀ + i * (2 * π) + (x - a₀ - i * (2 * π)) by ring]
    rw [stackedLevel_eq ⟨by nlinarith [Real.pi_gt_three, hx.1], hlt⟩,
      h.left _ _ ((div_le_iff₀ hδ).2 (by linarith [hx.1]))]
  · conv_lhs => rw [show x = a₀ + ((i + 1 : ℤ) : ℝ) * (2 * π) +
      (x - a₀ - i * (2 * π) - 2 * π) by push_cast; ring]
    rw [stackedLevel_eq ⟨by linarith, by nlinarith [hx.2, Real.pi_gt_three]⟩,
      h.right _ _ ((le_div_iff₀ hδ).2 (by linarith [hx.2]))]
    congr 1
    ring

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] in
/-- **A curve of band strands crosses the lower circles transversally** when its slots are within
a parallel gap and its strands have non-zero slope at their crossings. -/
theorem IsFractionalCurve.crosses_lower {ι : S → Y} {η : ℝ} {P : ℝ × ℝ → S} {q : ℕ} {N : ℤ}
    {ε b : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
    (hγ : IsFractionalCurve T ι a₀ δ₀ σ q N L γ) (hL : IsBandStrands q N ε b L)
    (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Injective ι) (hgap : IsParallelGap T φ ι F σ η P)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    (hd : ∀ j θ i, |θ| < 3 / 4 → L j θ ∈ F.level F.μ i → deriv (L j) θ ≠ 0)
    {i : Fin (t + 1)} {v u : Circle} (hv : F.lower i v = γ u) :
    ((starRingEnd ℂ) (velocity (F.lower i) v) * velocity γ u).im ≠ 0 := by
  have hA := hL.isAngleStrands W hι
  have hS := hA.isSlopeLevel (a₀ := a₀) W.pos W.le_one
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  obtain ⟨y, rfl⟩ := Circle.exp_surjective u
  set x := (q : ℝ) * y with hxd
  by_cases hwin : ∃ n : ℤ, |x - a₀ - n * (2 * π)| ≤ δ₀ * (7 / 8)
  · obtain ⟨n, hn⟩ := hwin
    set θ := -(x - a₀ - n * (2 * π)) / δ₀ with hθd
    have hθ : |θ| ≤ 7 / 8 := by
      rw [hθd, abs_div, abs_neg, abs_of_pos W.pos, div_le_iff₀ W.pos]
      linarith
    have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
    have hxθ : x = a₀ + n * (2 * π) - δ₀ * θ := by
      rw [hθd, mul_div_cancel₀ _ W.pos.ne']
      ring
    -- the point is in the band
    obtain ⟨z, hz⟩ : ∃ z, σ (z, θ) = angleStrands σ L (N * n) θ := by
      set w := angleStrands σ L (N * n) θ
      set z₁ := w - σ (0, θ)
      have hc : Continuous fun z => σ (z, θ) := W.contDiff_angle.continuous.comp (by fun_prop)
      set k := ⌊z₁ / (2 * π)⌋
      have h1 : σ ((k : ℝ) * (2 * π), θ) ≤ w := by
        have := angle_add_int_mul W 0 θ k
        rw [zero_add] at this
        have hk := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (z₁ / (2 * π)))
        simp only [z₁] at hk
        rw [this]
        linarith
      have h2 : w ≤ σ (((k + 1 : ℤ) : ℝ) * (2 * π), θ) := by
        have := angle_add_int_mul W 0 θ (k + 1)
        rw [zero_add] at this
        have hk := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (z₁ / (2 * π)))
        simp only [z₁] at hk
        rw [this]
        push_cast
        linarith
      obtain ⟨z, -, hz⟩ := intermediate_value_Icc
        (by push_cast; linarith [Real.two_pi_pos]) hc.continuousOn ⟨h1, h2⟩
      exact ⟨z, hz⟩
    have hu : γ (Circle.exp y) = F.band F.μ (z, θ) := hι (by
      rw [hγ.apply_eq, hS.torusLoop_exp, W.level_band _ hθ1, ← hxd, hxθ,
        IsAngleStrands.stackedLevel_band W.pos W.le_one n hθ1.le]
      exact torusPoint_eq_iff.2 ⟨⟨n, by ring⟩, 0, by simp [hz]⟩)
    obtain ⟨hθ', -, -⟩ := (hγ.band_mem_lower_iff hL W hι hgap.toIsSlotGap hb hθ i).1
      ⟨⟨_, hu⟩, ⟨v, hv.trans hu⟩⟩
    refine hγ.im_conj_velocity_ne_zero hL W hι hθ' hv hu fun j hj => hd j θ i hθ' ?_
    rw [hj]
    exact ((F.isRadial F.μ).mem_iff i (z, θ) hθ1).1 ⟨v, hv.trans hu⟩
  · push Not at hwin
    set n := ⌊(x - a₀) / (2 * π)⌋
    have hn1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((x - a₀) / (2 * π)))
    have hn2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((x - a₀) / (2 * π)))
    have hy1 : x - a₀ - n * (2 * π) ∈ Ioo (δ₀ * (7 / 8)) (2 * π - δ₀ * (7 / 8)) := by
      have e1 := hwin n
      have e2 := hwin (n + 1)
      rw [abs_of_nonneg (by linarith)] at e1
      rw [abs_of_neg (by push_cast; linarith)] at e2
      push_cast at e2
      exact ⟨by linarith, by linarith⟩
    -- it runs along a parallel of the gap
    obtain ⟨k, hk⟩ := hb (N * n)
    set c := (b + slotLevel q ε (N * n) - k * (2 * π) - F.s₀) / η with hcd
    have hη := hgap.toIsSlotGap.pos
    have hc : |c| < 1 := by rwa [hcd, abs_div, abs_of_pos hη, div_lt_one hη]
    have hloc : ∀ᶠ z in 𝓝 y, γ (Circle.exp z) = P ((q : ℝ) * z, c) := by
      filter_upwards [(by fun_prop : Continuous fun z : ℝ => (q : ℝ) * z - a₀ - n * (2 * π))
        |>.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy1)] with z hz
      refine hι ?_
      rw [hγ.apply_eq, hS.torusLoop_exp, hA.stackedLevel_gap W.pos hz,
        hgap.level_parallel _ hc]
      refine torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, ?_⟩
      rw [angleStrands, heightCutoff_of_ge (by norm_num) (show (7 / 8 : ℝ) ≤ |-1| by norm_num),
        hL.left _ (-1) (by norm_num), hcd, mul_div_cancel₀ _ hη.ne']
      ring
    have hvel : velocity γ (Circle.exp y) = bandDeriv P ((q : ℝ) * y, c) ((q : ℝ), 0) :=
      hgap.isBand.velocity_eq
        ((hγ.isSmoothEmbedding.contMDiff.comp contMDiff_circleExp).of_le (by simp))
        (q := fun z => ((q : ℝ) * z, c))
        ((((hasDerivAt_id y).const_mul (q : ℝ)).congr_deriv (mul_one _)).prodMk
          (hasDerivAt_const y c)) hloc
    have hne := hgap.transverse i v ((q : ℝ) * y, c) hc (hv.trans hloc.self_of_nhds)
    rw [hvel, show ((q : ℝ), (0 : ℝ)) = (q : ℝ) • ((1, 0) : ℝ × ℝ) by simp, map_smul,
      Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]
    exact mul_ne_zero hq hne

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
