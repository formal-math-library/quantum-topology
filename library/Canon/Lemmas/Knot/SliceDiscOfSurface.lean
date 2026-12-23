/-
A slice disc is parametrised by the closed disc.
-/
import Canon.Knot.SliceKnot
import Canon.Lemmas.Analysis.CircleReparametrisation
import Canon.Lemmas.Knot.LevelAtlas
import Canon.Lemmas.Knot.SliceDiscSurface
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Surface.DiscParametrisation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The parametrisation of a slice disc

A slice disc, a surface of genus zero in the four-ball bounded by a knot, is parametrised by the
closed disc, its boundary as the knot is, and leaves the ball transversally.

## Main results

* `Knot.IsSlice.exists_disc_of_isSurface`: a parametrisation of a given slice disc.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace Real

namespace Knot.IsSlice

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

variable {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}

/-- A chart that flattens the ball carries the sphere to the edge of the half-space. -/
theorem apply_zero_eq_iff
    (hball : φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0})
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ φ.source) : φ x 0 = 0 ↔ ‖x‖ = 1 := by
  have hiff : ∀ x' ∈ φ.source, 0 ≤ φ x' 0 ↔ ‖x'‖ ≤ 1 := by
    intro x' hx'
    constructor
    · intro h
      obtain ⟨z, ⟨hz, hzb⟩, e⟩ := hball.symm ▸ (show φ x' ∈ φ.target ∩ {y | 0 ≤ y 0} from
        ⟨φ.map_source hx', h⟩)
      rw [← φ.injOn hz hx' e]
      exact mem_closedBall_zero_iff.1 hzb
    · intro h
      have : φ x' ∈ φ '' (φ.source ∩ closedBall 0 1) :=
        ⟨x', ⟨hx', mem_closedBall_zero_iff.2 h⟩, rfl⟩
      rw [hball] at this
      exact this.2
  constructor
  · intro h0
    refine le_antisymm ((hiff x hx).1 h0.ge) (not_lt.1 fun hlt => ?_)
    have hO : φ '' (φ.source ∩ ball 0 1) ∈ 𝓝 (φ x) :=
      (φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_ball) inter_subset_left).mem_nhds
        ⟨x, ⟨hx, mem_ball_zero_iff.2 hlt⟩, rfl⟩
    have hc : ContinuousAt (fun s : ℝ => φ x - s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0
        := by
      fun_prop
    have h2 := (hc.preimage_mem_nhds (by simpa using hO))
    obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 h2
    obtain ⟨z, ⟨hz, hzb⟩, e⟩ := hε' (show ε / 2 ∈ ball (0 : ℝ) ε by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (by linarith)]; linarith)
    have h3 := (hiff z hz).2 (mem_ball_zero_iff.1 hzb).le
    rw [e] at h3
    simp [h0] at h3
    linarith
  · intro h1
    refine le_antisymm (not_lt.1 fun hlt => ?_) ((hiff x hx).2 h1.le)
    -- points just outside the ball are near
    have hc : ContinuousAt (fun s : ℝ => s • x) 1 := by fun_prop
    have hcφ : ContinuousAt (fun s : ℝ => φ (s • x) 0) 1 :=
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).continuousAt.comp
        ((φ.continuousAt hx).comp_of_eq hc (one_smul ℝ x))
    have h2 : ∀ᶠ s in 𝓝 (1 : ℝ), s • x ∈ φ.source ∧ 0 < φ (s • x) 0 :=
      Filter.Eventually.and (hc.preimage_mem_nhds (by simpa using φ.open_source.mem_nhds hx))
        (continuousAt_const.eventually_lt hcφ (by rwa [one_smul]))
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 h2
    obtain ⟨hs, hs'⟩ := hε' (show dist (1 + ε / 2) (1 : ℝ) < ε by
      rw [dist_eq_norm, add_sub_cancel_left, Real.norm_of_nonneg (by linarith)]; linarith)
    have h3 := (hiff _ hs).1 hs'.le
    rw [norm_smul, h1, Real.norm_of_nonneg (by linarith), mul_one] at h3
    linarith

/-- A local diffeomorphism of the plane that keeps the norm is onto. -/
theorem surjective_of_norm_eq {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) (hn : ∀ z, ‖h z‖ = ‖z‖)
    (hd : ∀ z, Injective (fderiv ℝ h z)) : Surjective h := by
  refine range_eq_univ.1 (IsClopen.eq_univ ⟨?_, ?_⟩ (range_nonempty h))
  · refine isClosed_of_closure_subset fun w hw => ?_
    have hc : IsClosed (h '' closedBall 0 (‖w‖ + 1)) :=
      ((isCompact_closedBall 0 _).image hh.continuous).isClosed
    refine image_subset_range h _ (hc.closure_subset_iff.2 (fun x hx => ?_)
      (isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 (lt_add_one ‖w‖), hw⟩))
    obtain ⟨hx1, z, rfl⟩ := hx
    exact ⟨z, mem_closedBall_zero_iff.2 (hn z ▸ (mem_ball_zero_iff.1 hx1).le), rfl⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, rfl⟩
    rw [← (hh.contDiffAt.hasStrictFDerivAt (x := z) (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
        (show Injective (fderiv ℝ h z).toLinearMap from hd z)))]
    exact range_mem_map

/-- A slice disc is parametrised by the closed disc, its boundary as the knot is, and leaves the
ball transversally. -/
theorem exists_disc_of_isSurface {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : IsSurface K S 0) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ d ∧ InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z)) ∧
      (∀ z, ‖z‖ < 1 → ‖d z‖ < 1) ∧ (∀ θ : ℝ, d (Complex.exp (θ * Complex.I)) = K 0 θ) ∧
      d '' closedBall 0 1 = S ∧ ∀ z, ‖z‖ = 1 → 0 < ⟪d z, fderiv ℝ d z z⟫_ℝ := by
  obtain ⟨hch, hSK, htype⟩ := hS
  choose Φc hmem hsm hsm' hball hplane using hch
  -- the surface lies in the ball
  have hSb : ∀ x ∈ S, ‖x‖ ≤ 1 := by
    intro x hx
    have h : Φc x hx x ∈ Φc x hx '' ((Φc x hx).source ∩ S) := ⟨x, ⟨hmem x hx, hx⟩, rfl⟩
    rw [hplane x hx] at h
    have h' : Φc x hx x ∈ (Φc x hx).target ∩ {y | 0 ≤ y 0} := ⟨h.1, h.2.1⟩
    rw [← hball x hx] at h'
    obtain ⟨z, ⟨hz, hzb⟩, e⟩ := h'
    rw [← (Φc x hx).injOn hz (hmem x hx) e]
    exact mem_closedBall_zero_iff.1 hzb
  -- the atlas
  have hcharts : ∀ x : S, ∃ e : Manifold.HalfPlaneChart flatPlaneIncl flatPlaneProj S x,
      (flatPlaneProj (e.toFlat x) 0 = 0 ↔ (x : EuclideanSpace ℝ (Fin 4)) ∈ sphere 0 1) :=
    fun x => ⟨⟨Φc x x.2, hmem x x.2, hsm x x.2, hsm' x x.2, flatPlaneProj_flatPlaneIncl, by
        rw [hplane x x.2]
        congr 1
        ext y
        change (0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0) ↔
          (flatPlaneIncl (flatPlaneProj y) = y ∧ 0 ≤ flatPlaneProj y 0)
        rw [flatPlaneIncl_flatPlaneProj_eq_iff, flatPlaneProj_apply_zero]
        tauto⟩, by
        rw [flatPlaneProj_apply_zero, mem_sphere_zero_iff_norm]
        exact apply_zero_eq_iff (hball x x.2) (hmem x x.2)⟩
  obtain ⟨cs, hmf, hdom, hinj, hbd⟩ := Manifold.exists_chartedSpace_of_halfPlaneChart hcharts
  let _ := cs
  have := hmf
  obtain ⟨d₀, hd₀, hd₀i, hd₀d, hd₀r, hd₀b⟩ :=
    Surface.exists_param_closedBall htype hdom.2 Subtype.val_injective hinj
  rw [Subtype.range_coe] at hd₀r
  have hd₀S : ∀ z ∈ closedBall (0 : ℂ) 1, d₀ z ∈ S := fun z hz => hd₀r ▸ ⟨z, hz, rfl⟩
  have hd₀1 : ∀ z ∈ closedBall (0 : ℂ) 1, (‖z‖ = 1 ↔ ‖d₀ z‖ = 1) := by
    intro z hz
    rw [hd₀b z hz, hbd, image_preimage_eq_inter_range, Subtype.range_coe]
    exact ⟨fun h => mem_sphere_zero_iff_norm.1 h.1,
      fun h => ⟨mem_sphere_zero_iff_norm.2 h, hd₀S z hz⟩⟩
  have hd₀at : ∀ z, HasFDerivAt d₀ (fderiv ℝ d₀ z) z := fun z =>
    (hd₀.differentiable (by simp) z).hasFDerivAt
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  -- the boundary curve
  set c : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)) with hc
  have hcs : ContDiff ℝ ∞ c := (contMDiff_coe_sphere.comp (K.contMDiff 0)).contDiff
  have hcd : ∀ t, deriv c t ≠ 0 := fun t => Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    ((K.contMDiff 0).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero 0 t)
  have hex : ∀ t, ∃ z, ‖z‖ = 1 ∧ d₀ z = c t := by
    intro t
    have h : c t ∈ S ∩ sphere 0 1 := by
      rw [hSK]
      exact ⟨_, mem_iUnion.2 ⟨0, t, rfl⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := hd₀r.symm ▸ h.1
    exact ⟨z, (hd₀1 z hz).2 (e ▸ mem_sphere_zero_iff_norm.1 h.2), e⟩
  choose γ hγn hγc using hex
  have hγmem : ∀ t, γ t ∈ closedBall (0 : ℂ) 1 := fun t => mem_closedBall_zero_iff.2 (hγn t).le
  have hγp : Periodic γ (2 * π) := fun t => hd₀i (hγmem _) (hγmem t) (by
    rw [hγc, hγc]; simp only [c, K.periodic 0 t])
  have hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t e =>
    (K.injective (i := 0) (j := 0) (Subtype.ext (by
      show c s = c t
      rw [← hγc, ← hγc, e]))).2
  have hγs : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun t₀ => by
    set A := fderiv ℝ d₀ (γ t₀)
    obtain ⟨B, hB⟩ := SliceDisc.exists_complement (hd₀d _ (hγmem t₀))
    have hAB : Injective (A.coprod B) := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      exact Prod.ext (hB p.1 p.2 hp).1 (hB p.1 p.2 hp).2
    let e : (ℂ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (LinearEquiv.ofInjectiveOfFinrankEq (A.coprod B : _ →ₗ[ℝ] _) hAB
        (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
    let P : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
      (ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ)).comp (e.symm : _ →L[ℝ] _)
    have hPA : ∀ h, P (A h) = h := fun h => by
      have : e (h, 0) = A h := by
        show A h + B 0 = A h
        rw [map_zero, add_zero]
      simp [P, ← this]
    have hf : ContDiffAt ℝ ∞ (fun z => P (d₀ z)) (γ t₀) := (P.contDiff.comp hd₀).contDiffAt
    have hfd : HasFDerivAt (fun z => P (d₀ z))
        ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (γ t₀) :=
      (P.hasFDerivAt.comp _ (hd₀at _)).congr_fderiv (ContinuousLinearMap.ext hPA)
    have hl := (hf.hasStrictFDerivAt' hfd (by simp)).eventually_left_inverse
    have hsm : ContDiffAt ℝ ∞ (fun t => hf.localInverse hfd (by simp) (P (c t))) t₀ := by
      refine ContDiffAt.comp t₀ ?_ (P.contDiff.comp hcs).contDiffAt
      rw [← hγc]
      exact hf.to_localInverse hfd (by simp)
    refine hsm.congr_of_eventuallyEq ?_
    obtain ⟨N, hN, hN'⟩ := SliceDisc.exists_nhds_param hd₀.continuous.continuousOn hd₀i
      (hγmem t₀) hl
    filter_upwards [hcs.continuous.continuousAt.preimage_mem_nhds (hγc t₀ ▸ hN)] with t ht
    obtain ⟨z, ⟨hz, hzb⟩, e'⟩ := hN' (c t) ⟨⟨γ t, hγmem t, hγc t⟩, ht⟩
    have hzt : z = γ t := hd₀i hzb (hγmem t) (by rw [e', hγc])
    subst hzt
    rw [← hγc]
    exact hz.symm
  have hγd : ∀ t, deriv γ t ≠ 0 := fun t h => hcd t (by
    have := (hd₀at (γ t)).comp_hasDerivAt t (hγs.differentiable (by simp) t).hasDerivAt
    rw [show d₀ ∘ γ = c from funext hγc, h, map_zero] at this
    exact this.deriv)
  obtain ⟨h, hh, hhi, hhn, hhd, hhc, hhr⟩ :=
    Complex.exists_reparametrisation hγs hγn hγp hγi hγd
  have hhmem : ∀ z ∈ closedBall (0 : ℂ) 1, h z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, hhn]; exact mem_closedBall_zero_iff.1 hz
  have hdd : ∀ z, fderiv ℝ (fun z => d₀ (h z)) z = (fderiv ℝ d₀ (h z)).comp (fderiv ℝ h z) :=
    fun z => ((hd₀at (h z)).comp z (hh.differentiable (by simp) z).hasFDerivAt).fderiv
  refine ⟨fun z => d₀ (h z), hd₀.comp hh,
    fun z hz w hw e => hhi (hd₀i (hhmem z hz) (hhmem w hw) e),
    fun z hz => ?_, fun z hz => ?_, fun θ => ?_, ?_, fun z hz => ?_⟩
  · rw [hdd]
    exact (hd₀d _ (hhmem z hz)).comp (hhd z)
  · have hzm := hhmem z (mem_closedBall_zero_iff.2 hz.le)
    refine (hSb _ (hd₀S _ hzm)).lt_of_ne fun e => ?_
    rw [← hd₀1 _ hzm, hhn] at e
    exact hz.ne e
  · simp only [hhc, hγc, c]
  · rw [show (fun z => d₀ (h z)) = d₀ ∘ h from rfl, image_comp,
      (image_subset_iff.2 (show closedBall (0 : ℂ) 1 ⊆ h ⁻¹' closedBall 0 1 from hhmem)).antisymm
        fun w hw => ?_, hd₀r]
    obtain ⟨z, rfl⟩ := surjective_of_norm_eq hh hhn hhd w
    exact ⟨z, by rwa [mem_closedBall_zero_iff, ← hhn, ← mem_closedBall_zero_iff], rfl⟩
  rw [hdd]
  show 0 < ⟪d₀ (h z), fderiv ℝ d₀ (h z) (fderiv ℝ h z z)⟫_ℝ
  rw [hhr z hz]
  -- transversality at a point `w` of the circle
  have hw1 : ‖h z‖ = 1 := by rw [hhn, hz]
  generalize h z = w at hw1 ⊢
  have hw : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw1.le
  set x := d₀ w with hxd
  set A := fderiv ℝ d₀ w with hA
  have hx : x ∈ S := hd₀S w hw
  have hx1 : ‖x‖ = 1 := (hd₀1 w hw).1 hw1
  have hsq := (hd₀at w).norm_sq
  have hnn : 0 ≤ ⟪x, A w⟫_ℝ := by
    have hmax : IsLocalMaxOn (fun z => ‖d₀ z‖ ^ 2) (closedBall 0 1) w :=
      eventually_nhdsWithin_of_forall fun y hy => by
        simp only [← hxd, hx1, one_pow]
        exact pow_le_one₀ (norm_nonneg _) (hSb _ (hd₀S y hy))
    have h := hmax.hasFDerivWithinAt_nonpos hsq.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset
        ((convex_closedBall (0 : ℂ) 1).segment_subset hw (mem_closedBall_self zero_le_one)))
    simpa [← hxd, ← hA] using h
  have htan : ⟪x, A (w * Complex.I)⟫_ℝ = 0 := by
    have hl : HasDerivAt (fun s : ℝ => w * Complex.exp ((s : ℂ) * Complex.I)) (w * Complex.I) 0
        := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul w)
    have h1 := hsq.comp_hasDerivAt_of_eq 0 hl (by simp)
    have h2 : ((fun z => ‖d₀ z‖ ^ 2) ∘ fun s : ℝ => w * Complex.exp ((s : ℂ) * Complex.I)) =
        fun _ => (1 : ℝ) := funext fun s => by
      have hn : ‖w * Complex.exp ((s : ℂ) * Complex.I)‖ = 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hw1, one_mul]
      rw [comp_apply, (hd₀1 _ (mem_closedBall_zero_iff.2 hn.le)).1 hn, one_pow]
    rw [h2] at h1
    simpa [← hxd, ← hA] using h1.unique (hasDerivAt_const 0 1)
  refine hnn.lt_of_ne fun h0 => ?_
  have hA0 : ∀ v, ⟪x, A v⟫_ℝ = 0 := by
    intro v
    have hwne : w ≠ 0 := fun h => by simp [h] at hw1
    have e : v = (v / w).re • w + (v / w).im • (w * Complex.I) := by
      rw [Complex.real_smul, Complex.real_smul]
      calc v = (v / w) * w := (div_mul_cancel₀ v hwne).symm
        _ = (((v / w).re : ℂ) + (v / w).im * Complex.I) * w := by rw [Complex.re_add_im]
        _ = _ := by ring
    rw [e, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ← h0, htan]
    ring
  set ψ := Φc x hx
  have hxs : x ∈ ψ.source := hmem x hx
  have hy0 : ψ x 0 = 0 := (apply_zero_eq_iff (hball x hx) hxs).2 hx1
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
    (((hsm x hx).contDiffAt (ψ.open_source.mem_nhds hxs)).differentiableAt (by simp)).hasFDerivAt
  have hσd : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (ψ x)) (ψ x) :=
    (((hsm' x hx).contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hxs))).differentiableAt
      (by simp)).hasFDerivAt
  have hid : ∀ v, fderiv ℝ ψ.symm (ψ x) (fderiv ℝ ψ x v) = v := by
    intro v
    have h : HasFDerivAt (ψ.symm ∘ ψ) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [ψ.open_source.mem_nhds hxs] with y hy using ψ.left_inv hy)
    exact congrArg (fun M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => M v)
      ((hσd.comp x hψd).unique h)
  set Q : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := (fderiv ℝ ψ x).comp A with hQdef
  have hQ : HasFDerivAt (fun z => ψ (d₀ z)) Q w := HasFDerivAt.comp w hψd (hd₀at w)
  have hQ23 : ∀ i : Fin 4, (i = 2 ∨ i = 3) → ∀ v, Q v i = 0 := by
    intro i hi v
    have h1 : HasFDerivWithinAt (fun z => ψ (d₀ z) i)
        ((EuclideanSpace.proj i).comp Q) (closedBall 0 1) w :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp w
          hQ).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun z => ψ (d₀ z) i) (0 : ℂ →L[ℝ] ℝ) (closedBall 0 1) w := by
      refine (hasFDerivWithinAt_const 0 w _).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hd₀.continuous.continuousAt.preimage_mem_nhds
            (ψ.open_source.mem_nhds hxs))] with y hy hys
        have : ψ (d₀ y) ∈ ψ '' (ψ.source ∩ S) := ⟨_, ⟨hys, hd₀S y hy⟩, rfl⟩
        rw [hplane x hx] at this
        rcases hi with rfl | rfl
        exacts [this.2.2.1, this.2.2.2]
      · have : ψ x ∈ ψ '' (ψ.source ∩ S) := ⟨_, ⟨hxs, hx⟩, rfl⟩
        rw [hplane x hx] at this
        rcases hi with rfl | rfl
        exacts [this.2.2.1, this.2.2.2]
    exact congrArg (fun M : ℂ →L[ℝ] ℝ => M v)
      ((uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) (by simp [interior_closedBall])
        w hw).eq h1 h2)
  -- the differential of the chart makes the disc span the plane, so the normal is tangent
  have hQi : Injective (flatPlaneProj.comp Q) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : Q v = 0 := by
      rw [← (flatPlaneIncl_flatPlaneProj_eq_iff (Q v)).2
        ⟨hQ23 2 (.inl rfl) v, hQ23 3 (.inr rfl) v⟩]
      show flatPlaneIncl ((flatPlaneProj.comp Q) v) = 0
      rw [hv, map_zero]
    apply hd₀d w hw
    rw [map_zero]
    show A v = 0
    rw [← hid (A v)]
    show fderiv ℝ ψ.symm (ψ x) (Q v) = 0
    rw [hv', map_zero]
  obtain ⟨v₀, hv₀⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex])).1
      (show Injective ((flatPlaneProj.comp Q : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) from hQi) (EuclideanSpace.single 0 1)
  have hedge : ∀ u : EuclideanSpace ℝ (Fin 4), u 0 = 0 →
      ⟪x, fderiv ℝ ψ.symm (ψ x) u⟫_ℝ = 0 := by
    intro u hu
    have hl : HasDerivAt (fun s : ℝ => ψ x + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (ψ x)
    have h1 := hσd.norm_sq.comp_hasDerivAt_of_eq 0 hl (by simp)
    have h2 : ((fun y => ‖ψ.symm y‖ ^ 2) ∘ fun s : ℝ => ψ x + s • u) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      have hc : ContinuousAt (fun s : ℝ => ψ x + s • u) 0 := by fun_prop
      filter_upwards [hc.preimage_mem_nhds
        (by simpa using ψ.open_target.mem_nhds (ψ.map_source hxs))] with s hs
      rw [comp_apply, (apply_zero_eq_iff (hball x hx) (ψ.map_target hs)).1 (by
        rw [ψ.right_inv hs]; simp [hy0, hu]), one_pow]
    have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq h2)
    simpa [ψ.left_inv hxs] using h3
  have hall : ∀ u : EuclideanSpace ℝ (Fin 4), ⟪x, fderiv ℝ ψ.symm (ψ x) u⟫_ℝ = 0 := by
    intro u
    have h1 : Q v₀ 0 = 1 := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) hv₀
      simpa [flatPlaneProj_apply_zero] using this
    have e : u = (u - u 0 • Q v₀) + u 0 • Q v₀ := by abel
    rw [e, map_add, map_smul, inner_add_right, hedge _ (by simp [h1]), real_inner_smul_right,
      show fderiv ℝ ψ.symm (ψ x) (Q v₀) = A v₀ from hid _, hA0]
    ring
  have := hall (fderiv ℝ ψ x x)
  rw [hid, real_inner_self_eq_norm_sq, hx1] at this
  norm_num at this

end Knot.IsSlice
