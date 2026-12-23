/-
Quotient maps of space-time along a seam as charts of bifolds.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Fold
import Canon.Lemmas.FurtherProofs.FoamMaps.LocalCharts
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# Charts along a seam

In coordinates in which a seam is a line and the half-planes are those over three moving directions
the quotient of space-time by the even sign changes of three axes is a chart of a bifold, in normal
coordinates.

## Main definition

* `FoamBifolds.IsDirections`: three different directions which move smoothly.

## Main results

* `FoamBifolds.IsNormalFrame.exists_isDirections`: the directions of a frame may be good at all
  times.
* `FoamBifolds.IsSeamFrame.exists_isBifoldChart`: the quotient map is a chart.
* `FoamBifolds.IsDirections.isConicalAt`: it is in normal coordinates.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open GaugeAnalysis GaugeAnalysis.WebAtlas GaugeAnalysis.WebProductCylinder
open FurtherProofs.FoamMaps StatementNotions.ConicalBifold

noncomputable section

namespace FoamBifolds

/-- Three different directions which change smoothly with the time. -/
structure IsDirections (m : ℝ → Fin 3 → Space) : Prop where
  contDiff : ContDiff ℝ ∞ m
  norm_eq (s : ℝ) (i : Fin 3) : ‖m s i‖ = 1
  ne (s : ℝ) (i j : Fin 3) : i ≠ j → m s i ≠ m s j

variable {m : ℝ → Fin 3 → Space}

/-- Families of maps which are continuous off the origin and carry small vectors to small ones are
continuous. -/
private theorem continuous_of_norm {f : ℝ → Space → Space} {k : ℕ} (hk : k ≠ 0)
    (hn : ∀ s x, ‖f s x‖ = ‖x‖ ^ k)
    (hf : ∀ s x, x ≠ 0 → ContinuousAt (fun q : SpaceTime => f q.1 q.2) (s, x)) :
    Continuous fun q : SpaceTime => f q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  by_cases hx : x = 0
  · subst hx
    have h0 : f s 0 = 0 := norm_eq_zero.1 (by rw [hn, norm_zero, zero_pow hk])
    have h1 : Continuous fun q : SpaceTime => ‖q.2‖ ^ k := by fun_prop
    have h2 := h1.tendsto (s, 0)
    rw [norm_zero, zero_pow hk] at h2
    show Tendsto _ _ (𝓝 (f s 0))
    rw [h0]
    exact squeeze_zero_norm (fun q => (hn q.1 q.2).le) h2
  · exact hf s x hx

namespace IsDirections

variable (hm : IsDirections m)
include hm

/-- The quotient map is smooth off the seam. -/
theorem contDiffAt_seamChart {q : SpaceTime} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (seamChart id m) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : SpaceTime => (m q.1, q.2)) q :=
    (hm.contDiff.contDiffAt.comp q contDiffAt_fst).prodMk contDiffAt_snd
  exact contDiffAt_fst.prodMk
    (ContDiffAt.comp (f := fun q : SpaceTime => (m q.1, q.2)) q
      (contDiffAt_fold (hm.norm_eq q.1) (hm.ne q.1) hq) h1)

theorem continuous_seamChart : Continuous (seamChart id m) :=
  continuous_fst.prodMk (continuous_of_norm (f := fun s => fold (m s)) two_ne_zero
    (fun s => norm_fold (hm.norm_eq s) (hm.ne s)) fun s x hx =>
      (hm.contDiffAt_seamChart (q := (s, x)) hx).snd.continuousAt)

theorem isOpenMap_seamChart : IsOpenMap (seamChart id m) := by
  obtain ⟨R, hR⟩ := exists_inverse_radial_rayMap
  have h1 (s : ℝ) := hR (m s) (hm.norm_eq s) (hm.ne s)
  have h2 (q : SpaceTime) : ContDiffAt ℝ ∞ (fun q : SpaceTime => (m q.1, q.2)) q :=
    (hm.contDiff.contDiffAt.comp q contDiffAt_fst).prodMk contDiffAt_snd
  let Θ : SpaceTime ≃ₜ SpaceTime :=
    { toFun q := (q.1, radial (rayMap (m q.1)) q.2)
      invFun q := (q.1, R (m q.1) q.2)
      left_inv q := Prod.ext rfl (h1 q.1 q.2).1
      right_inv q := Prod.ext rfl (h1 q.1 q.2).2.1
      continuous_toFun := continuous_fst.prodMk (continuous_of_norm
        (f := fun s => radial (rayMap (m s))) one_ne_zero
        (fun s x => by rw [norm_radial fun _ => future_rayMap (hm.norm_eq s) (hm.ne s), pow_one])
        fun s x hx => (ContDiffAt.comp (f := fun q : SpaceTime => (m q.1, q.2)) (s, x)
          (contDiffAt_radial_rayMap (hm.norm_eq s) (hm.ne s) hx) (h2 _)).continuousAt)
      continuous_invFun := continuous_fst.prodMk (continuous_of_norm
        (f := fun s => R (m s)) one_ne_zero (fun s x => by rw [(h1 s x).2.2.1, pow_one])
        fun s x hx => (ContDiffAt.comp (f := fun q : SpaceTime => (m q.1, q.2)) (s, x)
          ((h1 s x).2.2.2.2 hx) (h2 _)).continuousAt) }
  exact Θ.isOpenMap.comp (IsOpenMap.id.prodMap isOpenMap_corner)

/-- Vectors of space are moved as by the quotient map at this time. -/
private theorem fderiv_seamChart {q : SpaceTime} (hq : q.2 ≠ 0) :
    DifferentiableAt ℝ (fold (m q.1)) q.2 ∧
      ∀ w, fderiv ℝ (seamChart id m) q (0, w) = (0, fderiv ℝ (fold (m q.1)) q.2 w) := by
  have h1 := (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have h2 := ((hm.contDiffAt_seamChart hq).differentiableAt (by simp)).hasFDerivAt.comp q.2 h1
  have h3 : DifferentiableAt ℝ (fold (m q.1)) q.2 := h2.snd.differentiableAt
  have h4 := h2.unique ((hasFDerivAt_const q.1 q.2).prodMk h3.hasFDerivAt)
  exact ⟨h3, fun w => by simpa using DFunLike.congr_fun h4 w⟩

/-- The quotient map is a local diffeomorphism at the free points. -/
theorem isLocalDiffeomorphAt_seamChart {q : SpaceTime}
    (hq : IsFree (Finset.univ : Finset (Fin 3)) q.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ (seamChart id m) q := by
  have h0 : q.2 ≠ 0 := fun h => (corner_mem_recoveryDomain hq).1 (by rw [h, corner_zero])
  have h1 := hm.contDiffAt_seamChart h0
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [continuous_snd.continuousAt.eventually_ne h0] with y hy
    exact (hm.contDiffAt_seamChart hy).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    have h2 : Function.Injective (fderiv ℝ (seamChart id m) q) := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨a, w⟩ h => ?_
      have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).unique
        (h1.differentiableAt (by simp)).hasFDerivAt.fst)
      have h4 : a = 0 := (DFunLike.congr_fun h3 (a, w)).trans (congrArg Prod.fst h)
      subst h4
      rw [(hm.fderiv_seamChart h0).2] at h
      have h5 := isLocalDiffeomorphAt_fold (hm.norm_eq q.1) (hm.ne q.1) hq
      exact Prod.ext rfl ((h5.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1
        ((DFunLike.congr_fun mfderiv_eq_fderiv w).trans (congrArg Prod.snd h)))
    exact ⟨h2, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (seamChart id m) q).toLinearMap)).1 h2⟩

/-- **The quotient map is a square across the three axes.** -/
theorem isSquareAcross : IsSquareAcross ((Finset.univ : Finset (Fin 3)).map (Fin.succEmb 3))
    (timeEquiv ∘ seamChart id m ∘ timeEquiv.symm) := by
  have h0 (z : Coord 4) : (timeEquiv ∘ seamChart id m ∘ timeEquiv.symm) z =
      overTime (fold (m (z 0))) z := rfl
  have h1 (s : ℝ) : IsSquareAcross _ (overTime (fold (m s))) :=
    isSquareAcross_overTime (isSquareAcross_radial_corner (lorentz_rayMap (hm.norm_eq s) (hm.ne s))
      fun _ => future_rayMap (hm.norm_eq s) (hm.ne s))
  refine ⟨fun z => (h1 (z 0)).1 z, fun r hr z => ?_, fun z => (h1 (z 0)).2.2.1 z,
    fun h => absurd h (by simp), fun h z hz => ?_⟩
  · rw [h0, h0, ← (h1 (z 0)).2.1 r hr z]
    simp
  · obtain ⟨hd, c, hc⟩ := (h1 (z 0)).2.2.2.2 h z hz
    have h2 : spaceProj z ≠ 0 := fun h2 => hz (coord_ext fun k => by
      cases k using Fin.cases with
      | zero => simp
      | succ k => simp [← spaceProj_apply, h2])
    have h3 := ((hm.contDiffAt_seamChart (q := timeEquiv.symm z) h2).differentiableAt
      (by simp)).hasFDerivAt
    have h4 := timeEquiv.hasFDerivAt.comp z (h3.comp z timeEquiv.symm.hasFDerivAt)
    refine ⟨h4.differentiableAt, c, fun w hw hzw => ?_⟩
    have h5 : w 0 = 0 := by simpa using congrArg (fun v : Coord 4 => v 0) hw
    obtain ⟨h6, h7⟩ := hm.fderiv_seamChart (q := (z 0, spaceProj z)) h2
    rw [← hc w hw hzw, h4.fderiv, fderiv_overTime h6, h5]
    have h8 : timeEquiv.symm w = (0, spaceProj w) := by rw [timeEquiv_symm_apply, h5]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, h8, timeEquiv_symm_apply, h7,
      timeEquiv_apply]

end IsDirections

variable {S Z : Set SpaceTime} {E : SpaceTime → SpaceTime}
  {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ : SpaceTime → SpaceTime}

/-- The directions of a frame may be good at all times. -/
theorem IsNormalFrame.exists_isDirections (h : IsNormalFrame S Z E G ψ m) :
    ∃ m', IsDirections m' ∧ IsNormalFrame S Z E G ψ m' := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h.directions
  let χ : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have h1 (s : ℝ) : χ s * s ∈ Metric.ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, norm_mul, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖s‖ (ε / 2) with hs | hs
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt (hs.trans (half_lt_self hε))
    · rwa [χ.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul]
  have h2 : (fun s => m (χ s * s)) =ᶠ[𝓝 0] m := by
    filter_upwards [χ.eventuallyEq_one] with s hs
    rw [hs, Pi.one_apply, one_mul]
  have h3 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  refine ⟨fun s => m (χ s * s), ⟨contDiff_iff_contDiffAt.2 fun s =>
    ContDiffAt.comp (f := fun s => χ s * s) s (hb _ (h1 s)).1 (χ.contDiffAt.mul contDiffAt_id),
    fun s => (hb _ (h1 s)).2.1, fun s => (hb _ (h1 s)).2.2⟩,
    ⟨h.isLocalDiffeomorphAt, ?_, ?_⟩, h.radial, h.inner⟩
  · filter_upwards [h.directions, h2.eventuallyEq_nhds] with s h4 h5
    exact ⟨h4.1.congr_of_eventuallyEq h5, h5.eq_of_nhds.symm ▸ h4.2⟩
  · filter_upwards [h.mem_iff, h3.eventually h2] with q h4 h5
    rwa [h5]

/-- **The quotient map is a chart** of a bifold. -/
theorem IsSeamFrame.exists_isBifoldChart (h : IsSeamFrame S Z ψ m) (hm : IsDirections m) :
    ∃ D, 0 ∈ D ∧ IsBifoldChart 𝓘(ℝ, SpaceTime) S
      ((Finset.univ : Finset (Fin 3)).map (Fin.succEmb 3)) D (seamChart ψ m ∘ timeEquiv.symm) := by
  obtain ⟨Φ, h0, hΦ⟩ := h.isLocalDiffeomorphAt
  obtain ⟨V, hV, hVo, h0V⟩ := mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds h0) h.mem_iff)
  have hi : InjOn ψ V := fun x hx y hy e => Φ.injOn (hV hx).1 (hV hy).1 (by
    rwa [← hΦ (hV hx).1, ← hΦ (hV hy).1])
  have h1 (x y : Coord 4) : seamChart id m (timeEquiv.symm x) = seamChart id m (timeEquiv.symm y) ↔
      ∃ s ∈ signGroup ((Finset.univ : Finset (Fin 3)).map (Fin.succEmb 3)), y = signAct s x := by
    show (x 0, fold (m (x 0)) (spaceProj x)) = (y 0, fold (m (y 0)) (spaceProj y)) ↔ _
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨e, e'⟩
      rw [← e, fold_eq_iff (hm.norm_eq _) (hm.ne _)] at e'
      obtain ⟨s, hs, e'⟩ := e'
      exact ⟨Fin.cons 1 s, mem_signGroup_map.2 ⟨rfl, by simpa using hs⟩,
        (signAct_eq_iff (s := (Fin.cons 1 s : Fin 4 → ℤˣ)) rfl).2 ⟨e.symm, by simpa using e'⟩⟩
    · rintro ⟨s, hs, e⟩
      obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
      obtain ⟨e, e'⟩ := (signAct_eq_iff h0).1 e
      rw [e, fold_eq_iff (hm.norm_eq _) (hm.ne _)]
      exact ⟨rfl, _, hs', e'⟩
  have h2 (x : Coord 4) (hx : seamChart id m (timeEquiv.symm x) ∈ V)
      (hf : IsFree ((Finset.univ : Finset (Fin 3)).map (Fin.succEmb 3)) x) :
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, SpaceTime) ∞ (seamChart ψ m ∘ timeEquiv.symm) x :=
    ((timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph x).comp (g := seamChart id m) _ _
      (hm.isLocalDiffeomorphAt_seamChart (isFree_map.1 hf))).comp (g := ψ) _ _ ⟨Φ, (hV hx).1, hΦ⟩
  refine ⟨timeEquiv.symm ⁻¹' (seamChart id m ⁻¹' V), ?_, ?_, ?_, fun s hs x hx => ?_, ?_,
    fun U hU hUD => ?_, fun x hx y hy => (hi.eq_iff hx hy).trans (h1 x y), fun x hx => ?_,
    fun x hx hf => (h2 x hx hf).contMDiffAt, fun x hx hf => ?_⟩
  · rw [mem_preimage, mem_preimage, map_zero, seamChart_zero]
    exact h0V
  · simp
  · exact (hVo.preimage hm.continuous_seamChart).preimage timeEquiv.symm.continuous
  · exact (congrArg (· ∈ V) ((h1 x _).2 ⟨s, hs, rfl⟩)).mp hx
  · exact ((Φ.contMDiffOn_toFun.continuousOn.congr hΦ).mono fun x hx => (hV hx).1).comp
      (hm.continuous_seamChart.comp timeEquiv.symm.continuous).continuousOn fun x hx => hx
  · have h3 : seamChart ψ m ∘ timeEquiv.symm '' U =
        Φ '' (seamChart id m '' (timeEquiv.symm '' U)) := by
      rw [image_image, image_image]
      exact image_congr fun x hx => hΦ (hV (hUD hx)).1
    rw [h3]
    refine Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hm.isOpenMap_seamChart _
      (timeEquiv.symm.toHomeomorph.isOpenMap U hU)) ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hV (hUD hx)).1
  · exact (hV hx).2.1.trans ((fold_mem_rays_iff (hm.norm_eq _) (hm.ne _) _).trans
      isFree_map.not.symm)
  · rw [← (h2 x hx hf).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((h2 x hx hf).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- **The quotient map is in normal coordinates.** -/
theorem IsDirections.isConicalAt (hm : IsDirections m)
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0)
    {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S} {i : A.Index} (hi : 0 ∈ A.domain i)
    (ha : A.axes i = (Finset.univ : Finset (Fin 3)).map (Fin.succEmb 3))
    (hc : A.chart i = seamChart ψ m ∘ timeEquiv.symm) : A.IsConicalAt (ψ 0) := by
  have h0 : timeEquiv.symm (0 : Coord 4) = 0 := map_zero _
  refine ⟨i, id, ψ ∘ timeEquiv.symm, timeEquiv ∘ seamChart id m ∘ timeEquiv.symm, hi, ?_,
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph 0, ?_, ?_, .of_forall fun v => ?_⟩
  · rw [hc, id, Function.comp_apply, h0, seamChart_zero]
  · exact (timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph 0).comp (g := ψ) _ _ (h0 ▸ hψ)
  · rw [ha]
    convert hm.isSquareAcross using 1
    ext k
    simp
  · rw [hc]
    simp [seamChart]

end FoamBifolds
