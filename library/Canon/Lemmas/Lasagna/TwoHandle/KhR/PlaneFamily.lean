/-
Embedded balls which meet a plane flatly are standard up to isotopy keeping the plane.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.PlaneBlock
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The disc theorem relative to a plane

An embedding `g` of a neighbourhood of the closed unit ball into the chart which pulls the plane
back to the plane and preserves orientation is carried to `y ↦ r • y`, `r` small, by a supported
family which keeps the plane, after the half turn `σ` if necessary: the ball is shrunk along its
radii, straightened to the differential at the centre, turned and moved to the origin.

## Main results

* `Lasagna.CapChart.exists_supported_of_family`: isotopy extension for a family of such balls.
* `Lasagna.CapChart.exists_normalised`: the disc theorem relative to the plane.
-/

open scoped ContDiff Topology ComplexConjugate Manifold
open Metric Set Function Filter

noncomputable section

namespace Lasagna.CapChart

/-- The half turn in the coordinates `x₀` and `x₃`. -/
def halfTurn : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
    if i = 0 ∨ i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem halfTurn_apply (y : E4) : halfTurn y = !₂[-y 0, y 1, y 2, -y 3] := by
  ext i
  fin_cases i <;> simp [halfTurn, LinearIsometryEquiv.piLpCongrRight]

theorem tangential_halfTurn (y : E4) : tangential (halfTurn y) = -conj (tangential y) := by
  simp [halfTurn_apply, tangential_apply, Complex.ext_iff]

theorem transverse_halfTurn (y : E4) : transverse (halfTurn y) = conj (transverse y) := by
  simp [halfTurn_apply, transverse_apply, Complex.ext_iff]

theorem halfTurn_mem_plane {y : E4} : halfTurn y ∈ planeSubmodule ↔ y ∈ planeSubmodule := by
  simp [mem_planeSubmodule, halfTurn_apply]

theorem ofPlane_halfTurn (y : E4) : ofPlane (halfTurn y) = halfTurn (ofPlane y) := by
  have hc : halfTurn centre = centre := by
    ext i; fin_cases i <;> simp [halfTurn_apply, centre]
  have ho : halfTurn origin = origin := by
    ext i; fin_cases i <;> simp [halfTurn_apply, origin]
  have hr : ∀ v, reflect (halfTurn v) = halfTurn (reflect v) := fun v => by
    ext i; fin_cases i <;> simp [halfTurn_apply, reflect]
  have hi : ∀ v, invert (halfTurn v) = halfTurn (invert v) := fun v => by
    simp [invert, map_smul]
  rw [ofPlane, ofPlane, map_add, hc, ← hi, ← hr, map_sub, ho]

theorem halfTurn_mem_chartBall {y : E4} (hy : y ∈ chartBall) : halfTurn y ∈ chartBall := by
  refine ⟨fun h => hy.1 (halfTurn.injective ?_), by rw [ofPlane_halfTurn, halfTurn.norm_map]; exact hy.2⟩
  rw [h]
  ext i; fin_cases i <;> simp [halfTurn_apply, origin]

/-- A family of embedded balls which pull the plane back to the plane is induced by a supported
family which keeps the plane. -/
theorem exists_supported_of_family {W : Set E4} (hW : IsOpen W) (hKW : closedBall 0 1 ⊆ W)
    {G : ℝ → E4 → E4} (hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ W))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (G s) (closedBall 0 1))
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : E4) 1, Bijective (fderiv ℝ (G s) y))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (G s) (closedBall 0 1) chartBall)
    (hkeep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, G s y ∈ planeSubmodule ↔ y ∈ planeSubmodule) :
    ∃ Θ, Manifold.IsSupportedFamily chartBall Θ ∧
      (∀ t x, Θ t x ∈ planeSubmodule ↔ x ∈ planeSubmodule) ∧
      ∀ y ∈ closedBall (0 : E4) 1, Θ 1 (G 0 y) = G 1 y := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hG0 : ContDiffOn ℝ ∞ (G 0) W :=
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => ⟨mem_univ _, hy⟩
  have hloc : ∀ y ∈ closedBall (0 : E4) 1, IsLocalDiffeomorphAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (G 0) y :=
    fun y hy => by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_ (by rw [mfderiv_eq_fderiv]; exact hder 0 h0 y hy)
      filter_upwards [hW.mem_nhds (hKW hy)] with z hz using
        (hG0.contDiffAt (hW.mem_nhds hz)).contMDiffAt
  obtain ⟨T, hT, hTinj⟩ := (hinj 0 h0).exists_mem_nhdsSet (isCompact_closedBall _ _)
    (fun y hy => (hG0.contDiffAt (hW.mem_nhds (hKW hy))).continuousAt) fun y hy => by
      obtain ⟨Φ, hyΦ, hΦ⟩ := hloc y hy
      exact ⟨Φ.source, Φ.open_source.mem_nhds hyΦ,
        fun a ha b hb e => Φ.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  let W₁ : Set E4 := {y | IsLocalDiffeomorphAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (G 0) y}
  have hW₁ : IsOpen W₁ := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨Φ, hyΦ, hΦ⟩ := hy
    exact mem_of_superset (Φ.open_source.mem_nhds hyΦ) fun z hz => ⟨Φ, hz, hΦ⟩
  let W₀ : Set E4 := interior T ∩ W₁ ∩ W
  have hW₀ : IsOpen W₀ := (isOpen_interior.inter hW₁).inter hW
  have hKW₀ : closedBall (0 : E4) 1 ⊆ W₀ := fun y hy =>
    ⟨⟨subset_interior_iff_mem_nhdsSet.2 hT hy, hloc y hy⟩, hKW hy⟩
  have hinj₀ : InjOn (G 0) W₀ := hTinj.mono fun y hy => interior_subset hy.1.1
  let U : Set E4 := G 0 '' W₀
  have hU : IsOpen U := Manifold.isOpen_image_of_isLocalDiffeomorphAt hW₀ fun z hz => hz.1.2
  let inv : E4 → E4 := invFunOn (G 0) W₀
  have hinvl : ∀ y ∈ W₀, inv (G 0 y) = y := fun y hy => hinj₀.leftInvOn_invFunOn hy
  have hinvW : MapsTo inv U W := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hinvl y hy]
    exact hy.2
  have hinv : ContDiffOn ℝ ∞ inv U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (contMDiffAt_iff_contDiffAt.1 (Manifold.isLocalDiffeomorphAt_invFunOn hW₀ hinj₀ hy
      hy.1.2).contMDiffAt).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ (uncurry fun s x => G s (inv x)) (univ ×ˢ U) :=
    hG.comp (contDiff_fst.contDiffOn.prodMk (hinv.comp contDiff_snd.contDiffOn fun p hp => hp.2))
      fun p hp => ⟨mem_univ _, hinvW hp.2⟩
  have hK : IsCompact (G 0 '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn
    (hG0.continuousOn.mono hKW)
  have hinj' : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => G s (inv x)) (G 0 '' closedBall 0 1) := by
    intro s hs
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    simp only [hinvl y (hKW₀ hy), hinvl z (hKW₀ hz)] at h
    rw [hinj s hs hy hz h]
  have hder' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ G 0 '' closedBall 0 1,
      Bijective (fderiv ℝ (fun z => G s (inv z)) x) := by
    intro s hs
    rintro _ ⟨y, hy, rfl⟩
    have hd1 : DifferentiableAt ℝ inv (G 0 y) :=
      (hinv.contDiffAt (hU.mem_nhds (mem_image_of_mem _ (hKW₀ hy)))).differentiableAt (by simp)
    have hd0 : DifferentiableAt ℝ (G 0) y :=
      (hG0.contDiffAt (hW.mem_nhds (hKW hy))).differentiableAt (by simp)
    have hdG : DifferentiableAt ℝ (G s) (inv (G 0 y)) := by
      rw [hinvl y (hKW₀ hy)]
      exact ((hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun y hy => ⟨mem_univ s, hy⟩).contDiffAt (hW.mem_nhds (hKW hy))).differentiableAt
          (by simp)
    have e1 : fderiv ℝ (fun x => G s (inv x)) (G 0 y) =
        (fderiv ℝ (G s) y).comp (fderiv ℝ inv (G 0 y)) := by
      rw [show (fun x => G s (inv x)) = G s ∘ inv from rfl, fderiv_comp _ hdG hd1,
        hinvl y (hKW₀ hy)]
    have e2 : (fderiv ℝ inv (G 0 y)).comp (fderiv ℝ (G 0) y) = ContinuousLinearMap.id ℝ E4 := by
      rw [← fderiv_comp _ hd1 hd0]
      have : inv ∘ G 0 =ᶠ[𝓝 y] id := by
        filter_upwards [hW₀.mem_nhds (hKW₀ hy)] with z hz using hinvl z hz
      rw [this.fderiv_eq, fderiv_id]
    rw [e1]
    refine (hder s hs y hy).comp ⟨fun a b hab => ?_, fun v => ⟨fderiv ℝ (G 0) y v,
      congrArg (fun D : E4 →L[ℝ] E4 => D v) e2⟩⟩
    obtain ⟨a', rfl⟩ := (hder 0 h0 y hy).2 a
    obtain ⟨b', rfl⟩ := (hder 0 h0 y hy).2 b
    have ea := congrArg (fun D : E4 →L[ℝ] E4 => D a') e2
    have eb := congrArg (fun D : E4 →L[ℝ] E4 => D b') e2
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply] at ea eb
    exact congrArg _ (ea.symm.trans (hab.trans eb))
  obtain ⟨Θ, τ, hΘ, -, hkeepΘ, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_keeping hK hU (image_mono hKW₀) hf
      (h0 := by rintro _ ⟨y, hy, rfl⟩; simp only [hinvl y hy]) isOpen_chartBall isOpen_empty
      (fun s y hy => hy.1.elim) hinj' hder'
      (fun s hs => by
        rintro _ ⟨y, hy, rfl⟩
        exact Or.inl (by simpa only [hinvl y (hKW₀ hy)] using hmaps s hs hy))
  refine ⟨Θ, hΘ, hkeepΘ planeSubmodule fun s hs x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [hinvl y hy, hkeep s hs y hy.2, hkeep 0 h0 y hy.2]
  · rw [hag.self_of_nhdsSet _ (mem_image_of_mem _ hy) 1, hτ1, hinvl y (hKW₀ hy)]

/-- The coefficients of the differential at the centre of a ball which pulls back the plane. -/
theorem fderiv_mem_plane {g : E4 → E4} {U : Set E4} (hU : IsOpen U) (h0 : (0 : E4) ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (hkeep : ∀ y ∈ U, g y ∈ planeSubmodule ↔ y ∈ planeSubmodule)
    {y : E4} (hy : y ∈ planeSubmodule) : fderiv ℝ g 0 y ∈ planeSubmodule := by
  rw [mem_planeSubmodule_iff]
  have hd : HasFDerivAt g (fderiv ℝ g 0) (0 : E4) :=
    ((hg.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
  have h1 : HasDerivAt (fun t : ℝ => transverse (g (t • y))) (transverse (fderiv ℝ g 0 y)) 0 :=
    (transverse.hasFDerivAt.comp_hasDerivAt 0
      ((hd.congr_fderiv rfl).comp_hasDerivAt_of_eq 0 hl (by simp)))
  have h2 : (fun t : ℝ => transverse (g (t • y))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    have : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const y
    filter_upwards [this.eventually (hU.mem_nhds h0)] with t ht
    exact mem_planeSubmodule_iff.1 ((hkeep _ ht).2 (planeSubmodule.smul_mem t hy))
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq h2)

/-- The disc theorem relative to the plane, for balls whose differential at the centre is in the
component of the identity. -/
theorem exists_normalised_of_coefficients {g : E4 → E4} {ρ : ℝ} (hρ : 1 < ρ)
    (hg : ContDiffOn ℝ ∞ g (ball 0 ρ)) (hinj : InjOn g (closedBall 0 1))
    (hder : ∀ y ∈ closedBall (0 : E4) 1, Bijective (fderiv ℝ g y))
    (hmaps : MapsTo g (closedBall 0 1) chartBall)
    (hkeep : ∀ y ∈ ball (0 : E4) ρ, g y ∈ planeSubmodule ↔ y ∈ planeSubmodule)
    {α β γ δ : ℂ} {B : E4 →L[ℝ] ℂ}
    (hco : ∀ y, tangential (fderiv ℝ g 0 y) = α * tangential y + β * conj (tangential y) + B y ∧
      transverse (fderiv ℝ g 0 y) = γ * transverse y + δ * conj (transverse y) ∧
      (transverse y = 0 → B y = 0))
    (h1 : ‖β‖ < ‖α‖) (h2 : ‖δ‖ < ‖γ‖) :
    ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀, ∃ Θ, Manifold.IsSupportedFamily chartBall Θ ∧
      (∀ t x, Θ t x ∈ planeSubmodule ↔ x ∈ planeSubmodule) ∧
      ∀ y ∈ closedBall (0 : E4) 1, Θ 1 (g y) = r • y := by
  obtain ⟨P, hP, hPc, hP0, hP1, hPb, hPk⟩ := exists_path hco h1 h2
  set L := fderiv ℝ g 0 with hLdef
  have h0ρ : (0 : E4) ∈ ball (0 : E4) ρ := mem_ball_self (by linarith)
  have hKρ : closedBall (0 : E4) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have hgp : g 0 ∈ planeSubmodule := (hkeep 0 h0ρ).2 planeSubmodule.zero_mem
  -- bounds at the centre
  have hLb : Bijective L := hder 0 (mem_closedBall_self zero_le_one)
  let e : E4 ≃L[ℝ] E4 := (LinearEquiv.ofBijective (L : E4 →ₗ[ℝ] E4) hLb).toContinuousLinearEquiv
  let K : ℝ := ‖(e.symm : E4 →L[ℝ] E4)‖ + 1
  have hK : 0 < K := by positivity
  have hLK : ∀ v, ‖v‖ ≤ K * ‖L v‖ := fun v => by
    have h := (e.symm : E4 →L[ℝ] E4).le_opNorm (L v)
    rw [show (e.symm : E4 →L[ℝ] E4) (L v) = v from e.symm_apply_apply v] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  let c : ℝ := min (1 / (2 * K)) ((‖γ‖ - ‖δ‖) / 2)
  have hc : 0 < c := lt_min (by positivity) (by linarith)
  obtain ⟨δ₀, hδ₀, hδ⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (f := fun t : ℝ => (1 - t) • g 0) (by fun_prop)).exists_thickening_subset_open
      isOpen_chartBall (by
        rintro _ ⟨t, -, rfl⟩
        exact plane_subset_chartBall (planeSubmodule.smul_mem _ hgp))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hPc.continuousOn
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, ball (0 : E4) η ⊆ {z | z ∈ ball (0 : E4) ρ ∧
      ‖fderiv ℝ g z - L‖ < c ∧ g z ∈ ball (g 0) δ₀} := by
    refine Metric.mem_nhds_iff.1 ?_
    have h1 : ContinuousAt (fderiv ℝ g) 0 :=
      (hg.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
        (isOpen_ball.mem_nhds h0ρ)
    have h2 : ContinuousAt g 0 := (hg.contDiffAt (isOpen_ball.mem_nhds h0ρ)).continuousAt
    refine inter_mem (isOpen_ball.mem_nhds h0ρ) (inter_mem ?_ (h2 (ball_mem_nhds _ hδ₀)))
    have := h1 (ball_mem_nhds _ hc)
    filter_upwards [this] with z hz
    show ‖fderiv ℝ g z - L‖ < c
    simpa [dist_eq_norm, hLdef] using hz
  let r₀ : ℝ := min (min (η / (2 * ρ)) 1) (δ₀ / (2 * (|M| + ‖L‖ + 1)))
  have hr₀ : 0 < r₀ := lt_min (lt_min (by positivity) one_pos) (by positivity)
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  have hrone : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrη : ∀ y ∈ ball (0 : E4) ρ, r₀ • y ∈ ball (0 : E4) η := fun y hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
    calc r₀ * ‖y‖ ≤ η / (2 * ρ) * ρ := mul_le_mul ((min_le_left _ _).trans (min_le_left _ _))
          hy.le (norm_nonneg _) (by positivity)
      _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hrδ : r₀ * (|M| + ‖L‖ + 1) < δ₀ := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (min (η / (2 * ρ)) 1)
      (δ₀ / (2 * (|M| + ‖L‖ + 1)))) (show (0 : ℝ) ≤ |M| + ‖L‖ + 1 by positivity)
    rw [show δ₀ / (2 * (|M| + ‖L‖ + 1)) * (|M| + ‖L‖ + 1) = δ₀ / 2 by field_simp] at h
    exact lt_of_le_of_lt h (by linarith)
  have hτ := fun s => (⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ :
    Real.smoothTransition s ∈ Icc (0 : ℝ) 1)
  have hτc : ContDiff ℝ ∞ fun p : ℝ × E4 => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  -- shrinking along the radii
  let l : ℝ → ℝ := fun s => 1 - (1 - r₀) * Real.smoothTransition s
  have hl : ∀ s, r₀ ≤ l s ∧ l s ≤ 1 := fun s =>
    ⟨by nlinarith [(hτ s).2], by nlinarith [(hτ s).1]⟩
  have hlball : ∀ s, ∀ y ∈ ball (0 : E4) ρ, l s • y ∈ ball (0 : E4) ρ := fun s y hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀.trans_le (hl s).1)]
    nlinarith [(hl s).2, norm_nonneg y]
  have hlcl : ∀ s, ∀ y ∈ closedBall (0 : E4) 1, l s • y ∈ closedBall (0 : E4) 1 := fun s y hy => by
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀.trans_le (hl s).1)]
    nlinarith [(hl s).2, norm_nonneg y]
  obtain ⟨Θ₁, hΘ₁, hk₁, he₁⟩ := exists_supported_of_family isOpen_ball hKρ
    (G := fun s y => g (l s • y))
    (hg.comp ((contDiff_const.sub (contDiff_const.mul hτc)).smul contDiff_snd).contDiffOn
      fun p hp => hlball p.1 p.2 hp.2)
    (fun s _ a ha b hb h => smul_right_injective E4 (hr₀.trans_le (hl s).1).ne'
      (hinj (hlcl s a ha) (hlcl s b hb) h))
    (fun s _ y hy => by
      have hd := ((hg.contDiffAt (isOpen_ball.mem_nhds (hKρ (hlcl s y hy)))).differentiableAt
        (by simp)).hasFDerivAt.comp y (l s • ContinuousLinearMap.id ℝ E4).hasFDerivAt
      change HasFDerivAt (fun z => g (l s • z)) _ y at hd
      rw [hd.fderiv]
      exact (hder _ (hlcl s y hy)).comp ⟨smul_right_injective E4 (hr₀.trans_le (hl s).1).ne',
        fun v => ⟨(l s)⁻¹ • v, by simp [smul_smul, (hr₀.trans_le (hl s).1).ne']⟩⟩)
    (fun s _ y hy => hmaps (hlcl s y hy))
    (fun s _ y hy => by
      rw [hkeep _ (hlball s y hy), planeSubmodule.smul_mem_iff (hr₀.trans_le (hl s).1).ne'])
  -- straightening to the differential
  let R : E4 → E4 := fun z => g z - g 0 - L z
  have hR : ∀ a ∈ ball (0 : E4) η, ∀ b ∈ ball (0 : E4) η, ‖R a - R b‖ ≤ c * ‖a - b‖ := by
    intro a ha b hb
    have h := (convex_ball (0 : E4) η).norm_image_sub_le_of_norm_fderiv_le' (φ := L) (C := c)
      (fun z hz => (hg.contDiffAt (isOpen_ball.mem_nhds (hηb hz).1)).differentiableAt (by simp))
      (fun z hz => (hηb hz).2.1.le) hb ha
    rw [show R a - R b = g a - g b - L (a - b) by simp only [R, map_sub]; abel]
    exact h
  let G₂ : ℝ → E4 → E4 := fun s y => (1 - Real.smoothTransition s) • g (r₀ • y) +
    Real.smoothTransition s • (g 0 + L (r₀ • y))
  have hG₂ : ∀ s y, G₂ s y =
      g 0 + L (r₀ • y) + (1 - Real.smoothTransition s) • R (r₀ • y) := fun s y => by
    simp only [G₂, R]
    module
  obtain ⟨Θ₂, hΘ₂, hk₂, he₂⟩ := exists_supported_of_family isOpen_ball hKρ (G := G₂)
    (((contDiff_const.sub hτc).contDiffOn.smul
      (hg.comp (contDiff_snd.const_smul r₀).contDiffOn fun p hp => (hηb (hrη _ hp.2)).1)).add
      (hτc.smul (contDiff_const.add (L.contDiff.comp (contDiff_snd.const_smul r₀)))).contDiffOn)
    (fun s _ a ha b hb h => smul_right_injective E4 hr₀.ne' (by
      rw [hG₂, hG₂] at h
      have hL : L (r₀ • a - r₀ • b) =
          (1 - Real.smoothTransition s) • (R (r₀ • b) - R (r₀ • a)) := by
        rw [map_sub, smul_sub, sub_eq_sub_iff_add_eq_add]
        rw [add_assoc, add_assoc, add_left_cancel_iff] at h
        rw [h]
        abel
      have h3 := hLK (r₀ • a - r₀ • b)
      rw [hL, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hτ s).2)] at h3
      have h4 := hR _ (hrη b (hKρ hb)) _ (hrη a (hKρ ha))
      rw [norm_sub_rev (r₀ • b)] at h4
      have h5 : c * K ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hK.le).trans_eq
        (by field_simp)
      by_contra hne
      have hpos := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h6 : (1 - Real.smoothTransition s) * ‖R (r₀ • b) - R (r₀ • a)‖ ≤
          c * ‖r₀ • a - r₀ • b‖ := (mul_le_of_le_one_left (norm_nonneg _)
            (by linarith [(hτ s).1])).trans h4
      nlinarith [mul_le_mul_of_nonneg_left h6 hK.le]))
    (fun s _ y hy => by
      have hz : r₀ • y ∈ ball (0 : E4) η := hrη y (hKρ hy)
      set t := Real.smoothTransition s
      have hsc : HasFDerivAt (fun z : E4 => r₀ • z) (r₀ • ContinuousLinearMap.id ℝ E4) y :=
        (r₀ • ContinuousLinearMap.id ℝ E4).hasFDerivAt
      have hd := ((((hg.contDiffAt (isOpen_ball.mem_nhds (hηb hz).1)).differentiableAt
        (by simp)).hasFDerivAt.comp y hsc).const_smul (1 - t)).add
        (((L.hasFDerivAt.comp y hsc).const_add (g 0)).const_smul t)
      change HasFDerivAt (G₂ s) _ y at hd
      rw [hd.fderiv]
      set D := fderiv ℝ g (r₀ • y)
      have hb : Injective ((1 - t) • D + t • L) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have hv' : L v = (1 - t) • (L - D) v := by
          simp only [add_apply, smul_apply, sub_apply] at hv ⊢
          linear_combination (norm := module) hv
        have h3 := hLK v
        rw [hv', norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hτ s).2)] at h3
        have h4 : ‖(L - D) v‖ ≤ c * ‖v‖ := ((L - D).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact (hηb hz).2.1.le)
            (norm_nonneg _))
        have h5 : c * K ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hK.le).trans_eq
          (by field_simp)
        have h6 : (1 - t) * ‖(L - D) v‖ ≤ c * ‖v‖ := (mul_le_of_le_one_left (norm_nonneg _)
          (by linarith [(hτ s).1])).trans h4
        exact norm_eq_zero.1 (le_antisymm
          (by nlinarith [mul_le_mul_of_nonneg_left h6 hK.le]) (norm_nonneg _))
      have hi : Injective ((1 - t) • D.comp (r₀ • ContinuousLinearMap.id ℝ E4) +
          t • L.comp (r₀ • ContinuousLinearMap.id ℝ E4)) := fun a b h =>
        smul_right_injective E4 hr₀.ne' (hb (by
        simp at h ⊢
        linear_combination (norm := module) h))
      exact ⟨hi, LinearMap.surjective_of_injective
        (f := ((1 - t) • D.comp (r₀ • ContinuousLinearMap.id ℝ E4) +
          t • L.comp (r₀ • ContinuousLinearMap.id ℝ E4) : E4 →L[ℝ] E4).toLinearMap) hi⟩)
    (fun s _ y hy => by
      refine hδ (mem_thickening_iff.2 ⟨g 0, ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩, ?_⟩)
      refine (convex_ball (g 0) δ₀) (hηb (hrη y (hKρ hy))).2.2 ?_ (sub_nonneg.2 (hτ s).2)
        (hτ s).1 (sub_add_cancel 1 _)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine lt_of_le_of_lt ((L.le_opNorm _).trans ?_) hrδ
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      nlinarith [norm_nonneg L, abs_nonneg M, mem_closedBall_zero_iff.1 hy, norm_nonneg y,
        mul_nonneg hr₀.le (norm_nonneg L)])
    (fun s _ y hy => by
      have hL0 : ∀ v, transverse v = 0 → transverse (L v) = 0 := fun v hv => by
        rw [(hco v).2.1, hv]
        simp
      constructor
      · intro h
        rw [mem_planeSubmodule_iff, hG₂, map_add, map_add, mem_planeSubmodule_iff.1 hgp,
          zero_add] at h
        let z := r₀ • y
        let zp := ofPair (tangential z) 0
        have hzp : zp ∈ ball (0 : E4) η := by
          rw [mem_ball_zero_iff]
          refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 (hrη y hy))
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          simp [zp, z, Fin.sum_univ_four, ofPair, tangential_apply]
          simp only [mul_pow, sq_abs]
          nlinarith [sq_nonneg (r₀ * y 2), sq_nonneg (r₀ * y 3)]
        have hzp0 : transverse (R zp) = 0 := by
          have : transverse (g zp) = 0 := mem_planeSubmodule_iff.1 ((hkeep _ (hηb hzp).1).2
            (mem_planeSubmodule_iff.2 (transverse_ofPair _ _)))
          simp [R, this, mem_planeSubmodule_iff.1 hgp, hL0 zp (transverse_ofPair _ _)]
        have h3 : (‖γ‖ - ‖δ‖) * ‖transverse z‖ ≤ c * ‖transverse z‖ := by
          calc (‖γ‖ - ‖δ‖) * ‖transverse z‖ ≤ ‖transverse (L z)‖ :=
                (sub_mul_norm_le_conformal γ δ _).trans_eq (by rw [(hco z).2.1])
            _ = (1 - Real.smoothTransition s) * ‖transverse (R z)‖ := by
                rw [eq_neg_of_add_eq_zero_left h, norm_neg, map_smul, norm_smul,
                  Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hτ s).2)]
            _ ≤ ‖transverse (R z)‖ :=
                mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hτ s).1])
            _ = ‖transverse (R z - R zp)‖ := by
                rw [map_sub transverse (R z) (R zp), hzp0, sub_zero]
            _ ≤ c * ‖z - zp‖ := (norm_transverse_le _).trans (hR _ (hrη y hy) _ hzp)
            _ = c * ‖transverse z‖ := by rw [norm_sub_ofPair_zero]
        have hz : transverse z = 0 := by
          by_contra hne
          have := norm_pos_iff.2 hne
          nlinarith [min_le_right (1 / (2 * K)) ((‖γ‖ - ‖δ‖) / 2)]
        rw [mem_planeSubmodule_iff]
        simpa [z, hr₀.ne'] using hz
      · intro h
        have hz := planeSubmodule.smul_mem r₀ h
        exact planeSubmodule.add_mem (planeSubmodule.smul_mem _
          ((hkeep _ (hηb (hrη y hy)).1).2 hz)) (planeSubmodule.smul_mem _
            (planeSubmodule.add_mem hgp
              (mem_planeSubmodule_iff.2 (hL0 _ (mem_planeSubmodule_iff.1 hz))))))
  -- turning and moving to the origin
  let μ : ℝ → ℝ := fun s => (1 - Real.smoothTransition s) * r₀ + Real.smoothTransition s * r
  have hμ : ∀ s, 0 < μ s ∧ μ s ≤ r₀ := fun s => by
    rcases lt_or_eq_of_le (hτ s).2 with h | h
    · exact ⟨by nlinarith [mul_pos (sub_pos.2 h) hr₀, mul_nonneg (hτ s).1 hr.1.le],
        by nlinarith [hr.2, (hτ s).1]⟩
    · simp [μ, h, hr.1, hr.2]
  obtain ⟨Θ₃, hΘ₃, hk₃, he₃⟩ := exists_supported_of_family isOpen_ball hKρ
    (G := fun s y => (1 - Real.smoothTransition s) • g 0 +
      μ s • P (Real.smoothTransition s) y)
    (((contDiff_const.sub hτc).smul contDiff_const).add
      ((((contDiff_const.sub hτc).mul contDiff_const).add (hτc.mul contDiff_const)).smul
        (hP.comp (hτc.prodMk contDiff_snd)))).contDiffOn
    (fun s _ a _ b _ h => (hPb _ (hτ s)).1
      (smul_right_injective E4 (hμ s).1.ne' (add_left_cancel h)))
    (fun s _ y hy => by
      have hd := (((P (Real.smoothTransition s)).hasFDerivAt (x := y)).const_smul (μ s)).const_add
        ((1 - Real.smoothTransition s) • g 0)
      change HasFDerivAt (fun z => (1 - Real.smoothTransition s) • g 0 +
        μ s • P (Real.smoothTransition s) z) _ y at hd
      rw [hd.fderiv]
      show Bijective ((fun v => μ s • v) ∘ P (Real.smoothTransition s))
      exact Bijective.comp (⟨smul_right_injective E4 (hμ s).1.ne',
        fun v => ⟨(μ s)⁻¹ • v, by simp [smul_smul, (hμ s).1.ne']⟩⟩ :
          Bijective fun v : E4 => μ s • v) (hPb _ (hτ s)))
    (fun s _ y hy => hδ (mem_thickening_iff.2 ⟨_, ⟨_, hτ s, rfl⟩, by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hμ s).1]
      refine lt_of_le_of_lt (mul_le_mul (hμ s).2 ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 hy)))
        (norm_nonneg _) hr₀.le) ?_
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hM _ (hτ s)).trans ?_) hr₀.le) hrδ
      linarith [le_abs_self M, norm_nonneg L]⟩))
    (fun s _ y hy => by
      rw [planeSubmodule.add_mem_iff_right (planeSubmodule.smul_mem _ hgp),
        planeSubmodule.smul_mem_iff (hμ s).1.ne', hPk _ (hτ s)])
  refine ⟨_, (hΘ₃.comp hΘ₂).comp hΘ₁,
    fun t x => (hk₃ _ _).trans ((hk₂ _ _).trans (hk₁ _ _)), fun y hy => ?_⟩
  have e1 := he₁ y hy
  have e2 := he₂ y hy
  have e3 := he₃ y hy
  simp [l, G₂, μ, hP0, hP1, map_smul] at e1 e2 e3
  rw [e1, e2, e3]

/-- **The disc theorem relative to the plane.** -/
theorem exists_normalised {g : E4 → E4} {ρ : ℝ} (hρ : 1 < ρ)
    (hg : ContDiffOn ℝ ∞ g (ball 0 ρ)) (hinj : InjOn g (closedBall 0 1))
    (hder : ∀ y ∈ closedBall (0 : E4) 1, Bijective (fderiv ℝ g y))
    (hmaps : MapsTo g (closedBall 0 1) chartBall)
    (hkeep : ∀ y ∈ ball (0 : E4) ρ, g y ∈ planeSubmodule ↔ y ∈ planeSubmodule)
    (hdet : 0 < (fderiv ℝ g 0).det) :
    ∃ σ : E4 ≃ₗᵢ[ℝ] E4, (σ = LinearIsometryEquiv.refl ℝ E4 ∨ σ = halfTurn) ∧
      ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀, ∃ Θ, Manifold.IsSupportedFamily chartBall Θ ∧
        (∀ t x, Θ t x ∈ planeSubmodule ↔ x ∈ planeSubmodule) ∧
        ∀ y ∈ closedBall (0 : E4) 1, Θ 1 (σ (g y)) = r • y := by
  obtain ⟨α, β, γ, δ, B, hco⟩ := exists_coefficients (fderiv ℝ g 0) fun y hy =>
    fderiv_mem_plane isOpen_ball (mem_ball_self (by linarith)) hg hkeep hy
  rw [det_eq hco] at hdet
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)] at h1 h2
    exact ⟨_, Or.inl rfl, exists_normalised_of_coefficients hρ hg hinj hder hmaps hkeep hco h1 h2⟩
  · rw [sub_neg, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)] at h1 h2
    refine ⟨halfTurn, Or.inr rfl, exists_normalised_of_coefficients (g := halfTurn ∘ g)
      (α := -conj β) (β := -conj α) (γ := conj δ) (δ := conj γ)
      (B := -((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp B)) hρ
      (halfTurn.toContinuousLinearEquiv.contDiff.comp_contDiffOn hg)
      (halfTurn.injective.comp_injOn hinj) (fun y hy => ?_)
      (fun y hy => halfTurn_mem_chartBall (hmaps hy))
      (fun y hy => halfTurn_mem_plane.trans (hkeep y hy)) (fun y => ?_)
      (by simpa using h1) (by simpa using h2)⟩
    · rw [show (halfTurn ∘ g) = halfTurn.toContinuousLinearEquiv ∘ g from rfl,
        ContinuousLinearEquiv.comp_fderiv]
      exact halfTurn.bijective.comp (hder y hy)
    · rw [show (halfTurn ∘ g) = halfTurn.toContinuousLinearEquiv ∘ g from rfl,
        ContinuousLinearEquiv.comp_fderiv]
      refine ⟨?_, ?_, fun h => by simp [(hco y).2.2 h]⟩
      · show tangential (halfTurn (fderiv ℝ g 0 y)) = _
        rw [tangential_halfTurn, (hco y).1]
        simp
        ring
      · show transverse (halfTurn (fderiv ℝ g 0 y)) = _
        rw [transverse_halfTurn, (hco y).2.1]
        simp
        ring

end Lasagna.CapChart

end
