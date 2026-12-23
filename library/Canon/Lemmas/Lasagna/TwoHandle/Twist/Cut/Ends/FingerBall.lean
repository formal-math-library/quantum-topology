/-
A ball around the finger's sphere.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ball
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.SheetPoints
import Canon.Lemmas.Manifold.RadialFunction
import Canon.Lemmas.Manifold.RadialGraph

/-!
# The ball around the finger

In the plane chart of the tube, stretched to all of `ℝ⁴`, the sphere of the finger is the part in
`x₃ = 0` of a hypersurface that every ray from the middle meets once.  A radial move therefore
makes it the round sphere of radius `1/2` in a ball that contains any given compact set of the
chart.

## Main results

* `Lasagna.TwistModel.exists_fingerBall`: **the ball around the finger**.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter OpenPartialHomeomorph

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- A star-shaped hypersurface in a large ball, made round. -/
theorem exists_roundMap {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : IsCompact S)
    (h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∉ S)
    (huniq : ∀ y : EuclideanSpace ℝ (Fin 4), y ≠ 0 → ∃! s : ℝ, 0 < s ∧ s • y ∈ S)
    (hloc : ∀ x ∈ S, ∃ Φ : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiffAt ℝ ∞ Φ x ∧
      (∀ᶠ z in 𝓝 x, z ∈ S → Φ z = 0) ∧ fderiv ℝ Φ x x ≠ 0) (R₀ : ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ g ∧ Injective g ∧
      (∀ z, 0 < (fderiv ℝ g z).det) ∧ closedBall 0 R₀ ∪ S ⊆ g '' ball 0 1 ∧
      g '' {z | ‖z‖ = 1 / 2 ∧ z 3 = 0} = S ∩ {z | z 3 = 0} := by
  obtain ⟨τ, hτ, hhom, hmem, hT1, -⟩ := Manifold.exists_radialFunction hS h0 huniq hloc
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn continuous_norm.continuousOn
  simp only [Real.norm_eq_abs, abs_norm] at hM
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ x ∈ S, δ ≤ ‖x‖ := by
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl 0 h0
    refine ⟨δ, hδ, fun x hx => ?_⟩
    by_contra hc
    exact h (mem_ball_zero_iff.2 (not_le.1 hc)) hx
  have hτS : ∀ y : EuclideanSpace ℝ (Fin 4), y ≠ 0 → δ ≤ τ y ∧ τ y ≤ M := fun y hy => by
    obtain ⟨h1, h2⟩ := hmem y hy
    have hn : ‖(τ y / ‖y‖) • y‖ = τ y := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
    exact ⟨hn ▸ hδS _ h2, hn ▸ hM _ h2⟩
  set R := max (max R₀ M) δ + 1
  have hR : 0 < R := by linarith [le_max_right (max R₀ M) δ]
  have hR₀ : R₀ < R := by linarith [(le_max_left R₀ M).trans (le_max_left _ δ)]
  have hMR : M < R := by linarith [(le_max_right R₀ M).trans (le_max_left _ δ)]
  set ρ := min (δ / R) (1 / 2) / 2
  have hρ : 0 < ρ := half_pos (lt_min (div_pos hδ hR) (by norm_num))
  have hρδ : ρ < δ / R ∧ ρ < 1 / 2 := by
    have h1 := min_le_left (δ / R) (1 / 2)
    have h2 := min_le_right (δ / R) (1 / 2)
    have h3 : ρ = min (δ / R) (1 / 2) / 2 := rfl
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Θ, hΘ, -, hΘ1, -⟩ := Manifold.exists_supportedFamily_radialGraph
    (E := EuclideanSpace ℝ (Fin 4)) (ρ := ρ) (R := 1) hρ (by linarith [hρδ.2])
    (τ := fun y => τ y / R) (fun y hy => (hτ y hy).div_const R)
    (fun y c hc => by rw [hhom y c hc]) fun y hy =>
      ⟨hρδ.1.trans_le (div_le_div_of_nonneg_right (hτS y hy).1 hR.le),
        (div_lt_one hR).2 ((hτS y hy).2.trans_lt hMR)⟩
  obtain ⟨Ξ, hΞ, -, hΞ1, -⟩ := Manifold.exists_supportedFamily_radialGraph
    (E := EuclideanSpace ℝ (Fin 4)) (ρ := ρ) (R := 1) hρ (by linarith [hρδ.2])
    (τ := fun _ => (1 / 2 : ℝ)) (fun _ _ => contDiffAt_const) (fun _ _ _ => rfl)
    fun _ _ => ⟨hρδ.2, by norm_num⟩
  obtain ⟨Ξ', hΞ', hinv⟩ := hΞ.exists_inverse
  set g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z => R • Θ 1 (Ξ' 1 z)
  have hs1 := (hΘ.contDiff 1).differentiable (by simp)
  have hs2 := (hΞ'.contDiff 1).differentiable (by simp)
  have hround : ∀ z : EuclideanSpace ℝ (Fin 4), ‖z‖ = 1 / 2 → g z = (2 * τ z) • z := fun z hz => by
    set y := (2 * ρ) • z
    have hy : ‖y‖ = ρ := by
      rw [norm_smul, hz, Real.norm_of_nonneg (by positivity)]; ring
    have hz0 : Ξ' 1 z = y := by
      have e : Ξ 1 y = z := by
        rw [hΞ1 y hy, smul_smul, show 1 / 2 / ρ * (2 * ρ) = 1 by field_simp, one_smul]
      rw [← e, (hinv 1 y).1]
    show R • Θ 1 (Ξ' 1 z) = _
    rw [hz0, hΘ1 y hy, hhom z _ (by positivity), smul_smul, smul_smul]
    congr 1
    field_simp
  refine ⟨g, (((hΘ.contDiff 1).comp (hΞ'.contDiff 1)).const_smul R), fun z z' e => ?_,
    fun z => ?_, fun z hz => ?_, ?_⟩
  · exact (hΞ'.bijective 1).1 ((hΘ.bijective 1).1 (smul_right_injective _ hR.ne' e))
  · rw [show g = R • (Θ 1 ∘ Ξ' 1) from rfl, fderiv_const_smul ((hs1 _).comp z (hs2 z)),
      fderiv_comp z (hs1 _) (hs2 z), ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_smul, LinearMap.det_comp]
    exact mul_pos (pow_pos hR _) (mul_pos (hΘ.det_fderiv_pos 1 _) (hΞ'.det_fderiv_pos 1 z))
  · have hzR : ‖R⁻¹ • z‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR, mul_one]
      rcases hz with hz | hz
      exacts [(mem_closedBall_zero_iff.1 hz).trans_lt hR₀, (hM z hz).trans_lt hMR]
    obtain ⟨w, hw⟩ := (hΘ.bijective 1).2 (R⁻¹ • z)
    have hw1 : w ∈ ball 0 1 := (hΘ.mem_iff 1 w).1 (hw ▸ mem_ball_zero_iff.2 hzR)
    refine ⟨Ξ 1 w, (hΞ.mem_iff 1 w).2 hw1, ?_⟩
    show R • Θ 1 (Ξ' 1 (Ξ 1 w)) = z
    rw [(hinv 1 w).1, hw, smul_inv_smul₀ hR.ne']
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hz3⟩, rfl⟩
      have hz0 : z ≠ 0 := fun e => by rw [e, norm_zero] at hz; norm_num at hz
      rw [hround z hz]
      refine ⟨?_, ?_⟩
      · have h := (hmem z hz0).2
        rwa [hz, show τ z / (1 / 2) = 2 * τ z by ring] at h
      · show ((2 * τ z) • z) 3 = 0
        simp [hz3]
    · rintro x ⟨hx, hx3⟩
      have hx0 : 0 < ‖x‖ := hδ.trans_le (hδS x hx)
      refine ⟨(2 * ‖x‖)⁻¹ • x, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      · simp [show x 3 = 0 from hx3]
      · rw [hround _ (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp),
          hhom x _ (by positivity), hT1 x hx, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-! ### The stretched chart -/

/-- The square of the chart radius at the squared stretched radius `s`. -/
def neckStretch (s : ℝ) : ℝ := 8 / 5 * (s / (1 + s))

/-- The stretched coordinates about the middle of the finger, the height with the sign `ε`. -/
def fingerCoord (ε : ℝ) (e : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (neckPoint (Real.sqrt (8 / 5) • univUnitBall (modelInv e).1),
    ⟨Real.exp (e 0) - 1 / 2, ε * e 3⟩)

/-- Their inverse. -/
def fingerInv (ε : ℝ) (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  modelCoord (univUnitBall.symm ((Real.sqrt (8 / 5))⁻¹ • neckCoord p.1),
    ⟨Real.log (p.2.re + 1 / 2), ε * p.2.im⟩)

/-- The equation of the hypersurface. -/
def fingerLevel (e : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (Real.exp (e 0) - 1) ^ 2 + e 3 ^ 2 +
    fall (5 / 8) (1 / 40) (1 - neckStretch (‖(modelInv e).1‖ ^ 2) / 4) - 1 / 4

theorem neckStretch_mem {s : ℝ} (h : 0 ≤ s) : neckStretch s ∈ Ico (0 : ℝ) (8 / 5) := by
  refine ⟨by unfold neckStretch; positivity, ?_⟩
  have : s / (1 + s) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  rw [neckStretch]
  linarith

variable {ε : ℝ} {e : EuclideanSpace ℝ (Fin 4)}

theorem norm_sq_stretched (e : EuclideanSpace ℝ (Fin 4)) :
    ‖Real.sqrt (8 / 5) • univUnitBall (modelInv e).1‖ ^ 2 = neckStretch (‖(modelInv e).1‖ ^ 2) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num),
    univUnitBall_apply, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by positivity), neckStretch, ← div_eq_inv_mul]

theorem norm_stretched_lt (e : EuclideanSpace ℝ (Fin 4)) :
    ‖Real.sqrt (8 / 5) • univUnitBall (modelInv e).1‖ < 3 / 2 := by
  have h := (neckStretch_mem (sq_nonneg ‖(modelInv e).1‖)).2
  rw [← norm_sq_stretched] at h
  nlinarith [norm_nonneg (Real.sqrt (8 / 5) • univUnitBall (modelInv e).1)]

theorem bump_fingerCoord (e : EuclideanSpace ℝ (Fin 4)) :
    bump (fingerCoord ε e).1 = 1 - neckStretch (‖(modelInv e).1‖ ^ 2) / 4 := by
  rw [fingerCoord, bump_neckPoint ((norm_sq_stretched e).le.trans
    (neckStretch_mem (sq_nonneg _)).2.le), norm_sq_stretched]

theorem fingerCoord_mem (e : EuclideanSpace ℝ (Fin 4)) :
    3 / 5 < bump (fingerCoord ε e).1 ∧ -(1 / 2) < (fingerCoord ε e).2.re := by
  refine ⟨?_, ?_⟩
  · rw [bump_fingerCoord]
    linarith [(neckStretch_mem (sq_nonneg ‖(modelInv e).1‖)).2]
  · show -(1 / 2) < Real.exp (e 0) - 1 / 2
    linarith [Real.exp_pos (e 0)]

theorem fingerCoord_mem_radialDomain (e : EuclideanSpace ℝ (Fin 4)) :
    fingerCoord ε e ∈ radialDomain := by
  obtain ⟨h1, h2⟩ := mem_band_of_bump_ne_zero (w := (fingerCoord ε e).1)
    (by linarith [(fingerCoord_mem (ε := ε) e).1])
  refine ⟨fun h => ?_, show ‖(fingerCoord ε e).1‖ < 2 by nlinarith⟩
  rw [show (fingerCoord ε e).1 = 0 from h, norm_zero] at h1
  norm_num at h1

theorem fingerInv_fingerCoord (hε : ε = 1 ∨ ε = -1) (e : EuclideanSpace ℝ (Fin 4)) :
    fingerInv ε (fingerCoord ε e) = e := by
  have hc : Real.sqrt (8 / 5) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h2 : ε * (ε * e 3) = e 3 := by rcases hε with rfl | rfl <;> ring
  simp only [fingerInv, fingerCoord, neckCoord_neckPoint (norm_stretched_lt e), inv_smul_smul₀ hc,
    sub_add_cancel, Real.log_exp, h2]
  rw [univUnitBall.left_inv (mem_univ _)]
  exact (congrArg modelCoord (Prod.ext rfl rfl)).trans (modelCoord_modelInv e)

private theorem scaled_neckCoord_mem {z : ℂ} (h : ‖z‖ ^ 2 < 8 / 5) :
    (Real.sqrt (8 / 5))⁻¹ • z ∈ ball (0 : ℂ) 1 := by
  have hc : 0 < Real.sqrt (8 / 5) := Real.sqrt_pos.2 (by norm_num)
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_lt_iff₀ hc,
    mul_one, ← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) h

theorem fingerCoord_fingerInv (hε : ε = 1 ∨ ε = -1) {p : ℂ × ℂ} (h1 : 3 / 5 < bump p.1)
    (h2 : -(1 / 2) < p.2.re) : fingerCoord ε (fingerInv ε p) = p := by
  obtain ⟨hp, -, hs⟩ := neckPoint_neckCoord h1
  have hc : 0 < Real.sqrt (8 / 5) := Real.sqrt_pos.2 (by norm_num)
  have hu := scaled_neckCoord_mem hs
  obtain ⟨c0, -, -, c3⟩ := modelCoord_apply (univUnitBall.symm ((Real.sqrt (8 / 5))⁻¹ •
    neckCoord p.1), ⟨Real.log (p.2.re + 1 / 2), ε * p.2.im⟩)
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [fingerCoord, fingerInv, modelInv_modelCoord]
    rw [univUnitBall.right_inv hu, smul_inv_smul₀ hc.ne', hp]
  · show Real.exp (fingerInv ε p 0) - 1 / 2 = _
    rw [fingerInv, c0, Real.exp_log (by linarith)]
    ring
  · show ε * fingerInv ε p 3 = _
    rw [fingerInv, c3]
    rcases hε with rfl | rfl <;> ring

theorem contDiff_fingerCoord (ε : ℝ) : ContDiff ℝ ∞ (fingerCoord ε) := by
  rw [contDiff_iff_contDiffAt]
  intro e
  have hU : ContDiffAt ℝ ∞ (fun e : EuclideanSpace ℝ (Fin 4) =>
      Real.sqrt (8 / 5) • (univUnitBall : ℂ → ℂ) (modelInv e).1) e :=
    (((contDiff_univUnitBall (E := ℂ)).comp
      modelInv.contDiff.fst).const_smul (Real.sqrt (8 / 5))).contDiffAt
  have hV : ContDiffAt ℝ ∞ (fun e : EuclideanSpace ℝ (Fin 4) =>
      Complex.equivRealProdCLM.symm (Real.exp (e 0) - 1 / 2, ε * e 3)) e :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp e
      (((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).sub
        contDiff_const).prodMk
          (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)).contDiffAt
  have hW : ContDiffAt ℝ ∞ (fun e : EuclideanSpace ℝ (Fin 4) =>
      neckPoint (Real.sqrt (8 / 5) • (univUnitBall : ℂ → ℂ) (modelInv e).1)) e :=
    ContDiffAt.comp (g := neckPoint) e (contDiffAt_neckPoint (norm_stretched_lt e)) hU
  exact hW.prodMk hV

theorem differentiableAt_fingerInv (ε : ℝ) {p : ℂ × ℂ} (h1 : 3 / 5 < bump p.1)
    (h2 : -(1 / 2) < p.2.re) : DifferentiableAt ℝ (fingerInv ε) p := by
  obtain ⟨-, -, hs⟩ := neckPoint_neckCoord h1
  have hc : 0 < Real.sqrt (8 / 5) := Real.sqrt_pos.2 (by norm_num)
  have hu := scaled_neckCoord_mem hs
  refine modelCoord.differentiableAt.comp p (DifferentiableAt.prodMk ?_ ?_)
  · refine (((contDiffOn_univUnitBall_symm (E := ℂ)).contDiffAt (isOpen_ball.mem_nhds hu)
      ).differentiableAt
      (n := ∞) (by simp)).comp p ?_
    exact (((contDiffAt_neckCoord h1).differentiableAt (by simp)).comp p
      differentiableAt_fst).const_smul (Real.sqrt (8 / 5))⁻¹
  · refine Complex.equivRealProdCLM.symm.differentiableAt.comp p (DifferentiableAt.prodMk ?_
      ((Complex.imCLM.differentiableAt.comp p differentiableAt_snd).const_mul ε))
    exact ((Complex.reCLM.differentiableAt.comp p differentiableAt_snd).add_const _).log
      (by show p.2.re + 1 / 2 ≠ 0; linarith)

theorem injective_fderiv_fingerCoord (hε : ε = 1 ∨ ε = -1) (e : EuclideanSpace ℝ (Fin 4)) :
    Injective (fderiv ℝ (fingerCoord ε) e) := by
  have h := ((differentiableAt_fingerInv ε (fingerCoord_mem e).1
    (fingerCoord_mem e).2).hasFDerivAt.comp e
      (((contDiff_fingerCoord ε).differentiable (by simp)) e).hasFDerivAt).unique
    ((hasFDerivAt_id e).congr_of_eventuallyEq
      (Eventually.of_forall fun z => fingerInv_fingerCoord hε z))
  intro v w hvw
  have hid : ∀ x, fderiv ℝ (fingerInv ε) (fingerCoord ε e) (fderiv ℝ (fingerCoord ε) e x) = x :=
    fun x => DFunLike.congr_fun h x
  rw [← hid v, ← hid w, hvw]

/-! ### The hypersurface -/

theorem contDiff_neckStretch_sq :
    ContDiff ℝ ∞ fun e : EuclideanSpace ℝ (Fin 4) => neckStretch (‖(modelInv e).1‖ ^ 2) := by
  have h : ContDiff ℝ ∞ fun e : EuclideanSpace ℝ (Fin 4) => ‖(modelInv e).1‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.comp modelInv.contDiff)
  exact contDiff_const.mul (h.div (contDiff_const.add h) fun e => by positivity)

theorem contDiff_fingerLevel : ContDiff ℝ ∞ fingerLevel :=
  (((((Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).sub
    contDiff_const).pow 2).add ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)).add
      (contDiff_fall.comp (contDiff_const.sub (contDiff_neckStretch_sq.div_const 4)))).sub
        contDiff_const

theorem isCompact_fingerLevel : IsCompact {e | fingerLevel e = 0} := by
  refine isCompact_of_isClosed_isBounded (isClosed_eq contDiff_fingerLevel.continuous
    continuous_const) ((isBounded_iff_forall_norm_le).2 ?_)
  obtain ⟨δ, hδ, hfall⟩ : ∃ δ > 0, ∀ u, |u - 3 / 5| < δ → 1 / 4 < fall (5 / 8) (1 / 40) u := by
    have h : ∀ᶠ u in 𝓝 (3 / 5 : ℝ), 1 / 4 < fall (5 / 8) (1 / 40) u :=
      (contDiff_fall (b := 5 / 8) (w := 1 / 40)).continuous.continuousAt.eventually
        (Ioi_mem_nhds (show (1 / 4 : ℝ) < fall (5 / 8) (1 / 40) (3 / 5) by
          rw [fall_eq_one (by norm_num) (by norm_num)]; norm_num))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨δ, hδ, fun u hu => h (by rwa [Real.dist_eq])⟩
  refine ⟨Real.sqrt (3 + 2 / (5 * δ)), fun e he => ?_⟩
  set s := ‖(modelInv e).1‖ ^ 2
  have hf := (fall_mem_Icc (b := 5 / 8) (w := 1 / 40) (u := 1 - neckStretch s / 4)).1
  have he' : (Real.exp (e 0) - 1) ^ 2 + e 3 ^ 2 + fall (5 / 8) (1 / 40) (1 - neckStretch s / 4) -
      1 / 4 = 0 := he
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs : s ≤ 2 / (5 * δ) := by
    by_contra hc
    rw [not_le, div_lt_iff₀ (by positivity)] at hc
    have : |1 - neckStretch s / 4 - 3 / 5| < δ := by
      rw [show 1 - neckStretch s / 4 - 3 / 5 = 2 / 5 * (1 / (1 + s)) by
        rw [neckStretch]; field_simp; ring, abs_of_nonneg (by positivity), mul_one_div,
        div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith [hfall _ this, sq_nonneg (Real.exp (e 0) - 1), sq_nonneg (e 3)]
  have he3 : e 3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.exp (e 0) - 1)]
  have he0 : e 0 ^ 2 ≤ 1 := by
    have hE : |Real.exp (e 0) - 1| ≤ 1 / 2 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      nlinarith [sq_nonneg (e 3)]
    obtain ⟨hl, hu⟩ := abs_le.1 hE
    have h1 : Real.exp (e 0) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp (-1) ≤ Real.exp (e 0) := by
      have : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
      linarith
    nlinarith [Real.exp_le_exp.1 h1, Real.exp_le_exp.1 h2]
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : ‖e‖ ^ 2 = s + (e 0 ^ 2 + e 3 ^ 2) := by
    conv_lhs => rw [← modelCoord_modelInv e, norm_sq_modelCoord]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply, modelInv_apply]
    ring
  linarith

/-- The derivative of the level along a ray. -/
theorem hasDerivAt_fingerLevel_smul (e : EuclideanSpace ℝ (Fin 4)) {t : ℝ} :
    HasDerivAt (fun u : ℝ => fingerLevel (u • e))
      (2 * (Real.exp (t * e 0) - 1) * (Real.exp (t * e 0) * e 0) + 2 * t * e 3 ^ 2 +
        deriv (fall (5 / 8) (1 / 40)) (1 - neckStretch (t ^ 2 * ‖(modelInv e).1‖ ^ 2) / 4) *
          -(4 / 5 * (t * ‖(modelInv e).1‖ ^ 2 /
            (1 + t ^ 2 * ‖(modelInv e).1‖ ^ 2) ^ 2))) t := by
  set s := ‖(modelInv e).1‖ ^ 2 with hs
  have e' : (fun u : ℝ => fingerLevel (u • e)) = fun u : ℝ => (Real.exp (u * e 0) - 1) ^ 2 +
      u ^ 2 * e 3 ^ 2 + fall (5 / 8) (1 / 40) (1 - neckStretch (u ^ 2 * s) / 4) - 1 / 4 :=
    funext fun u => by
      simp only [fingerLevel, map_smul, Prod.smul_fst, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, PiLp.smul_apply, smul_eq_mul, ← hs]
  rw [e']
  have h1 : HasDerivAt (fun u : ℝ => (Real.exp (u * e 0) - 1) ^ 2)
      (2 * (Real.exp (t * e 0) - 1) * (Real.exp (t * e 0) * e 0)) t :=
    (((((hasDerivAt_id t).mul_const (e 0)).exp).sub_const 1).pow 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2 * e 3 ^ 2) (2 * t * e 3 ^ 2) t :=
    ((hasDerivAt_pow 2 t).mul_const _).congr_deriv (by simp)
  have hne : 1 + t ^ 2 * s ≠ 0 := by positivity
  have h3 : HasDerivAt (fun u : ℝ => 1 - neckStretch (u ^ 2 * s) / 4)
      (-(4 / 5 * (t * s / (1 + t ^ 2 * s) ^ 2))) t := by
    have hu : HasDerivAt (fun u : ℝ => u ^ 2 * s) (2 * t * s) t :=
      ((hasDerivAt_pow 2 t).mul_const _).congr_deriv (by simp)
    refine ((((hu.div (hu.const_add 1) hne).const_mul (8 / 5 : ℝ)).div_const 4).const_sub
      1).congr_deriv ?_
    field_simp
    ring
  exact ((h1.add h2).add
    (((contDiff_fall.differentiable (by simp) _).hasDerivAt).comp t h3)).sub_const (1 / 4)

private theorem exp_term_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ 2 * (Real.exp (t * x) - 1) * (Real.exp (t * x) * x) := by
  rcases le_total 0 x with h0 | h0
  · have := Real.one_le_exp (mul_nonneg ht h0)
    exact mul_nonneg (by linarith) (by positivity)
  · have := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht h0)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0)

/-- The level grows strictly along the rays at its zeros. -/
theorem deriv_ray_pos {e : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (ht : 0 < t)
    (h : fingerLevel (t • e) = 0) : 0 < deriv (fun u : ℝ => fingerLevel (u • e)) t := by
  rw [(hasDerivAt_fingerLevel_smul e).deriv]
  set s := ‖(modelInv e).1‖ ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have ha := exp_term_nonneg ht.le (e 0)
  have hb : 0 ≤ 2 * t * e 3 ^ 2 := by positivity
  set f := deriv (fall (5 / 8) (1 / 40)) (1 - neckStretch (t ^ 2 * s) / 4) with hf
  have hf0 : f ≤ 0 := deriv_fall_nonpos (by norm_num)
  set D := 4 / 5 * (t * s / (1 + t ^ 2 * s) ^ 2)
  have hc : 0 ≤ f * -D := mul_nonneg_of_nonpos_of_nonpos hf0 (neg_nonpos.2 (by positivity))
  by_contra hle
  rw [not_lt] at hle
  have hx : e 0 = 0 := by
    by_contra h0
    refine ne_of_gt ?_ (show (2 * (Real.exp (t * e 0) - 1) * (Real.exp (t * e 0) * e 0)) = 0 by
      linarith)
    refine lt_of_le_of_ne ha (Ne.symm ?_)
    simp [Real.exp_ne_zero, h0, sub_eq_zero, ht.ne']
  have h3 : e 3 = 0 := by
    have : 2 * t * e 3 ^ 2 = 0 := by linarith
    simpa [ht.ne'] using this
  have hval : fall (5 / 8) (1 / 40) (1 - neckStretch (t ^ 2 * s) / 4) = 1 / 4 := by
    simp only [fingerLevel, map_smul, Prod.smul_fst, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, PiLp.smul_apply, smul_eq_mul, ← hs, hx, h3, mul_zero, Real.exp_zero, sub_self,
      zero_pow two_ne_zero, zero_add] at h
    linarith
  have hfn : f < 0 := by
    refine deriv_fall_neg (by norm_num) ?_ ?_ <;> by_contra hne <;> rw [not_lt] at hne
    · rw [fall_eq_one (by norm_num) hne] at hval; norm_num at hval
    · rw [fall_eq_zero (by norm_num) hne] at hval; norm_num at hval
  have hspos : 0 < s := by
    refine hs0.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero, show neckStretch 0 = 0 by simp [neckStretch],
      fall_eq_zero (by norm_num) (by norm_num)] at hval
    norm_num at hval
  have : 0 < f * -D := mul_pos_of_neg_of_neg hfn (neg_lt_zero.2 (by positivity))
  linarith

theorem monotoneOn_fingerLevel_smul (e : EuclideanSpace ℝ (Fin 4)) :
    MonotoneOn (fun u : ℝ => fingerLevel (u • e)) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (contDiff_fingerLevel.comp (contDiff_id.smul contDiff_const)).continuous.continuousOn
    (fun t _ => (hasDerivAt_fingerLevel_smul e).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  rw [interior_Ici] at ht
  have ht : 0 < t := ht
  rw [(hasDerivAt_fingerLevel_smul e).deriv]
  have ha := exp_term_nonneg ht.le (e 0)
  exact add_nonneg (add_nonneg ha (by positivity)) (mul_nonneg_of_nonpos_of_nonpos
    (deriv_fall_nonpos (by norm_num)) (neg_nonpos.2 (by positivity)))

theorem fingerLevel_zero : fingerLevel 0 = -(1 / 4) := by
  simp only [fingerLevel, map_zero, Prod.fst_zero, norm_zero, PiLp.zero_apply, Real.exp_zero,
    show neckStretch (0 ^ 2) = 0 by simp [neckStretch]]
  rw [fall_eq_zero (by norm_num) (by norm_num)]
  norm_num

theorem exists_fingerLevel_pos {e : EuclideanSpace ℝ (Fin 4)} (he : e ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ 0 < fingerLevel (t • e) := by
  by_contra hall
  push Not at hall
  set t₀ : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hball : ∀ t : ℝ, 0 < t → fingerLevel (t • e) ≤ 0 := hall
  have hneg : ∀ t : ℝ, 0 < t → fingerLevel (t • e) ≠ 0 := fun t ht h0 => by
    have hp := deriv_ray_pos ht h0
    have hmax : IsLocalMax (fun u : ℝ => fingerLevel (u • e)) t := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      show fingerLevel (u • e) ≤ fingerLevel (t • e)
      rw [h0]
      exact hball u hu
    exact hp.ne' hmax.deriv_eq_zero
  have hbdd : ∀ t : ℝ, 0 < t → |t * e 3| ≤ 1 / 2 ∧ |Real.exp (t * e 0) - 1| ≤ 1 / 2 ∧
      fall (5 / 8) (1 / 40) (1 - neckStretch (t ^ 2 * ‖(modelInv e).1‖ ^ 2) / 4) ≤ 1 / 4 := by
    intro t ht
    have h := hball t ht
    simp only [fingerLevel, map_smul, Prod.smul_fst, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, PiLp.smul_apply, smul_eq_mul] at h
    have hf := (fall_mem_Icc (b := 5 / 8) (w := 1 / 40)
      (u := 1 - neckStretch (t ^ 2 * ‖(modelInv e).1‖ ^ 2) / 4)).1
    refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num), ?_⟩
    · rw [mul_pow]; nlinarith [sq_nonneg (Real.exp (t * e 0) - 1)]
    · nlinarith [sq_nonneg (t * e 3)]
    · nlinarith [sq_nonneg (t * e 3), sq_nonneg (Real.exp (t * e 0) - 1)]
  have h3 : e 3 = 0 := by
    by_contra h
    have := (hbdd (1 / |e 3|) (by positivity)).1
    rw [abs_mul, abs_div, abs_one, abs_abs, one_div_mul_cancel (abs_ne_zero.2 h)] at this
    norm_num at this
  have h0 : e 0 = 0 := by
    by_contra h
    have hb := abs_le.1 (hbdd (2 / |e 0|) (by positivity)).2.1
    rcases lt_or_gt_of_ne h with hn | hp
    · rw [abs_of_neg hn, show 2 / -e 0 * e 0 = -2 by field_simp] at hb
      have : Real.exp (-2) < 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ two_pos (by linarith [Real.add_one_le_exp (2 : ℝ)])
      linarith [hb.1]
    · rw [abs_of_pos hp, show 2 / e 0 * e 0 = 2 by field_simp] at hb
      linarith [Real.add_one_le_exp (2 : ℝ), hb.2]
  have hs : 0 < ‖(modelInv e).1‖ ^ 2 := by
    have : (modelInv e).1 ≠ 0 := fun h => he (by
      rw [← modelCoord_modelInv e, show modelInv e = 0 from Prod.ext h (by
        rw [modelInv_apply, h0, h3]; rfl), map_zero])
    positivity
  -- far out the step is one
  have htend : Tendsto (fun u : ℝ => 1 - neckStretch u / 4) atTop (𝓝 (3 / 5)) := by
    have h : Tendsto (fun u : ℝ => 3 / 5 + 2 / 5 * (1 + u)⁻¹) atTop (𝓝 (3 / 5 + 2 / 5 * 0)) :=
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul _)
    rw [mul_zero, add_zero] at h
    refine h.congr' ((eventually_ge_atTop 0).mono fun u hu => ?_)
    show _ = 1 - 8 / 5 * (u / (1 + u)) / 4
    field_simp
    ring
  have hev := (((contDiff_fall (b := 5 / 8) (w := 1 / 40)).continuous.tendsto _).comp
    htend).eventually (Ioi_mem_nhds (show (1 / 4 : ℝ) < fall (5 / 8) (1 / 40) (3 / 5) by
      rw [fall_eq_one (by norm_num) (by norm_num)]; norm_num))
  obtain ⟨u, hu, hu0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have := (hbdd (Real.sqrt (u / ‖(modelInv e).1‖ ^ 2)) (Real.sqrt_pos.2 (by positivity))).2.2
  rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hs.ne'] at this
  simp only [comp_apply] at hu
  linarith [show (1 / 4 : ℝ) < _ from hu]

theorem existsUnique_fingerLevel {e : EuclideanSpace ℝ (Fin 4)} (he : e ≠ 0) :
    ∃! s : ℝ, 0 < s ∧ s • e ∈ {x | fingerLevel x = 0} := by
  obtain ⟨t, ht, hpos⟩ := exists_fingerLevel_pos he
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo ht.le
    (contDiff_fingerLevel.comp (contDiff_id.smul contDiff_const)).continuous.continuousOn
    (show (0 : ℝ) ∈ Ioo (fingerLevel ((0 : ℝ) • e)) (fingerLevel (t • e)) by
      rw [zero_smul, fingerLevel_zero]; exact ⟨by norm_num, hpos⟩)
  refine ⟨s, ⟨hs.1, hs0⟩, ?_⟩
  rintro s' ⟨hs', hs'0⟩
  have key : ∀ u v : ℝ, 0 < u → u < v → fingerLevel (u • e) = 0 → fingerLevel (v • e) = 0 →
      False := fun u v hu huv hu0 hv0 => by
    have hzero : ∀ w ∈ Ioo u v, fingerLevel (w • e) = 0 := fun w hw => by
      have h1 := monotoneOn_fingerLevel_smul e (show u ∈ Ici (0 : ℝ) from hu.le)
        (show w ∈ Ici (0 : ℝ) from (hu.trans hw.1).le) hw.1.le
      have h2 := monotoneOn_fingerLevel_smul e (show w ∈ Ici (0 : ℝ) from (hu.trans hw.1).le)
        (show v ∈ Ici (0 : ℝ) from (hu.trans huv).le) hw.2.le
      simp only at h1 h2
      linarith
    obtain ⟨w, hw⟩ := exists_between huv
    refine (deriv_ray_pos (hu.trans hw.1) (hzero w hw)).ne' ?_
    refine ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with x hx using hzero x hx
  rcases lt_trichotomy s' s with h | h | h
  exacts [(key s' s hs' h hs'0 hs0).elim, h, (key s s' hs.1 h hs0 hs'0).elim]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L} {a : Strand k} {Φ : ℂ → ℂ} {p₀ q₀ : ℤ}

/-- The part of the coordinates in which the finger's ball lies. -/
def fingerRegion : Set (ℂ × ℂ) := {p | 3 / 5 < bump p.1 ∧ -(1 / 2) < p.2.re}

/-- **The ball around the finger.** -/
theorem exists_fingerBall (hΦ : IsPairChart a Φ) {K : Set (EuclideanSpace ℝ (Fin 4))}
    (hK : IsCompact K) (hKs : K ⊆ sheetMap T a.1 a.direction Φ '' fingerRegion) :
    ∃ B : Ball (Manifold.Orientation.euclidean 4),
      B.image ⊆ sheetMap T a.1 a.direction Φ '' fingerRegion ∧
      K ∪ (endPiece a Φ p₀ q₀ ballFn).points T ⊆ B.toFun '' ball 0 1 ∧
      B.toFun '' {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} = (endPiece a Φ p₀ q₀ ballFn).points T := by
  set S := sheetMap T a.1 a.direction Φ
  let f : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun ε => S ∘ fingerCoord ε
  have hf : ∀ ε, ContDiff ℝ ∞ (f ε) := fun ε => contDiff_iff_contDiffAt.2 fun e =>
    (contDiffAt_sheetMap a.direction_eq hΦ.contDiff (fingerCoord_mem_radialDomain e)).comp e
      (contDiff_fingerCoord ε).contDiffAt
  have hne : ∀ ε, ε = 1 ∨ ε = -1 → ∀ e, (fderiv ℝ (f ε) e).det ≠ 0 := fun ε hε e h0 => by
    have hS := ((contDiffAt_sheetMap (T := T) (i := a.1) a.direction_eq hΦ.contDiff
      (fingerCoord_mem_radialDomain (ε := ε) e)).differentiableAt (by simp)).hasFDerivAt
    rw [(hS.comp e ((contDiff_fingerCoord ε).differentiable (by simp) e).hasFDerivAt).fderiv]
      at h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    refine hv0 (injective_fderiv_fingerCoord hε e ?_)
    refine (bijective_fderiv_sheetMap (T := T) (i := a.1) a.direction_eq hΦ.contDiff hΦ.det_ne
      (fingerCoord_mem_radialDomain (ε := ε) e)).1 ?_
    rw [map_zero, map_zero]
    exact LinearMap.mem_ker.1 hv
  obtain ⟨ε, hε, hdet⟩ : ∃ ε, (ε = 1 ∨ ε = -1) ∧ ∀ e, 0 < (fderiv ℝ (f ε) e).det := by
    have hsign : ∀ ε, ε = 1 ∨ ε = -1 → 0 < (fderiv ℝ (f ε) 0).det →
        ∀ e, 0 < (fderiv ℝ (f ε) e).det := fun ε hε h0 e => by
      by_contra hneg
      obtain ⟨z, hz⟩ := intermediate_value_univ e 0 (ContinuousLinearMap.continuous_det.comp
        ((hf ε).continuous_fderiv (by simp))) ⟨not_lt.1 hneg, h0.le⟩
      exact hne ε hε z hz
    rcases lt_or_gt_of_ne (hne 1 (Or.inl rfl) 0) with hneg | hpos
    swap
    · exact ⟨1, Or.inl rfl, hsign 1 (Or.inl rfl) hpos⟩
    refine ⟨-1, Or.inr rfl, hsign (-1) (Or.inr rfl) ?_⟩
    set C : (ℂ × ℂ) →L[ℝ] ℂ × ℂ :=
      (ContinuousLinearMap.id ℝ ℂ).prodMap Complex.conjCLE.toContinuousLinearMap
    set J := modelCoord.comp (C.comp modelInv)
    have hJ : f (-1) = f 1 ∘ J := funext fun e => by
      obtain ⟨c0, -, -, c3⟩ := modelCoord_apply (C (modelInv e))
      simp only [f, comp_apply, J, ContinuousLinearMap.comp_apply, fingerCoord,
        modelInv_modelCoord, c0, c3]
      congr 1
      simp [C, modelInv_apply]
    rw [hJ, (((hf 1).differentiable (by simp) _).hasFDerivAt.comp 0 J.hasFDerivAt).fderiv,
      map_zero, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos_of_neg_of_neg hneg ?_
    let l : (ℂ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      LinearEquiv.ofLinearMap modelCoord.toLinearMap modelInv.toLinearMap
        (LinearMap.ext modelCoord_modelInv) (LinearMap.ext modelInv_modelCoord)
    have hconj : (J : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        (l : (ℂ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ (C : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ
          (l.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ) := rfl
    rw [hconj, LinearMap.det_conj,
      show (C : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = LinearMap.prodMap LinearMap.id Complex.conjAe.toLinearMap from
        rfl, LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjAe]
    norm_num
  have hinj : Injective (f ε) := fun e e' h => by
    rw [← fingerInv_fingerCoord hε e, ← fingerInv_fingerCoord hε e', injOn_sheetMap a.direction_eq
      hΦ.injective (fingerCoord_mem_radialDomain e) (fingerCoord_mem_radialDomain e') h]
  have hrange : ∀ p ∈ fingerRegion, ∃ e, f ε e = S p := fun p hp =>
    ⟨fingerInv ε p, congrArg S (fingerCoord_fingerInv hε hp.1 hp.2)⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, K ⊆ f ε '' closedBall 0 R₀ := by
    obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n : ℕ => f ε '' ball 0 n)
      (fun n => Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun e _ =>
        Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint
          (Eventually.of_forall fun y => (hf ε).contMDiff.contMDiffAt) (by
            rw [mfderiv_eq_fderiv]
            exact ((fderiv ℝ (f ε) e).toContinuousLinearEquivOfDetNeZero
              (hdet e).ne').bijective))
      (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := hKs hy
        obtain ⟨e, he⟩ := hrange p hp
        obtain ⟨n, hn⟩ := exists_nat_gt ‖e‖
        exact mem_iUnion.2 ⟨n, e, mem_ball_zero_iff.2 hn, he⟩)
      (Monotone.directed_le fun n n' h => image_mono (ball_subset_ball (Nat.cast_le.2 h)))
    exact ⟨n, hn.trans (image_mono ball_subset_closedBall)⟩
  obtain ⟨g, hg, hginj, hgdet, hgK, hgS⟩ := exists_roundMap isCompact_fingerLevel
    (by simp [fingerLevel_zero]) (fun y hy => existsUnique_fingerLevel hy)
    (fun x hx => ⟨fingerLevel, contDiff_fingerLevel.contDiffAt,
      Eventually.of_forall fun z hz => hz, by
        have h := deriv_ray_pos one_pos (e := x) (by rw [one_smul]; exact hx)
        have hc := ((contDiff_fingerLevel.differentiable (by simp) x).hasFDerivAt
          |>.comp_hasDerivAt_of_eq (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x) (by simp)).deriv
        simp only [one_smul, comp_def, id_eq] at hc
        rw [hc] at h
        exact h.ne'⟩) R₀
  have hpres : ∀ z, 0 < (fderiv ℝ (f ε ∘ g) z).det := fun z => by
    rw [fderiv_comp z ((hf ε).differentiable (by simp) _) (hg.differentiable (by simp) z),
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hdet _) (hgdet z)
  let B : Ball (Manifold.Orientation.euclidean 4) :=
    { toFun := f ε ∘ g
      exists_open' := ⟨univ, isOpen_univ, subset_univ _, ((hf ε).comp hg).contMDiff.contMDiffOn,
        (hinj.comp hginj).injOn,
        fun z _ => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hpres z),
        fun _ _ => BoundarylessManifold.isInteriorPoint⟩ }
  have hsphere : (endPiece a Φ p₀ q₀ ballFn).points T =
      f ε '' ({e | fingerLevel e = 0} ∩ {e | e 3 = 0}) := by
    have hlift : ∀ e : EuclideanSpace ℝ (Fin 4), e 3 = 0 →
        lift ((fingerCoord ε e).1, (fingerCoord ε e).2.re) = fingerCoord ε e ∧
          ballFn ((fingerCoord ε e).1, (fingerCoord ε e).2.re) = fingerLevel e := fun e h3 => by
      refine ⟨Prod.ext rfl (Complex.ext rfl ?_), ?_⟩
      · show ((_ : ℝ) : ℂ).im = ε * e 3
        simp [h3]
      · rw [ballFn, fingerTerm, bump_fingerCoord, fingerLevel, h3]
        show (Real.exp (e 0) - 1 / 2) * (Real.exp (e 0) - 1 / 2 - 1) + _ = _
        ring
    ext y
    simp only [Piece.points, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨q, ⟨h0, hw⟩, rfl⟩
      have hx := ballFn_eq_zero h0
      have hb : 3 / 5 < bump q.1 := by
        by_contra hc
        have h0' : q.2 * (q.2 - 1) + fall (5 / 8) (1 / 40) (bump q.1) = 0 := h0
        rw [fall_eq_one (by norm_num) (by linarith)] at h0'
        nlinarith [sq_nonneg (q.2 - 1 / 2)]
      have hre : -(1 / 2) < (lift q).2.re := by
        show -(1 / 2) < ((q.2 : ℂ)).re
        simp only [Complex.ofReal_re]
        linarith [hx.1]
      have he := fingerCoord_fingerInv hε (p := lift q) hb hre
      have h3 : fingerInv ε (lift q) 3 = 0 := by
        have := congrArg (fun p : ℂ × ℂ => p.2.im) he
        simp only [fingerCoord, lift_apply, Complex.ofReal_im] at this
        rcases hε with rfl | rfl <;> simpa [lift_apply] using this
      refine ⟨fingerInv ε (lift q), ⟨?_, h3⟩, congrArg S he⟩
      rw [mem_ofPred_eq, ← (hlift _ h3).2, he]
      exact h0
    · rintro ⟨e, ⟨he, h3⟩, rfl⟩
      obtain ⟨hl, hv⟩ := hlift e h3
      obtain ⟨hb, -⟩ := fingerCoord_mem (ε := ε) e
      obtain ⟨u1, u2⟩ := mem_band_of_bump_ne_zero (w := (fingerCoord ε e).1) (by linarith)
      refine ⟨_, ⟨hv.trans he, windowFun_nonneg_iff.2 ⟨?_, ?_⟩⟩, congrArg S hl⟩ <;>
      · show _ ≤ _
        nlinarith [norm_nonneg (fingerCoord ε e).1]
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨_, fingerCoord_mem (g z), rfl⟩
  · show _ ⊆ (f ε ∘ g) '' _
    rw [image_comp, hsphere]
    exact union_subset (hR₀.trans (image_mono (subset_union_left.trans hgK)))
      (image_mono ((inter_subset_left.trans subset_union_right).trans hgK))
  · show (f ε ∘ g) '' _ = _
    rw [image_comp, hgS, hsphere]

end Lasagna.TwistModel

end
