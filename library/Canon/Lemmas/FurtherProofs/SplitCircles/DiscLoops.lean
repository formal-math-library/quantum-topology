/-
Loops through a disc.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TimeBump
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Canon.Lemmas.FurtherProofs.SplitCircles.SheetLoops

/-!
# Loops through a disc

Let a flat sheet repeat after a turn of the first angle, over a disc.  Then the lines in the
direction of this angle are loops, which fill a solid torus.

## Main definitions

* `FurtherProofs.SplitCircles.discPoint`: the coordinates of a disc.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.loopSystem`: the loops.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.coeff_loopSystem`: their derivatives.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.loopSystem_form`: one-forms along the
  loops.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Metric
open FurtherProofs.InstantonKnot (Plane LoopSystem)
open FurtherProofs.InstantonKnot.Official (timeBump timeBump_eq_one tsupport_mul_subset)

noncomputable section

namespace FurtherProofs

namespace SplitCircles

/-- The point of the plane with the coordinates `y` in the disc of radius `ρ` with the centre
`(c, 0)`. -/
def discPoint (c ρ : ℝ) (y : Plane) : ℝ × ℝ := (c + ρ * y 0, ρ * y 1)

variable {c ρ : ℝ} {y : Plane}

theorem discPoint_mem_disc {r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    discPoint c ρ y ∈ disc c (ρ * r) ↔ ‖y‖ < r := by
  rw [← sq_lt_sq₀ (norm_nonneg y) hr.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    ← mul_lt_mul_iff_right₀ (pow_pos hρ 2)]
  show (c + ρ * y 0 - c) ^ 2 + (ρ * y 1) ^ 2 < (ρ * r) ^ 2 ↔ _
  simp only [Real.norm_eq_abs, sq_abs, add_sub_cancel_left, mul_pow, mul_add]

/-- These coordinates are injective. -/
theorem injective_discPoint (c : ℝ) (hρ : 0 < ρ) : Function.Injective (discPoint c ρ) :=
  fun y y' h => PiLp.ext fun i => mul_left_cancel₀ hρ.ne' (by
    fin_cases i
    exacts [add_left_cancel (congrArg Prod.fst h), congrArg Prod.snd h])

/-- All points have such coordinates. -/
theorem exists_discPoint_eq (c : ℝ) (hρ : 0 < ρ) (x : ℝ × ℝ) : ∃ y, discPoint c ρ y = x :=
  ⟨!₂[(x.1 - c) / ρ, x.2 / ρ], Prod.ext (by simp [discPoint, mul_div_cancel₀ _ hρ.ne'])
    (by simp [discPoint, mul_div_cancel₀ _ hρ.ne'])⟩

theorem contDiff_discPoint (c ρ : ℝ) : ContDiff ℝ ∞ (discPoint c ρ) := by
  unfold discPoint
  fun_prop

/-- A bump function of the plane. -/
private def planeBump : ContDiffBump (0 : Plane) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

private theorem norm_planeBump_smul_lt (y : Plane) : ‖planeBump y • y‖ < 2 := by
  rw [norm_smul, Real.norm_of_nonneg planeBump.nonneg]
  by_cases hy : ‖y‖ < 2
  · exact (mul_le_of_le_one_left (norm_nonneg y) planeBump.le_one).trans_lt hy
  · rw [planeBump.zero_of_le_dist ((not_lt.1 hy).trans_eq (dist_zero_right y).symm), zero_mul]
    norm_num

private theorem planeBump_eventuallyEq {y : Plane} (hy : ‖y‖ ≤ 1) : planeBump =ᶠ[𝓝 y] 1 := by
  have h1 : y ∈ ball (0 : Plane) planeBump.rIn :=
    mem_ball_zero_iff.2 (hy.trans_lt (by norm_num [planeBump]))
  filter_upwards [isOpen_ball.mem_nhds h1] with z hz
  exact planeBump.one_of_mem_closedBall (ball_subset_closedBall hz)

/-- The loops through a disc in coordinates. -/
private def discCurve (c ρ : ℝ) (p : ℝ × Plane) : ℝ × ℝ × ℝ :=
  (p.1, discPoint c ρ (planeBump p.2 • p.2))

private theorem contDiff_discCurve (c ρ : ℝ) : ContDiff ℝ ∞ (discCurve c ρ) :=
  contDiff_fst.prodMk ((contDiff_discPoint c ρ).comp
    ((planeBump.contDiff.comp contDiff_snd).smul contDiff_snd))

private theorem discPoint_planeBump_mem (c : ℝ) (hρ : 0 < ρ) (y : Plane) :
    discPoint c ρ (planeBump y • y) ∈ disc c (ρ * 2) :=
  (discPoint_mem_disc hρ two_pos).2 (norm_planeBump_smul_lt y)

private theorem discCurve_eq {p : ℝ × Plane} (hp : ‖p.2‖ ≤ 1) :
    discCurve c ρ =ᶠ[𝓝 p] fun p => (p.1, discPoint c ρ p.2) := by
  filter_upwards [continuous_snd.continuousAt.eventually (planeBump_eventuallyEq hp)] with r hr
  rw [discCurve, hr, Pi.one_apply, one_smul]

private theorem fderiv_discCurve {p : ℝ × Plane} (hp : ‖p.2‖ ≤ 1) (v : ℝ × Plane) :
    fderiv ℝ (discCurve c ρ) p v = (v.1, ρ * v.2 0, ρ * v.2 1) := by
  have h1 (i : Fin 2) : HasFDerivAt (fun p : ℝ × Plane => ρ * p.2 i)
      (ρ • ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ) ∘L .snd ℝ ℝ Plane)) p :=
    ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ) ∘L .snd ℝ ℝ Plane).hasFDerivAt.const_mul ρ
  have h2 : HasFDerivAt (fun p : ℝ × Plane => (p.1, discPoint c ρ p.2)) _ p :=
    hasFDerivAt_fst.prodMk (((h1 0).const_add c).prodMk (h1 1))
  rw [(discCurve_eq hp).fderiv_eq, h2.fderiv]
  rfl

private theorem injective_fderiv_discCurve (hρ : 0 < ρ) {p : ℝ × Plane} (hp : ‖p.2‖ ≤ 1) :
    Function.Injective (fderiv ℝ (discCurve c ρ) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h3 : v.1 = 0 ∧ ρ * v.2 0 = 0 ∧ ρ * v.2 1 = 0 := by simpa [fderiv_discCurve hp] using hv
  refine Prod.ext h3.1 (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [(mul_eq_zero.1 h3.2.1).resolve_left hρ.ne', (mul_eq_zero.1 h3.2.2).resolve_left hρ.ne']

end SplitCircles

namespace InstantonKnot.QuaternionBundle.IsFlatSheet

open SplitCircles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {s : Set (ℝ × ℝ × ℝ)}
  {q : ℝ × ℝ × ℝ → N} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c ρ : ℝ}

/-- **The loops through a disc.** -/
def loopSystem (h : F.IsFlatSheet s q U) (hρ : 0 < ρ) (hs : ∀ t, ∀ x ∈ disc c (ρ * 2), (t, x) ∈ s)
    (hq : ∀ t, ∀ x ∈ disc c (ρ * 2), q (t + 2 * Real.pi, x) = q (t, x))
    (hU : ∀ t, ∀ x ∈ disc c (ρ * 2), ∀ a, U (t + 2 * Real.pi, x) a = U (t, x) a) :
    LoopSystem F Unit where
  loop _ := q ∘ discCurve c ρ
  contMDiff_loop _ := h.contMDiffOn.comp_contMDiff (contDiff_discCurve c ρ).contMDiff fun p =>
    hs p.1 _ (discPoint_planeBump_mem c hρ p.2)
  injective_mfderiv _ p hp := by
    have h1 : discCurve c ρ p ∈ s := hs p.1 _ (discPoint_planeBump_mem c hρ p.2)
    rw [mfderiv_comp p ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds h1)).mdifferentiableAt
      (by simp)) ((contDiff_discCurve c ρ).contMDiff.mdifferentiable (by simp) p),
        mfderiv_eq_fderiv]
    exact (h.bijective_mfderiv h1).1.comp (injective_fderiv_discCurve hρ hp)
  loop_add _ t y := hq t _ (discPoint_planeBump_mem c hρ y)
  domain := univ
  isOpen_domain := isOpen_univ
  gauge _ := h.loopGauge (contDiff_discCurve c ρ) fun p =>
    hs p.1 _ (discPoint_planeBump_mem c hρ p.2)
  core := ball 0 1
  norm_lt hy := mem_ball_zero_iff.1 hy
  width := Real.pi
  width_pos := Real.pi_pos
  width_le := le_rfl
  bump p := timeBump p.1 * planeBump p.2
  contDiff_bump := (timeBump.contDiff.comp contDiff_fst).mul (planeBump.contDiff.comp contDiff_snd)
  hasCompactSupport_bump := (timeBump.hasCompactSupport.prod
    planeBump.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset _ _)
  tsupport_bump := subset_univ _
  bump_eq_one {t y} ht hy := by
    rw [(planeBump_eventuallyEq (mem_ball_zero_iff.1 hy).le).eq_of_nhds, Pi.one_apply, mul_one]
    exact timeBump_eq_one ⟨ht.1, by linarith [ht.2]⟩
  monodromy _ y := planeBump y • 1
  contDiff_monodromy _ := planeBump.contDiff.smul contDiff_const
  hasCompactSupport_monodromy _ := planeBump.hasCompactSupport.smul_right
  norm_monodromy _ y hy := by
    rw [(planeBump_eventuallyEq (mem_ball_zero_iff.1 hy).le).eq_of_nhds, Pi.one_apply, one_smul,
      norm_one]
  turn_add _ t y v _ hy := by
    rw [(planeBump_eventuallyEq (mem_ball_zero_iff.1 hy).le).eq_of_nhds, Pi.one_apply, one_smul,
      star_one, one_mul, mul_one]
    exact hU t _ (discPoint_planeBump_mem c hρ y) v
  loop_eq _ _ _ _ _ _ := rfl
  turn_eq _ _ _ _ _ _ := rfl

section

variable (h : F.IsFlatSheet s q U) (hρ : 0 < ρ) (hs : ∀ t, ∀ x ∈ disc c (ρ * 2), (t, x) ∈ s)
  (hq : ∀ t, ∀ x ∈ disc c (ρ * 2), q (t + 2 * Real.pi, x) = q (t, x))
  (hU : ∀ t, ∀ x ∈ disc c (ρ * 2), ∀ a, U (t + 2 * Real.pi, x) a = U (t, x) a) {p : ℝ × Plane}

theorem loopSystem_loop (hp : ‖p.2‖ ≤ 1) :
    (h.loopSystem hρ hs hq hU).loop () p = q (p.1, discPoint c ρ p.2) :=
  congrArg q (discCurve_eq hp).eq_of_nhds

theorem loopSystem_turn (hp : ‖p.2‖ ≤ 1) :
    ((h.loopSystem hρ hs hq hU).gauge ()).turn p = U (p.1, discPoint c ρ p.2) :=
  congrArg U (discCurve_eq hp).eq_of_nhds

theorem loopSystem_monodromy {y : Plane} (hy : ‖y‖ ≤ 1) :
    (h.loopSystem hρ hs hq hU).monodromy () y = 1 :=
  (congrArg (· • (1 : ℍ[ℝ])) (planeBump_eventuallyEq hy).eq_of_nhds).trans (one_smul ℝ _)

/-- The coefficients of the derivatives of the loops. -/
theorem coeff_loopSystem (hp : ‖p.2‖ ≤ 1) (i : Fin n) (v : ℝ × Plane) :
    T.coeff i ((h.loopSystem hρ hs hq hU).loop () p)
        (mfderiv 𝓘(ℝ, ℝ × Plane) I ((h.loopSystem hρ hs hq hU).loop ()) p v) =
      T.coeff i (q (p.1, discPoint c ρ p.2)) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q
        (p.1, discPoint c ρ p.2) (v.1, ρ * v.2 0, ρ * v.2 1)) := by
  have h1 : discCurve c ρ p ∈ s := hs p.1 _ (discPoint_planeBump_mem c hρ p.2)
  have h2 := mfderiv_comp p ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds h1)).mdifferentiableAt
    (by simp)) ((contDiff_discCurve c ρ).contMDiff.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv] at h2
  refine (congrArg (fun L : ℝ × Plane →L[ℝ] E => T.coeff i (q (discCurve c ρ p)) (L v)) h2).trans ?_
  refine (congrArg (fun w : ℝ × ℝ × ℝ => T.coeff i (q (discCurve c ρ p))
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q (discCurve c ρ p) w)) (fderiv_discCurve hp v)).trans ?_
  exact congrArg (fun z => T.coeff i (q z) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q z
    (v.1, ρ * v.2 0, ρ * v.2 1))) (discCurve_eq hp).eq_of_nhds

/-- Forms along the loops. -/
theorem loopSystem_form (hp : ‖p.2‖ < 1) (ht : p.1 ∈ Icc 0 (2 * Real.pi))
    (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (h.loopSystem hρ hs hq hU).form () a p =
      T.pullForm q U a (p.1, discPoint c ρ p.2) (1, 0) := by
  have h1 := (h.loopSystem hρ hs hq hU).bump_eq_one (t := p.1) (y := p.2)
    ⟨(neg_nonpos.2 Real.pi_pos.le).trans ht.1, ht.2.trans (by
      change _ ≤ 4 * Real.pi + Real.pi
      linarith [Real.pi_pos])⟩ (mem_ball_zero_iff.2 hp)
  rw [LoopSystem.form, h1, one_smul, LoopGauge.along_apply, h.loopSystem_turn hρ hs hq hU hp.le]
  refine Eq.trans ?_ (congrArg (U _) (T.value_apply _ _ _)).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (congrArg₂ (fun r b => r • U (p.1, discPoint c ρ p.2) b)
    (h.coeff_loopSystem hρ hs hq hU hp.le i (1, 0)) (congrArg (fun x => a x i)
      (h.loopSystem_loop hρ hs hq hU hp.le))).trans ?_
  rw [map_smul]
  simp only [PiLp.zero_apply, mul_zero]
  rfl

end

end InstantonKnot.QuaternionBundle.IsFlatSheet

end FurtherProofs
