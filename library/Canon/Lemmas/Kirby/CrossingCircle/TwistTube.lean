/-
A tube around the crossing circle in which the twist is the twist of Dehn surgery.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Kirby.CrossingCircle.Box
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The twist near the crossing circle

In the half plane of height and radius the vector `turnVec` whose direction is the turn is a
coordinate near the crossing circle, with inverse `w ↦ (u, q)`, `u = Im v / Re v`,
`q = 9 + 4 (1 - 2 / Re v)` for `v = 2 / (1 - w)`.  In the tube with this disc coordinate,
conjugated, and the angle of the circle, the twist sends `(t, w)` to `(t - arg w, w)`: the point
at angle `θ` around the circle is moved back by `θ` along it, as by the gluing map of surgery
with coefficient `± 1`.

## Main definitions

* `Kirby.CrossingCircle.tubeCoord`: the tube in the window.

## Main results

* `Kirby.CrossingCircle.twist_tubeCoord`: the twist in the tube.
* `Kirby.CrossingCircle.IsBox.exists_twistTube`: the tube of the crossing circle in the manifold.
-/

open Set Function Complex ComplexConjugate
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.CrossingCircle

/-- The inverse of `turnVec` near the crossing circle. -/
def halfPlane (w : ℂ) : ℝ × ℝ :=
  ((2 / (1 - w)).im / (2 / (1 - w)).re, 9 + 4 * (1 - 2 / (2 / (1 - w)).re))

private theorem re_two_div_pos {w : ℂ} (hw : ‖w‖ < 1 / 8) : 0 < (2 / (1 - w)).re := by
  have h := (abs_le.1 (abs_re_le_norm w)).2
  have h0 : 0 < normSq (1 - w) := normSq_pos.2 fun e => by
    rw [sub_eq_zero] at e; subst e; norm_num at hw
  simp only [div_re, sub_re, one_re, sub_im, one_im, re_ofNat, im_ofNat, zero_mul, zero_div,
    add_zero]
  exact div_pos (by linarith) h0

/-- The coordinate stays near the crossing circle. -/
theorem halfPlane_bounds {w : ℂ} (hw : ‖w‖ < 1 / 8) :
    |(halfPlane w).1| ≤ 1 / 2 ∧ |((halfPlane w).2 - 9) / 4| ≤ 1 / 2 := by
  have hre := abs_le.1 ((abs_re_le_norm w).trans hw.le)
  have him := abs_le.1 ((abs_im_le_norm w).trans hw.le)
  have ha : 0 < 1 - w.re := by linarith
  have hN : 0 < (1 - w.re) * (1 - w.re) + w.im * w.im := by nlinarith [sq_nonneg w.im]
  have h1 : (halfPlane w).1 = w.im / (1 - w.re) := by
    simp [halfPlane, div_re, div_im, normSq_apply]
    field_simp
  have h2 : ((halfPlane w).2 - 9) / 4 =
      1 - ((1 - w.re) * (1 - w.re) + w.im * w.im) / (1 - w.re) := by
    simp [halfPlane, div_re, normSq_apply]
    field_simp
  rw [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ ha]
      nlinarith
    · rw [sub_le_comm, le_div_iff₀ ha]
      nlinarith

/-- The coordinate is inverse to the vector of the turn. -/
theorem turnVec_halfPlane {w : ℂ} (hw : ‖w‖ < 1 / 8) :
    turnVec (halfPlane w).1 (halfPlane w).2 = w := by
  obtain ⟨hu, hq⟩ := halfPlane_bounds hw
  set v := 2 / (1 - w) with hv
  have hvre : 0 < v.re := re_two_div_pos hw
  set u := (halfPlane w).1 with hu'
  have hm : twistFactor u = ((-1 : ℝ) + u * I) / (1 + u * I) := by
    rw [twistFactor, switchProfile_of_abs_le hu]
  have hnorm : ‖twistFactor u‖ = 1 := by
    rw [hm, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (shearPoint_ne_zero u)),
      Complex.norm_def, Complex.norm_def]
    simp [normSq_apply]
  have hshare : outerShare (halfPlane w).2 = 1 - 1 / v.re := by
    rw [outerShare, clampProfile_of_abs_le hq, halfPlane, ← hv]
    ring
  have hvu : (1 : ℂ) + u * I = v / (v.re : ℂ) := by
    have : u = v.im / v.re := rfl
    apply Complex.ext <;> simp [this, hvre.ne']
  rw [turnVec, hshare, phase, hnorm, hm, hvu]
  have hv0 : v ≠ 0 := fun e => by simp [e] at hvre
  have hu2 : ((-1 : ℝ) : ℂ) + u * I = v / (v.re : ℂ) - 2 := by
    rw [← hvu]; push_cast; ring
  have hw' : w = 1 - 2 / v := by
    rw [hv, div_div_cancel₀ two_ne_zero]
    ring
  rw [hu2, hw']
  have : (v.re : ℂ) ≠ 0 := ofReal_ne_zero.2 hvre.ne'
  push_cast
  field_simp
  ring

/-- The coordinate is smooth. -/
theorem contDiffAt_halfPlane {w : ℂ} (hw : ‖w‖ < 1 / 8) : ContDiffAt ℝ ∞ halfPlane w := by
  have hne : 1 - w ≠ 0 := fun e => by
    rw [sub_eq_zero] at e; subst e; norm_num at hw
  have hd : ContDiffAt ℝ ∞ (fun x : ℂ => 2 / (1 - x)) w :=
    contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).inv hne)
  have hre := reCLM.contDiff.contDiffAt.comp w hd
  exact ((imCLM.contDiff.contDiffAt.comp w hd).div hre (re_two_div_pos hw).ne').prodMk
    (contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_const.sub (contDiffAt_const.div hre (re_two_div_pos hw).ne'))))

/-- The disc coordinate of the tube, in the small disc where `halfPlane` is a coordinate. -/
def discCoord (w : ℂ) : ℂ := (1 / 8 : ℝ) • OpenPartialHomeomorph.univUnitBall (conj w)

theorem norm_discCoord_lt (w : ℂ) : ‖discCoord w‖ < 1 / 8 := by
  have h := (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (x := conj w) (mem_univ _)
  simp only [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at h
  rw [discCoord, norm_smul]
  norm_num
  linarith

theorem contDiff_discCoord : ContDiff ℝ ∞ discCoord :=
  ContDiff.const_smul _ (OpenPartialHomeomorph.contDiff_univUnitBall.comp conjCLE.contDiff)

/-- The tube around the crossing circle in the window. -/
def tubeCoord (p : ℝ × ℂ) : ℝ × ℂ :=
  ((halfPlane (discCoord p.2)).1,
    (√((halfPlane (discCoord p.2)).2) : ℂ) * exp (p.1 * I))

private theorem halfPlane_snd_bounds (w : ℂ) :
    7 ≤ (halfPlane (discCoord w)).2 ∧ (halfPlane (discCoord w)).2 ≤ 11 := by
  have := abs_le.1 (halfPlane_bounds (norm_discCoord_lt w)).2
  constructor <;> linarith

theorem norm_sq_tubeCoord (p : ℝ × ℂ) :
    ‖(tubeCoord p).2‖ ^ 2 = (halfPlane (discCoord p.2)).2 := by
  rw [tubeCoord, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by linarith [(halfPlane_snd_bounds p.2).1])]

/-- The tube lies in the window, between the strands and the edge. -/
theorem tubeCoord_bounds (p : ℝ × ℂ) :
    |(tubeCoord p).1| ≤ 1 / 2 ∧ 1 < ‖(tubeCoord p).2‖ ∧ ‖(tubeCoord p).2‖ < 4 := by
  have h := halfPlane_snd_bounds p.2
  rw [← norm_sq_tubeCoord] at h
  exact ⟨(halfPlane_bounds (norm_discCoord_lt p.2)).1,
    by nlinarith [norm_nonneg (tubeCoord p).2], by nlinarith [norm_nonneg (tubeCoord p).2]⟩

theorem contDiff_tubeCoord : ContDiff ℝ ∞ tubeCoord := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hd : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => halfPlane (discCoord x.2)) p :=
    ContDiffAt.comp (g := halfPlane) p (contDiffAt_halfPlane (norm_discCoord_lt p.2))
      (contDiff_discCoord.comp contDiff_snd).contDiffAt
  exact hd.fst.prodMk ((ofRealCLM.contDiff.contDiffAt.comp p
    (hd.snd.sqrt (by linarith [(halfPlane_snd_bounds p.2).1]))).mul
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp.contDiffAt)

theorem tubeCoord_periodic (t : ℝ) (w : ℂ) :
    tubeCoord (t + 2 * Real.pi, w) = tubeCoord (t, w) := by
  simp only [tubeCoord]
  push_cast
  rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]

/-- The core of the tube is the crossing circle. -/
theorem tubeCoord_zero (t : ℝ) : tubeCoord (t, 0) = (0, 3 * exp (t * I)) := by
  have h0 : discCoord 0 = 0 := by
    simp [discCoord, OpenPartialHomeomorph.univUnitBall]
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [tubeCoord, halfPlane, h0, h9]

/-- The vector of the turn at a point of the tube. -/
theorem turnVec_tubeCoord (p : ℝ × ℂ) :
    turnVec (tubeCoord p).1 (‖(tubeCoord p).2‖ ^ 2) = discCoord p.2 := by
  rw [norm_sq_tubeCoord]
  exact turnVec_halfPlane (norm_discCoord_lt p.2)

theorem tubeCoord_injective {p p' : ℝ × ℂ} (h : tubeCoord p = tubeCoord p') :
    p.2 = p'.2 ∧ ∃ k : ℤ, p.1 - p'.1 = k * (2 * Real.pi) := by
  have hd : discCoord p.2 = discCoord p'.2 := by
    rw [← turnVec_tubeCoord, h, turnVec_tubeCoord]
  have hw : p.2 = p'.2 := by
    have h1 := smul_right_injective ℂ (show (1 / 8 : ℝ) ≠ 0 by norm_num) hd
    exact (starRingEnd ℂ).injective
      ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).injOn (mem_univ _) (mem_univ _) h1)
  refine ⟨hw, ?_⟩
  have h2 := congrArg Prod.snd h
  simp only [tubeCoord, ← hw] at h2
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (ofReal_ne_zero.2
    (Real.sqrt_pos.2 (by linarith [(halfPlane_snd_bounds p.2).1])).ne') h2)
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  linarith

/-- The derivative of the tube is injective. -/
theorem fderiv_tubeCoord_injective (p : ℝ × ℂ) : Injective (fderiv ℝ tubeCoord p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, b⟩ := v
  have hline : HasDerivAt (fun s : ℝ => p + s • ((a, b) : ℝ × ℂ)) (a, b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b) : ℝ × ℂ)).const_add p
  have hK : HasDerivAt (fun s : ℝ => tubeCoord (p + s • ((a, b) : ℝ × ℂ))) 0 0 := by
    have hF : HasFDerivAt tubeCoord (fderiv ℝ tubeCoord p) (p + (0 : ℝ) • (a, b)) := by
      simpa using (contDiff_tubeCoord.differentiable (by simp) p).hasFDerivAt
    simpa [comp_def, hv] using hF.comp_hasDerivAt (0 : ℝ) hline
  obtain rfl : b = 0 := by
    set e := (OpenPartialHomeomorph.univUnitBall (E := ℂ)) with he
    let G : ℝ × ℂ → ℂ := fun x => conj (e.symm ((8 : ℝ) • turnVec x.1 (‖x.2‖ ^ 2)))
    have hmem : (8 : ℝ) • turnVec (tubeCoord p).1 (‖(tubeCoord p).2‖ ^ 2) ∈ e.target := by
      rw [turnVec_tubeCoord, he, OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff,
        norm_smul]
      norm_num
      linarith [norm_discCoord_lt p.2]
    have hG : ContDiffAt ℝ ∞ G (tubeCoord p) := by
      have hV : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => (8 : ℝ) • turnVec x.1 (‖x.2‖ ^ 2))
          (tubeCoord p) :=
        ((contDiff_turnVec.comp (f := fun x : ℝ × ℂ => (x.1, ‖x.2‖ ^ 2))
          (contDiff_fst.prodMk (contDiff_snd.norm_sq ℝ))).const_smul (8 : ℝ)).contDiffAt
      have hs : ContDiffAt ℝ ∞ e.symm
          ((8 : ℝ) • turnVec (tubeCoord p).1 (‖(tubeCoord p).2‖ ^ 2)) :=
        OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
          (Metric.isOpen_ball.mem_nhds (by rwa [he, OpenPartialHomeomorph.univUnitBall_target] at hmem))
      exact conjCLE.contDiff.contDiffAt.comp (tubeCoord p) (hs.comp (tubeCoord p) hV)
    have hGK : ∀ x, G (tubeCoord x) = x.2 := fun x => by
      simp only [G, turnVec_tubeCoord, discCoord, smul_smul]
      norm_num
      rw [e.left_inv (mem_univ _), conj_conj]
    have h1 : HasDerivAt (fun s : ℝ => G (tubeCoord (p + s • ((a, b) : ℝ × ℂ)))) 0 0 := by
      have hG1 : HasFDerivAt G (fderiv ℝ G (tubeCoord p))
          (tubeCoord (p + (0 : ℝ) • (a, b))) := by
        simpa using (hG.differentiableAt (by simp)).hasFDerivAt
      simpa [comp_def] using hG1.comp_hasDerivAt (0 : ℝ) hK
    simp only [hGK] at h1
    have h2 : HasDerivAt (fun s : ℝ => p.2 + s • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add p.2
    exact h2.unique (by simpa using h1)
  obtain ⟨t, w⟩ := p
  set r := √((halfPlane (discCoord w)).2)
  have hr : (r : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith [(halfPlane_snd_bounds w).1])).ne'
  have h3 : HasDerivAt (fun s : ℝ => (r : ℂ) * exp ((t + s * a : ℝ) * I))
      ((r : ℂ) * (exp (t * I) * ((a : ℂ) * I))) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add t).ofReal_comp.mul_const I).cexp
      |>.const_mul (r : ℂ)
    simpa using this
  have h4 : HasDerivAt (fun s : ℝ => (r : ℂ) * exp ((t + s * a : ℝ) * I)) 0 0 := by
    simpa [comp_def, tubeCoord, r] using
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hK
  have h5 := h3.unique h4
  simp only [mul_eq_zero, hr, exp_ne_zero, I_ne_zero, or_false, false_or, ofReal_eq_zero] at h5
  rw [h5]
  rfl

/-- The twist moves the point at angle `arg w` around the circle back by that angle along it. -/
theorem twist_tubeCoord (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    twist (tubeCoord (t, w)) = tubeCoord (t - arg w, w) := by
  have hn : ‖(tubeCoord (t, w)).2‖ ^ 2 = (halfPlane (discCoord w)).2 := norm_sq_tubeCoord _
  have hd : discCoord w = ((1 / 8 * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * conj w := by
    simp [discCoord, OpenPartialHomeomorph.univUnitBall, Complex.real_smul, mul_assoc]
  have hpos : 0 < 1 / 8 * (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
  have hne : discCoord w ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (ofReal_ne_zero.2 hpos.ne') ((map_ne_zero _).2 hw)
  have hturn : turn (tubeCoord (t, w)).1 (‖(tubeCoord (t, w)).2‖ ^ 2) = exp (-(arg w) * I) := by
    rw [turn, turnVec_tubeCoord, if_neg hne, hd, norm_mul, norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]
    have hc : conj w = (‖w‖ : ℂ) * exp (-(arg w) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
      rw [map_mul, conj_ofReal, ← exp_conj]
      simp
    rw [hc]
    have : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    have := ofReal_ne_zero.2 hpos.ne'
    push_cast at this ⊢
    field_simp
    exact div_self (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
  rw [twist, hturn, hn, shrink, cutoff_of_ge (by linarith [(halfPlane_snd_bounds w).1])]
  refine Prod.ext rfl ?_
  simp only [tubeCoord, mul_zero, sub_zero, ofReal_one, one_mul]
  rw [mul_left_comm, ← exp_add]
  push_cast
  ring_nf

namespace IsBox

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {a b : Fin n} {Φ : ℝ × ℂ → M} (h : IsBox L a b Φ)
include h

/-- The crossing circle has a tube missing the link in which the twist is
`(t, w) ↦ (t - arg w, w)`, the gluing map of a surgery with coefficient `± 1`. -/
theorem exists_twistTube :
    ∃ (C : Knot.Link (𝓡 3) M 1) (T : Knot.Tube C),
      (∀ t : ℝ, C 0 t = Φ (0, 3 * exp (t * I))) ∧ (∀ p, T 0 p = Φ (tubeCoord p)) ∧
      (∀ t w, w ≠ 0 → twistMap Φ (T 0 (t, w)) = T 0 (t - arg w, w)) ∧
      (∀ k s p, L k s ≠ T 0 p) ∧ ∀ k s p, twistMap Φ (L k s) ≠ T 0 p := by
  have := L.isManifold
  have := L.t2Space
  have hw : ∀ p, tubeCoord p ∈ window := fun p =>
    ⟨(tubeCoord_bounds p).1.trans_lt (by norm_num), (tubeCoord_bounds p).2.2.trans (by norm_num)⟩
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => Φ (tubeCoord p) :=
    h.contMDiffOn.comp_contMDiff contDiff_tubeCoord.contMDiff hw
  have hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => Φ (tubeCoord p)) p) := fun p => by
    rw [show (fun p => Φ (tubeCoord p)) = Φ ∘ tubeCoord from rfl, mfderiv_comp p
      ((h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds (hw p))).mdifferentiableAt (by simp))
      (contDiff_tubeCoord.differentiable (by simp) p).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (h.bijective _ (hw p)).1.comp (fderiv_tubeCoord_injective p)
  have hinj : ∀ s t (w w' : ℂ), Φ (tubeCoord (s, w)) = Φ (tubeCoord (t, w')) →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t w w' e =>
    tubeCoord_injective (h.injOn (hw _) (hw _) e)
  obtain ⟨C, hC⟩ : ∃ C : Knot.Link (𝓡 3) M 1, ∀ t, C 0 t = Φ (tubeCoord (t, 0)) := by
    refine ⟨{ toFun := fun _ t => Φ (tubeCoord (t, 0))
              contMDiff' := fun _ =>
                hs.comp (contDiff_id.prodMk contDiff_const).contMDiff
              periodic' := fun _ t => congrArg Φ (tubeCoord_periodic t 0)
              mfderiv_ne_zero' := fun _ t e => ?_
              injective' := fun i j s t e =>
                ⟨Subsingleton.elim i j, (hinj s t 0 0 e).2⟩ }, fun _ => rfl⟩
    have hg : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
    rw [show (fun t : ℝ => Φ (tubeCoord (t, 0))) = (fun p => Φ (tubeCoord p)) ∘ fun t => (t, 0)
      from rfl, mfderiv_comp t (hs.mdifferentiableAt (by simp))
        hg.differentiableAt.mdifferentiableAt] at e
    have h1 := (hd (t, 0)) ((congrArg (fun f => f (1 : ℝ)) e).trans
      (map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => Φ (tubeCoord p)) (t, 0))).symm)
    rw [mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ (fun t : ℝ => ((t, 0) : ℝ × ℂ)) t (1 : ℝ) = 0 := h1
    rw [hg.hasFDerivAt.fderiv] at h2
    simpa using congrArg Prod.fst h2
  refine ⟨C, { toFun := fun _ p => Φ (tubeCoord p)
               contMDiff' := fun _ => ?_
               periodic' := fun _ t w => congrArg Φ (tubeCoord_periodic t w)
               mfderiv_injective' := fun _ p => ?_
               injective' := fun i j s t w w' e => ⟨Subsingleton.elim i j, hinj s t w w' e⟩
               core' := fun i t => by rw [Subsingleton.elim i 0]; exact (hC t).symm },
    fun t => (hC t).trans (congrArg Φ (tubeCoord_zero t)), fun _ => rfl, fun t w hw0 => ?_,
    fun k s p e => ?_, fun k s p e => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hs
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hd p
  · show twistMap Φ (Φ (tubeCoord (t, w))) = Φ (tubeCoord (t - arg w, w))
    rw [h.twistMap_apply (hw _), twist_tubeCoord t hw0]
  · rcases h.inter k s _ (hw p) e with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      linarith [(tubeCoord_bounds p).2.1, congrArg norm h2, norm_one (α := ℂ), norm_neg (1 : ℂ)]
  · obtain ⟨y, hy⟩ := twist_surjective (tubeCoord p)
    have hyw : y ∈ window := twist_mem_window_iff.1 (hy ▸ hw p)
    have e' : L k s = Φ y := h.bijective_twistMap.1
      (e.trans (by rw [h.twistMap_apply hyw, hy]))
    have hn : ‖(tubeCoord p).2‖ ≤ ‖y.2‖ := hy ▸ norm_twist_le y
    rcases h.inter k s _ hyw e' with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      linarith [(tubeCoord_bounds p).2.1, congrArg norm h2, norm_one (α := ℂ), norm_neg (1 : ℂ)]

end IsBox

end Kirby.CrossingCircle

end
