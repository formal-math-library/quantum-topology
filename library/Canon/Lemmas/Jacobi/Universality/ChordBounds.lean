/-
The density of one chord on a curve and the bounds on it near the diagonal.
-/
import Canon.Lemmas.Jacobi.Universality.Circle
import Canon.Lemmas.Jacobi.Universality.Localisation
import Canon.Lemmas.Jacobi.Invariance.Closed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The density of one chord

The density of the diagram with one chord on a curve `γ` is the solid angle form of the chord on
the two velocities, symmetric in the two legs.  Near the diagonal it is bounded by the smaller of
the inverse radius and the inverse chord for a curve that differs from a fixed one along a fixed
direction only.

## Main results

* `Jacobi.Universality.knotConfigurationDensity_singleChord`: the density of one chord.
* `Jacobi.Universality.abs_chordDensity_le_far`: chords that are not short.
* `Jacobi.Universality.abs_chordDensity_le_short`: short chords of a pushed curve.
* `Jacobi.Universality.setIntegral_period_inter`: integrals over an arc of the circle.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Manifold Filter Set
open Jacobi.Convergence (tripleDet)
open scoped Topology ContDiff

noncomputable section

namespace Jacobi.Universality

variable {γ : ℝ → Space}

/-- The density of the chord from the parameter `u` to the parameter `v`. -/
def chordDensity (γ : ℝ → Space) (u v : ℝ) : ℝ :=
  solidAngleForm (γ v - γ u) ![deriv γ v, deriv γ u]

theorem chordDensity_eq (γ : ℝ → Space) (u v : ℝ) :
    chordDensity γ u v = tripleDet (γ v - γ u) (deriv γ v) (deriv γ u) /
      (4 * Real.pi * ‖γ v - γ u‖ ^ 3) :=
  Convergence.solidAngleForm_eq _ _ _

/-- The density of a chord does not depend on the order of its ends. -/
theorem chordDensity_comm (γ : ℝ → Space) (u v : ℝ) :
    chordDensity γ u v = chordDensity γ v u := by
  rw [chordDensity_eq, chordDensity_eq, norm_sub_rev (γ u)]
  simp only [tripleDet, PiLp.sub_apply]
  ring

/-- The density of the diagram with one chord. -/
theorem knotConfigurationDensity_singleChord (γ : ℝ → Space)
    (c : (Fin 2 → ℝ) × (Fin 0 → Space)) :
    Diagram.singleChord.knotConfigurationDensity Diagram.singleChord.edgeTails γ c =
      chordDensity γ (c.1 0) (c.1 1) := by
  have hT : Diagram.edgeTails Diagram.singleChord = {Sum.inr 0} := by
    unfold Diagram.singleChord; decide
  have hu : (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 2)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1)} := by decide
  have hne : (1 : Equiv.Perm (HalfEdge (Fin 0) (Fin 2))) ≠
      Equiv.swap (Sum.inr 0) (Sum.inr 1) := by decide
  rw [Diagram.knotConfigurationDensity, Diagram.directionFormValue, hT, hu, Finset.sum_pair hne,
    chordDensity_eq]
  simp [Diagram.singleChord, Diagram.knotPosition, Diagram.knotCoordinateVector,
    Diagram.vertexOf, Convergence.solidAngleForm_eq]
  simp only [tripleDet, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply]
  ring

/-- Whole turns do not change the density. -/
theorem chordDensity_add_turns (hper : Function.Periodic γ (2 * Real.pi)) (u v : ℝ) (m : ℤ) :
    chordDensity γ u (v + m * (2 * Real.pi)) = chordDensity γ u v := by
  have hd : Function.Periodic (deriv γ) (2 * Real.pi) := fun x => by
    rw [← deriv_comp_add_const, funext hper]
  rw [chordDensity, chordDensity, periodic_apply_add_turns hper, periodic_apply_add_turns hd]

theorem measurable_chordDensity (hγ : ContDiff ℝ ∞ γ) :
    Measurable fun z : ℝ × ℝ => chordDensity γ z.1 z.2 := by
  have h0 : Continuous γ := hγ.continuous
  have h1 : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hG : Continuous fun z : ℝ × ℝ => γ z.2 - γ z.1 := by fun_prop
  simp only [chordDensity_eq]
  refine Measurable.div (Continuous.measurable ?_) (by fun_prop)
  simp only [tripleDet]
  fun_prop

theorem abs_tripleDet_le (y u v : Space) : |tripleDet y u v| ≤ ‖y‖ * ‖u‖ * ‖v‖ := by
  have : Fact (Module.finrank ℝ Space = 3) := ⟨finrank_euclideanSpace_fin⟩
  have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation).abs_volumeForm_apply_le
    ![y, u, v]
  have e : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm ![y, u, v] =
      tripleDet y u v := by
    rw [← Convergence.spaceVolume_eq_tripleDet]
    rfl
  rw [e] at h
  simpa [Fin.prod_univ_three] using h

/-- The bound on a chord of length at least `δ`. -/
theorem abs_chordDensity_le_far {u v C δ : ℝ} (hC : ∀ t, ‖deriv γ t‖ ≤ C) (hδ : 0 < δ)
    (h : δ ≤ ‖γ v - γ u‖) : |chordDensity γ u v| ≤ C ^ 2 / δ ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC u)
  have hn : 0 < ‖γ v - γ u‖ := hδ.trans_le h
  have h4 : 1 ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  rw [chordDensity_eq, abs_div,
    abs_of_pos (a := 4 * Real.pi * ‖γ v - γ u‖ ^ 3) (by positivity)]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).2 ?_
  calc |tripleDet (γ v - γ u) (deriv γ v) (deriv γ u)| * δ ^ 2
      ≤ (‖γ v - γ u‖ * C * C) * ‖γ v - γ u‖ ^ 2 := by
        refine mul_le_mul ((abs_tripleDet_le _ _ _).trans ?_) (pow_le_pow_left₀ hδ.le h 2)
          (by positivity) (by positivity)
        gcongr <;> exact hC _
    _ = C ^ 2 * (1 * ‖γ v - γ u‖ ^ 3) := by ring
    _ ≤ _ := by gcongr

/-- A map with bounded second derivative is close to its tangent and its derivative is
Lipschitz. -/
theorem norm_taylor_le {g : ℝ → Space} (hg : ContDiff ℝ ∞ g) {L : ℝ}
    (hL : ∀ x, ‖deriv (deriv g) x‖ ≤ L) (u v : ℝ) :
    ‖g v - g u - (v - u) • deriv g u‖ ≤ L * |v - u| ^ 2 ∧
      ‖deriv g v - deriv g u‖ ≤ L * |v - u| := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp)
  have hlip : ∀ a b, ‖deriv g b - deriv g a‖ ≤ L * |b - a| := fun a b => by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (f := deriv g) (fun x _ => hd2 x) (fun x _ => hL x) (mem_univ a) (mem_univ b)
  refine ⟨?_, hlip u v⟩
  have hφ : ∀ x, HasDerivAt (fun x => g x - x • deriv g u) (deriv g x - deriv g u) x := fun x =>
    ((hd x).hasDerivAt.sub ((hasDerivAt_id x).smul_const (deriv g u))).congr_deriv (by simp)
  have h := (convex_uIcc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => g x - x • deriv g u) (C := L * |v - u|)
    (fun x _ => (hφ x).hasDerivWithinAt)
    (fun x hx => (hlip u x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx)
      ((norm_nonneg _).trans (hL u)))) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs] at h
  calc ‖g v - g u - (v - u) • deriv g u‖
      = ‖(g v - v • deriv g u) - (g u - u • deriv g u)‖ := by rw [sub_smul]; congr 1; abel
    _ ≤ L * |v - u| * |v - u| := h
    _ = _ := by ring

/-- A determinant with two arguments close to the third. -/
theorem tripleDet_split (W R S e : Space) (d α β : ℝ) :
    tripleDet (d • W + (R + α • e)) (W + (S + β • e)) W =
      tripleDet R (S + β • e) W + tripleDet (α • e) S W := by
  simp only [tripleDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Short chords of a curve `γ` that differs from `κ` along `e` only: the density is bounded by
`K (1 + 1 / r)` and by `K (1 + 1 / d)`, where `C / r` bounds the second derivative. -/
theorem abs_chordDensity_le_short {κ : ℝ → Space} {e : Space} {h : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hh : ContDiff ℝ ∞ h) (hγ : γ = fun t => κ t + h t • e)
    {M C r : ℝ} (hM : ∀ x, ‖deriv (deriv κ) x‖ ≤ M) (hC : 1 ≤ C) (hr : 0 < r)
    (hspeed : ∀ t, ‖deriv γ t‖ ≤ C) (hcurv : ∀ t, ‖deriv (deriv γ) t‖ ≤ C / r) {u v : ℝ}
    (hshort : |v - u| ≤ C * ‖γ v - γ u‖) :
    |chordDensity γ u v| ≤ 4 * C ^ 5 * M * (1 + M) * (1 + 1 / r) ∧
      (u ≠ v → |chordDensity γ u v| ≤ 4 * C ^ 5 * M * (1 + M) * (1 + 1 / |v - u|)) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rcases eq_or_ne u v with rfl | hne
  · refine ⟨?_, fun h => absurd rfl h⟩
    rw [chordDensity_eq, sub_self, norm_zero]
    simp
    positivity
  set d := |v - u| with hd_def
  have hd : 0 < d := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  have hγs : ContDiff ℝ ∞ γ := hγ ▸ hκ.add (hh.smul contDiff_const)
  have hderiv : ∀ x, deriv γ x = deriv κ x + deriv h x • e := fun x => by
    subst hγ
    exact ((hκ.differentiable (by simp) x).hasDerivAt.add
      ((hh.differentiable (by simp) x).hasDerivAt.smul_const e)).deriv
  set G := γ v - γ u with hG
  set W := deriv γ u with hW
  set R := κ v - κ u - (v - u) • deriv κ u with hR
  set S := deriv κ v - deriv κ u with hS
  set α := h v - h u - (v - u) * deriv h u with hα
  set β := deriv h v - deriv h u with hβ
  have e1 : G = (v - u) • W + (R + α • e) := by
    rw [hW, hderiv, hG, hγ, hR, hα]
    simp only [smul_add, sub_smul, smul_smul]
    abel
  have e2 : deriv γ v = W + (S + β • e) := by
    rw [hW, hderiv, hderiv, hS, hβ, sub_smul]
    abel
  obtain ⟨hR1, hS1⟩ := norm_taylor_le hκ hM u v
  obtain ⟨hγ1, hγ2⟩ := norm_taylor_le hγs hcurv u v
  have hγ1' : ‖R + α • e‖ ≤ C / r * d ^ 2 := by
    refine le_of_eq_of_le ?_ hγ1
    rw [← hG, e1, ← hW]
    congr 1
    abel
  have hGle : ‖G‖ ≤ C * d := by
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := γ)
      (fun x _ => hγs.differentiable (by simp) x) (fun x _ => hspeed x) (mem_univ u) (mem_univ v)
    rwa [Real.norm_eq_abs] at hmv
  have hγ1'' : ‖R + α • e‖ ≤ 2 * C * d := by
    have : R + α • e = G - (v - u) • W := by rw [e1]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ← hd_def]
    nlinarith [hspeed u]
  have hT : ‖S + β • e‖ ≤ C / r * d := by
    refine le_of_eq_of_le ?_ hγ2
    rw [e2]
    congr 1
    rw [hW]
    abel
  have hT' : ‖S + β • e‖ ≤ 2 * C := by
    have : S + β • e = deriv γ v - W := by rw [e2]; abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith [hspeed u, hspeed v])
  have hαe : ‖α • e‖ ≤ ‖R + α • e‖ + M * d ^ 2 := by
    calc ‖α • e‖ = ‖(R + α • e) - R‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖R + α • e‖ + ‖R‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hdet : |tripleDet G (deriv γ v) W| ≤
      C * (M * d) * (d * ‖S + β • e‖ + (‖R + α • e‖ + M * d ^ 2)) := by
    rw [e1, e2, tripleDet_split]
    refine (abs_add_le _ _).trans (le_of_le_of_eq (add_le_add ((abs_tripleDet_le _ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hR1 (norm_nonneg _)) (hspeed u) (norm_nonneg _)
        (by positivity))) ((abs_tripleDet_le _ _ _).trans
      (mul_le_mul (mul_le_mul hαe hS1 (norm_nonneg _) ((norm_nonneg _).trans hαe)) (hspeed u)
        (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hαe) (by positivity))))) ?_)
    ring
  have hGd : d ≤ C * ‖G‖ := hshort
  have hGpos : 0 < ‖G‖ := pos_of_mul_pos_right (hd.trans_le hGd) hC0.le
  have hf : |chordDensity γ u v| * d ^ 3 ≤
      C ^ 4 * (M * d) * (d * ‖S + β • e‖ + (‖R + α • e‖ + M * d ^ 2)) := by
    have h4 : 1 ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
    rw [chordDensity_eq, abs_div, abs_of_pos (a := 4 * Real.pi * ‖G‖ ^ 3) (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc |tripleDet G (deriv γ v) W| * d ^ 3
        ≤ (C * (M * d) * (d * ‖S + β • e‖ + (‖R + α • e‖ + M * d ^ 2))) * (C * ‖G‖) ^ 3 :=
          mul_le_mul hdet (pow_le_pow_left₀ hd.le hGd 3) (by positivity) (by positivity)
      _ = (C ^ 4 * (M * d) * (d * ‖S + β • e‖ + (‖R + α • e‖ + M * d ^ 2))) *
          (1 * ‖G‖ ^ 3) := by ring
      _ ≤ _ := by gcongr
  have hKd : 0 ≤ C ^ 4 * M := by positivity
  refine ⟨?_, fun _ => ?_⟩
  · refine le_of_mul_le_mul_right (hf.trans ?_) (pow_pos hd 3)
    calc C ^ 4 * (M * d) * (d * ‖S + β • e‖ + (‖R + α • e‖ + M * d ^ 2))
        ≤ C ^ 4 * (M * d) * (d * (C / r * d) + (C / r * d ^ 2 + M * d ^ 2)) := by gcongr
      _ = C ^ 4 * M * (2 * C * (1 / r) + M) * d ^ 3 := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1r : 0 ≤ 1 / r := by positivity
        have : C ^ 4 * M * (2 * C * (1 / r) + M) ≤ C ^ 4 * M * (4 * C * (1 + M) * (1 + 1 / r)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKd
          nlinarith [mul_nonneg hM0 h1r, mul_nonneg (mul_nonneg hC0.le hM0) h1r]
        linarith
  · refine le_of_mul_le_mul_right (hf.trans ?_) (pow_pos hd 3)
    calc C ^ 4 * (M * d) * (d * ‖S + β • e‖ + (‖R + α • e‖ + M * d ^ 2))
        ≤ C ^ 4 * (M * d) * (d * (2 * C) + (2 * C * d + M * d ^ 2)) := by gcongr
      _ = C ^ 4 * M * (4 * C * (1 / d) + M) * d ^ 3 := by field_simp; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1r : 0 ≤ 1 / d := by positivity
        have : C ^ 4 * M * (4 * C * (1 / d) + M) ≤ C ^ 4 * M * (4 * C * (1 + M) * (1 + 1 / d)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKd
          nlinarith [mul_nonneg hM0 h1r, mul_nonneg (mul_nonneg hC0.le hM0) h1r]
        linarith

/-- Within half a turn the distance on the circle is the difference. -/
theorem circleDist_eq_abs {u v : ℝ} (h : |u - v| ≤ Real.pi) : circleDist u v = |u - v| := by
  refine (AddCircle.norm_coe_eq_abs_iff _ (by positivity)).2 ?_
  rw [abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
  linarith

/-- The integral of a periodic function over the part of the period near `c` on the circle. -/
theorem setIntegral_period_inter {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) {c ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.pi) :
    ∫ v in Ico 0 (2 * Real.pi) ∩ {v | circleDist v c ≤ ρ}, f v =
      ∫ v in (c - ρ)..(c + ρ), f v := by
  set S := {v : ℝ | circleDist v c ≤ ρ} with hS
  have hSm : MeasurableSet S :=
    (isClosed_le (continuous_circleDist c) continuous_const).measurableSet
  have hper : Function.Periodic (S.indicator f) (2 * Real.pi) := fun v => by
    have h1 : circleDist (v + 2 * Real.pi) c = circleDist v c := by
      simpa using circleDist_add_turns v c 1
    simp only [indicator, hS, mem_ofPred_eq, h1, hf v]
  have hIoc : Ioc (c - Real.pi) (c + Real.pi) ∩ S = Icc (c - ρ) (c + ρ) := by
    ext v
    simp only [hS, mem_inter_iff, mem_Ioc, mem_Icc, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [circleDist_eq_abs (abs_le.2 ⟨by linarith, by linarith⟩), abs_le] at h3
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rw [circleDist_eq_abs (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  calc ∫ v in Ico 0 (2 * Real.pi) ∩ S, f v
      = ∫ v in Ico 0 (2 * Real.pi), S.indicator f v := (setIntegral_indicator hSm).symm
    _ = ∫ v in (0 : ℝ)..0 + 2 * Real.pi, S.indicator f v := by
        rw [zero_add, intervalIntegral.integral_of_le (by positivity),
          integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    _ = ∫ v in (c - Real.pi)..(c - Real.pi) + 2 * Real.pi, S.indicator f v :=
        hper.intervalIntegral_add_eq 0 _
    _ = ∫ v in Ioc (c - Real.pi) (c + Real.pi), S.indicator f v := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        ring_nf
    _ = ∫ v in Icc (c - ρ) (c + ρ), f v := by rw [setIntegral_indicator hSm, hIoc]
    _ = _ := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

end Jacobi.Universality
