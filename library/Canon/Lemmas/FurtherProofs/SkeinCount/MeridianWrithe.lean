/-
The writhe of a link in the thickened annulus together with a meridian circle.
-/
import Canon.Lemmas.Analysis.GaussLinking.ArcLinking
import Canon.Lemmas.Homfly.Writhe.Basic
import Canon.Lemmas.FurtherProofs.SkeinCount.Meridian

/-!
# The writhe of a link with a meridian

## Main results

* `Homfly.Writhe.writhe_snoc`: a component with parallel in its plane adds to the writhe twice its
  linking number with the other components.
* `Homfly.Writhe.IsFramed.snoc_meridian`: framed curves with a circle through the axis.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter Topology GaussLinking SkeinCount
open Knot (coords3 coords3_apply)
open scoped ContDiff Real

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {c v : Fin n → ℝ → R3} {γ f : ℝ → R3}

/-- The writhe of framed curves with one more component, whose parallels on both sides are not
linked with each other. -/
theorem writhe_snoc (h : IsFramed c v) (h' : IsFramed (Fin.snoc c γ) (Fin.snoc v f)) {l : Fin n → ℤ}
    (hl : ∀ i, gaussLinking 1 (fun t => coords3 (c i t)) (fun t => coords3 (γ t)) = 4 * π * l i)
    (h0 : ∀ ε : ℝ, gaussLinking 1 (fun t => coords3 (γ t + -ε • f t))
      (fun t => coords3 (γ t + ε • f t)) = 0) :
    writhe (Fin.snoc c γ) (Fin.snoc v f) = writhe c v + 2 * ∑ i, l i := by
  obtain ⟨ε₀, hε₀, hne⟩ := h'.exists_pos_sideCurve_eq
  have hs : ∀ a (i : Fin n), sideCurve (Fin.snoc c γ) (Fin.snoc v f) a i.castSucc =
      sideCurve c v a i := fun a i => by
    funext t
    simp [sideCurve]
  have hlast : ∀ a, sideCurve (Fin.snoc c γ) (Fin.snoc v f) a (Fin.last n) =
      fun t => coords3 (γ t + a • f t) := fun a => by
    funext t
    simp [sideCurve]
  have hjoint : ∀ (b : ℝ) i, ContDiff ℝ 2 fun p : ℝ × ℝ =>
      sideCurve (Fin.snoc c γ) (Fin.snoc v f) (b * p.1) i p.2 := fun b i =>
    coords3.contDiff.comp ((((h'.contDiff i).of_le (by norm_cast)).comp contDiff_snd).add
      ((contDiff_const.mul contDiff_fst).smul
        (((h'.contDiff_field i).of_le (by norm_cast)).comp contDiff_snd)))
  have key : ∀ ε ∈ Ioc 0 ε₀, ∀ i j : Fin (n + 1), i ≠ j →
      gaussLinking 1 (sideCurve (Fin.snoc c γ) (Fin.snoc v f) (-ε) i)
          (sideCurve (Fin.snoc c γ) (Fin.snoc v f) ε j) =
        gaussLinking 1 (fun t => coords3 ((Fin.snoc c γ : Fin (n + 1) → ℝ → R3) i t))
          fun t => coords3 ((Fin.snoc c γ : Fin (n + 1) → ℝ → R3) j t) := fun ε hε i j hij => by
    have h1 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1) (u := ε) (u' := 0)
      (c₁ := fun u => sideCurve (Fin.snoc c γ) (Fin.snoc v f) (-1 * u) i)
      (c₂ := fun u => sideCurve (Fin.snoc c γ) (Fin.snoc v f) (1 * u) j) (hjoint (-1) i)
      (hjoint 1 j) (fun u => h'.periodic_sideCurve _ i) (fun u => h'.periodic_sideCurve _ j)
      fun u hu s t e => by
        rw [uIcc_of_ge hε.1.le] at hu
        have hu' : |u| ≤ ε₀ := by rw [abs_of_nonneg hu.1]; exact hu.2.trans hε.2
        exact hij (hne _ _ (by simpa using hu') (by simpa using hu') i j s t e).1
    have hz : ∀ k, sideCurve (Fin.snoc c γ) (Fin.snoc v f) 0 k =
        fun t => coords3 ((Fin.snoc c γ : Fin (n + 1) → ℝ → R3) k t) := fun k => by
      funext t
      simp [sideCurve]
    simpa [hz] using h1
  have hl' : ∀ i, gaussLinking 1 (fun t => coords3 (γ t)) (fun t => coords3 (c i t)) =
      4 * π * l i := fun i => by
    have hc : ∀ j, ContDiff ℝ 1 fun t => coords3 ((Fin.snoc c γ : Fin (n + 1) → ℝ → R3) j t) :=
      fun j => coords3.contDiff.comp ((h'.contDiff j).of_le (by norm_cast))
    have h1 := gaussLinking_symm zero_le_one (hc (Fin.last n)) (hc i.castSucc) fun s t e =>
      (Fin.castSucc_lt_last i).ne' (h'.inj _ _ s t (Knot.coords3_injective e)).1
    simpa [hl] using h1
  apply writhe_eq
  filter_upwards [h.eventually_bandLinking, Ioc_mem_nhdsGT hε₀] with ε he hε
  have h1 : ∀ i : Fin n, gaussLinking 1 (sideCurve c v (-ε) i) (fun t => coords3 (γ t + ε • f t)) =
      4 * π * l i := fun i => by
    simpa [hs, hlast, hl] using key ε hε i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne
  have h2 : ∀ i : Fin n, gaussLinking 1 (fun t => coords3 (γ t + -ε • f t)) (sideCurve c v ε i) =
      4 * π * l i := fun i => by
    simpa [hs, hlast, hl'] using key ε hε (Fin.last n) i.castSucc (Fin.castSucc_lt_last i).ne'
  rw [bandLinking] at he ⊢
  simp only [Fin.sum_univ_castSucc, hs, hlast, h0, h1, h2, Finset.sum_add_distrib, he,
    ← Finset.mul_sum]
  push_cast
  ring

/-- The field along the circle through the axis that points away from its centre. -/
def meridianField (t : ℝ) : R3 :=
  !₂[Real.cos (2 * π * t), 0, Real.sin (2 * π * t)]

/-- The velocity of the circle through the axis. -/
theorem hasDerivAt_meridian (r t : ℝ) : HasDerivAt (meridian r)
    !₂[r * (-Real.sin (2 * π * t) * (2 * π)), 0, r * (Real.cos (2 * π * t) * (2 * π))] t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  exacts [(h.cos.const_add 1).const_mul r, hasDerivAt_const t 0, h.sin.const_mul r]

/-- Framed curves with a disjoint circle through the axis are framed. -/
theorem IsFramed.snoc_meridian (h : IsFramed c v) {r : ℝ} (hr : 0 < r)
    (hout : ∀ i s t, c i s ≠ meridian r t) :
    IsFramed (Fin.snoc c (meridian r)) (Fin.snoc v meridianField) := by
  have hm : ContDiff ℝ ∞ (meridian r) := by
    unfold meridian
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  have hf : ContDiff ℝ ∞ meridianField := by
    unfold meridianField
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j s t e => ?_, fun i t => ?_⟩
  · induction i using Fin.lastCases <;> simp [hm, h.contDiff]
  · induction i using Fin.lastCases <;> simp [hf, h.contDiff_field]
  · induction i using Fin.lastCases
    · simpa using periodic_meridian r
    · simpa using h.periodic _
  · induction i using Fin.lastCases
    · intro u
      simp [meridianField, mul_add]
    · simpa using h.periodic_field _
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last] at e
        have h0 := congrArg (fun p : R3 => p 0) e
        have h2 := congrArg (fun p : R3 => p 2) e
        simp only [meridian, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at h0 h2
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
          (add_left_cancel (mul_left_cancel₀ hr.ne' h0)) (mul_left_cancel₀ hr.ne' h2))
        exact ⟨rfl, k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
        exact absurd e.symm (hout j t s)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
        exact absurd e (hout i s t)
      | cast j =>
        simp only [Fin.snoc_castSucc] at e
        obtain ⟨rfl, hk⟩ := h.inj i j s t e
        exact ⟨rfl, hk⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, (hasDerivAt_meridian r t).deriv]
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h0 := congrArg (fun p : R3 => p 0) hab
      have h2 := congrArg (fun p : R3 => p 2) hab
      simp [meridianField] at h0 h2
      have hs := Real.sin_sq_add_cos_sq (2 * π * t)
      have hb : b = 0 := by
        linear_combination Real.cos (2 * π * t) * h0 + Real.sin (2 * π * t) * h2 - b * hs
      have ha : a * (r * (2 * π)) = 0 := by
        linear_combination Real.cos (2 * π * t) * h2 - Real.sin (2 * π * t) * h0 -
          a * (r * (2 * π)) * hs
      exact ⟨(mul_eq_zero.1 ha).resolve_right (by positivity), hb⟩
    | cast i => simpa using h.indep i t

/-- The parallels of the circle in its plane are not linked. -/
theorem gaussLinking_meridianField (r a b : ℝ) :
    gaussLinking 1 (fun t => coords3 (meridian r t + a • meridianField t))
      (fun t => coords3 (meridian r t + b • meridianField t)) = 0 := by
  have h : ∀ a t : ℝ, (coords3 (meridian r t + a • meridianField t)).2.1 = 0 := fun a t => by
    simp [coords3_apply, meridian, meridianField]
  have h' : ∀ s t, gaussIntegrand (deriv (fun t => coords3 (meridian r t + a • meridianField t)) s)
      (deriv (fun t => coords3 (meridian r t + b • meridianField t)) t)
      (coords3 (meridian r s + a • meridianField s) -
        coords3 (meridian r t + b • meridianField t)) = 0 := fun s t => by
    rw [gaussIntegrand, det3, deriv_snd_fst_eq_zero (h a), deriv_snd_fst_eq_zero (h b),
      Prod.snd_sub, Prod.fst_sub, h, h]
    simp
  simp only [gaussLinking, h', intervalIntegral.integral_zero]

end Homfly.Writhe
