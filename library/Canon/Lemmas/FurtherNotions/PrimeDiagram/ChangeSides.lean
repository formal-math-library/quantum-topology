/-
Smooth Jordan curves: a regular parametrisation, and curves that cross from one side to the other.
-/
import Canon.Lemmas.Jordan.SmoothDisc
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Curves that cross a smooth Jordan curve

A smooth Jordan curve is a regular closed curve, and a curve that crosses it transversally passes
from one side of it to the other.  Hence no closed curve crosses it in one point only.

## Main results

* `FurtherNotions.PrimeDiagram.exists_regular_param`: the parametrisation.
* `FurtherNotions.PrimeDiagram.eventually_change_sides`: a transversal curve changes the side.
* `FurtherNotions.PrimeDiagram.exists_mem_Ioo_mem_range`: a closed curve that crosses meets again.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.PrimeDiagram

variable {γ : Circle → ℂ}

/-- A smooth Jordan curve has a regular parametrisation. -/
theorem exists_regular_param (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ Function.Periodic c (2 * Real.pi) ∧ (∀ t, deriv c t ≠ 0) ∧
      (∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ range c = range γ := by
  obtain ⟨β, O, hβ, -, hBO, hβi, hβd, hsph, -, -⟩ := PlaneCurve.exists_smoothDisc hγ hinj hsm
  have hS : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
  have hO : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ O := fun t =>
    hBO (sphere_subset_closedBall (hS t))
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => β (Complex.exp (t * Complex.I)))
      (fderiv ℝ β (Complex.exp (t * Complex.I)) (Complex.exp (t * Complex.I) * Complex.I)) t :=
    fun t => (hβ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp)
  refine ⟨fun t => β (Complex.exp (t * Complex.I)), hβ.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp, fun t => ?_,
    fun t => ?_, fun s t h => ?_, ?_⟩
  · dsimp only
    congr 1
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    simp
  · rw [(hd t).deriv]
    exact (map_ne_zero_iff _ (hβd _ (hO t))).2
      (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hβi (hO s) (hO t) h)
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · rw [← hsph]
    refine Subset.antisymm (range_subset_iff.2 fun t => mem_image_of_mem β (hS t)) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨Complex.arg z, congrArg β ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at this

/-- A linear form that vanishes on one vector of a basis of the plane does not vanish on the other
one. -/
theorem apply_ne_zero_of_linearIndependent {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b]) (hb : L b = 0) : L a ≠ 0 := by
  intro ha
  refine hL (ContinuousLinearMap.coe_injective (LinearMap.ext_on_range
    (hab.span_eq_top_of_card_eq_finrank' (by simp [Complex.finrank_real_complex])) fun i => ?_))
  fin_cases i
  exacts [ha, hb]

/-- What holds near a number holds at the two numbers at a small distance from it. -/
theorem eventually_sub_and_add {p : ℝ → Prop} {t : ℝ} (h : ∀ᶠ x in 𝓝 t, p x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), p (t - δ) ∧ p (t + δ) :=
  ((((continuous_const.sub continuous_id).tendsto' 0 t (sub_zero t)).eventually h).and
    (((continuous_const.add continuous_id).tendsto' 0 t (add_zero t)).eventually h)).filter_mono
      nhdsWithin_le_nhds

/-- A function with a simple zero changes its sign there. -/
theorem eventually_change_sign {G : ℝ → ℝ} {t : ℝ} (h0 : G t = 0) (hd : deriv G t ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), G (t - δ) ≠ 0 ∧ G (t + δ) ≠ 0 ∧ ¬ (G (t - δ) < 0 ↔ G (t + δ) < 0) := by
  rcases hd.lt_or_gt with hd | hd
  · filter_upwards [eventually_sub_and_add (eventually_nhdsWithin_sign_eq_of_deriv_neg hd h0),
      self_mem_nhdsWithin] with δ ⟨e1, e2⟩ hδ
    rw [sub_sub_cancel, sign_pos (mem_Ioi.1 hδ), sign_eq_one_iff] at e1
    rw [sub_add_cancel_left, sign_neg (neg_neg_of_pos hδ), sign_eq_neg_one_iff] at e2
    exact ⟨e1.ne', e2.ne, fun h => (h.2 e2).not_gt e1⟩
  · filter_upwards [eventually_sub_and_add (eventually_nhdsWithin_sign_eq_of_deriv_pos hd h0),
      self_mem_nhdsWithin] with δ ⟨e1, e2⟩ hδ
    rw [sub_sub_cancel_left, sign_neg (neg_neg_of_pos hδ), sign_eq_neg_one_iff] at e1
    rw [add_sub_cancel_left, sign_pos (mem_Ioi.1 hδ), sign_eq_one_iff] at e2
    exact ⟨e1.ne, e2.ne', fun h => (h.1 e1).not_gt e2⟩

/-- **A curve that crosses a smooth Jordan curve changes the side.** -/
theorem eventually_change_sides (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) {c : ℝ → ℂ} (hc : ∀ s, c s ∈ range γ)
    {s : ℝ} (hcs : DifferentiableAt ℝ c s) {u : ℝ → ℂ} {t : ℝ} (hut : DifferentiableAt ℝ u t)
    (h : u t = c s) (hli : LinearIndependent ℝ ![deriv u t, deriv c s]) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), u (t - δ) ∉ range γ ∧ u (t + δ) ∉ range γ ∧
      ¬ (u (t - δ) ∈ Jordan.inside (range γ) ↔ u (t + δ) ∈ Jordan.inside (range γ)) := by
  obtain ⟨W, g, hW, hJW, hg, hzero, hneg, hpos, hdg⟩ :=
    PlaneCurve.exists_definingFunction hγ hinj hsm
  have hdiff : ∀ z, HasFDerivAt g (fderiv ℝ g z) z := fun z =>
    (hg.differentiable (by simp) z).hasFDerivAt
  have h0 : fderiv ℝ g (c s) (deriv c s) = 0 := by
    have h1 := (hdiff (c s)).comp_hasDerivAt s hcs.hasDerivAt
    have h2 : g ∘ c = fun _ => 0 := funext fun s => (hzero _ (hJW (.inr (hc s)))).2 (hc s)
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const s 0)
  have hne : fderiv ℝ g (u t) (deriv u t) ≠ 0 := by
    rw [h]
    exact apply_ne_zero_of_linearIndependent (hdg _ (hc s)) hli h0
  have hgu : HasDerivAt (fun τ => g (u τ)) (fderiv ℝ g (u t) (deriv u t)) t :=
    (hdiff (u t)).comp_hasDerivAt t hut.hasDerivAt
  have hgt : g (u t) = 0 := by
    rw [h]
    exact (hzero _ (hJW (.inr (hc s)))).2 (hc s)
  have hin : ∀ z ∈ W, (z ∈ Jordan.inside (range γ) ↔ g z < 0) := fun z hz =>
    ⟨hneg z, fun hlt => by_contra fun h => (hpos z hz h).not_gt hlt⟩
  have huW : ∀ᶠ x in 𝓝 t, u x ∈ W := hut.continuousAt.eventually
    (hW.mem_nhds (hJW (.inr (h ▸ hc s))))
  filter_upwards [eventually_change_sign (G := fun τ => g (u τ)) hgt (hgu.deriv ▸ hne),
    eventually_sub_and_add huW] with δ hδ ⟨e1, e2⟩
  rw [hin _ e1, hin _ e2, ← hzero _ e1, ← hzero _ e2]
  exact hδ

/-- The points of a connected set that does not meet a closed curve lie on one side of it. -/
theorem mem_inside_iff {J S : Set ℂ} (hS : IsPreconnected S) (h : Disjoint S J) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) : a ∈ Jordan.inside J ↔ b ∈ Jordan.inside J :=
  ⟨fun h' => Jordan.subset_inside_of_isPreconnected hS h ha h' hb,
    fun h' => Jordan.subset_inside_of_isPreconnected hS h hb h' ha⟩

/-- **A closed curve that crosses a smooth Jordan curve meets it again.** -/
theorem exists_mem_Ioo_mem_range (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) {c : ℝ → ℂ} (hc : ∀ s, c s ∈ range γ)
    {s : ℝ} (hcs : DifferentiableAt ℝ c s) {u : ℝ → ℂ} (hu : Differentiable ℝ u) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic u T) {t : ℝ} (h : u t = c s)
    (hli : LinearIndependent ℝ ![deriv u t, deriv c s]) :
    ∃ t' ∈ Ioo t (t + T), u t' ∈ range γ := by
  by_contra! hno
  obtain ⟨δ, ⟨-, -, hδ⟩, h0, h1⟩ := ((eventually_change_sides hγ hinj hsm hc hcs (hu t) h hli).and
    (Ioo_mem_nhdsGT (half_pos hT))).exists
  refine hδ ?_
  have e : u (t - δ) = u (t + T - δ) := by rw [add_sub_right_comm, hper]
  rw [e]
  refine mem_inside_iff (S := u '' Icc (t + δ) (t + T - δ))
    (isPreconnected_Icc.image _ hu.continuous.continuousOn) ?_
    (mem_image_of_mem u (right_mem_Icc.2 (by linarith)))
    (mem_image_of_mem u (left_mem_Icc.2 (by linarith)))
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩
  exact hno x ⟨by linarith [hx.1], by linarith [hx.2]⟩

end FurtherNotions.PrimeDiagram
