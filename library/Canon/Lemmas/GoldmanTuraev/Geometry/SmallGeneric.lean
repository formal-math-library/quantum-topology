/-
A closed plane curve is moved into general position by a perturbation that is small in `C¹`.
-/
import Canon.Lemmas.Reidemeister.Smooth.StaticSmall

/-!
# Small generic perturbations of a closed plane curve

A smooth closed plane curve is perturbed by a polynomial field read along a round circle of
space: for almost every coefficient vector the result is immersed, crosses itself transversally
and has no triple points.

## Main result

* `GoldmanTuraev.exists_small_generic`.
-/

open MeasureTheory Filter Topology Reidemeister
open scoped ContDiff Real
open Diagram (planeDet)
open Reidemeister.Smooth (pertField staticPert)

noncomputable section

namespace GoldmanTuraev

/-- The round circle of space, of period one. -/
def spaceCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]

/-- The round circle is smooth. -/
theorem contDiff_spaceCircle : ContDiff ℝ ∞ spaceCircle := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [spaceCircle] <;> fun_prop

/-- The round circle is run with non-zero velocity. -/
theorem deriv_spaceCircle_ne_zero (t : ℝ) : deriv spaceCircle t ≠ 0 := by
  have h : ∀ i : Fin 3, deriv (fun u => spaceCircle u i) t = deriv spaceCircle t i := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_spaceCircle.differentiable (by simp)).differentiableAt.hasDerivAt))).deriv
  intro h0
  have hc : HasDerivAt (fun u => Real.cos (2 * π * u)) (-Real.sin (2 * π * t) * (2 * π)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).cos
  have hs : HasDerivAt (fun u => Real.sin (2 * π * u)) (Real.cos (2 * π * t) * (2 * π)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).sin
  have h1 := h 0
  have h2 := h 1
  simp only [h0] at h1 h2
  rw [show (fun u => spaceCircle u 0) = fun u => Real.cos (2 * π * u) from rfl, hc.deriv] at h1
  rw [show (fun u => spaceCircle u 1) = fun u => Real.sin (2 * π * u) from rfl, hs.deriv] at h2
  simp [Real.pi_ne_zero] at h1 h2
  simpa [h1, h2] using Real.sin_sq_add_cos_sq (2 * π * t)

/-- The round circle passes through a point once in a period. -/
theorem exists_int_of_spaceCircle_eq {s t : ℝ} (h : spaceCircle s = spaceCircle t) :
    ∃ k : ℤ, t = s + k := by
  have h0 : Real.cos (2 * π * s) = Real.cos (2 * π * t) := congrArg (fun x => x 0) h
  have h1 : Real.sin (2 * π * s) = Real.sin (2 * π * t) := congrArg (fun x => x 1) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
  refine ⟨-k, ?_⟩
  push_cast
  have : 2 * π * (s - t - k) = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne']

/-- **General position by a `C¹` small change.**  A smooth plane curve of period one is close,
together with its velocity, to an immersed one with transverse double points only. -/
theorem exists_small_generic {σ : ℝ → EuclideanSpace ℝ (Fin 2)} (hσ : ContDiff ℝ ∞ σ)
    (hper : Function.Periodic σ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ c ∧ Function.Periodic c 1 ∧
      (∀ t, ‖c t - σ t‖ < δ) ∧ (∀ t, ‖deriv c t - deriv σ t‖ < δ) ∧
      (∀ t, deriv c t ≠ 0) ∧
      (∀ s t : ℝ, (¬∃ k : ℤ, t = s + k) → c s = c t → planeDet (deriv c s) (deriv c t) ≠ 0) ∧
      ∀ s t u : ℝ, (¬∃ k : ℤ, t = s + k) → (¬∃ k : ℤ, u = t + k) → (¬∃ k : ℤ, u = s + k) →
        c s = c t → c t ≠ c u := by
  obtain ⟨S, D, hS, hD⟩ : ∃ S D : ℕ, 42 < S ∧ 23 ≤ D := ⟨43, 23, by norm_num, le_rfl⟩
  obtain ⟨Q, hQeq, hQ⟩ : ∃ Q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ →
      EuclideanSpace ℝ (Fin 2),
      (∀ b t, Q (b, t) = pertField S D b (spaceCircle t)) ∧ ContDiff ℝ ∞ Q := by
    have hin : ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        (z.1, spaceCircle z.2) :=
      (contDiff_fst (𝕜 := ℝ)).prodMk
        ((contDiff_spaceCircle : ContDiff ℝ ∞ spaceCircle).comp (contDiff_snd (𝕜 := ℝ)))
    have hp := (Reidemeister.Smooth.contDiff_pertField S D).comp hin
    exact ⟨_, fun _ _ => rfl, hp⟩
  have hQper : ∀ b, Function.Periodic (fun t => Q (b, t)) 1 := fun b t => by
    simp only [hQeq, spaceCircle, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hQd : ∀ b t, HasDerivAt (fun u => Q (b, u)) (fderiv ℝ Q (b, t) (0, 1)) t := fun b t =>
    ((hQ.differentiable (by simp)) (b, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t b).prodMk (hasDerivAt_id t))
  have hQ0 : ∀ t, Q (0, t) = 0 := fun t =>
    (hQeq 0 t).trans (Reidemeister.Smooth.pertField_zero _ _ _)
  have hd0 : ∀ t, fderiv ℝ Q (0, t) (0, 1) = 0 := fun t =>
    (hQd 0 t).unique ((hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq
      (Eventually.of_forall hQ0))
  have hsmall : ∀ᶠ b in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      (∀ t, ‖Q (b, t)‖ < δ) ∧ ∀ t, ‖fderiv ℝ Q (b, t) (0, 1)‖ < δ := by
    have h1 := eventually_forall_dist_lt one_pos hQ.continuous hQper 0 hδ
    have h2 := eventually_forall_dist_lt (h := fun z => fderiv ℝ Q z (0, 1)) one_pos
      ((hQ.continuous_fderiv (by simp)).clm_apply continuous_const) (fun b t => by
        show fderiv ℝ Q (b, t + 1) (0, 1) = fderiv ℝ Q (b, t) (0, 1)
        rw [← (hQd b (t + 1)).deriv, ← (hQd b t).deriv]
        exact periodic_deriv (hQper b) t) 0 hδ
    filter_upwards [h1, h2] with b hb1 hb2
    exact ⟨fun t => by simpa [hQ0] using hb1 t, fun t => by simpa [hd0] using hb2 t⟩
  obtain ⟨b, ⟨hb0, hb1⟩, hreg1, hreg2, hreg3⟩ :=
    Reidemeister.Smooth.exists_and_of_eventually_of_ae Measure.addHaar _ hsmall
      (Reidemeister.Smooth.ae_regular_staticPert (ι := Unit)
        (θ := fun _ _ => 1) (G := fun _ => spaceCircle) (σ := fun _ => σ) hS hD
        (fun _ => contDiff_const) (fun _ => contDiff_spaceCircle) (fun _ => hσ) Measure.addHaar)
  have hval : ∀ i : Unit, staticPert S D (fun _ _ => 1) (fun _ => spaceCircle) (fun _ => σ) b i =
      fun t => σ t + Q (b, t) := fun i => funext fun t => by simp [staticPert, hQeq]
  simp only [hval] at hreg1 hreg2 hreg3
  have hne : ∀ {s t : ℝ}, (¬∃ k : ℤ, t = s + k) → spaceCircle s ≠ spaceCircle t := fun h e =>
    h (exists_int_of_spaceCircle_eq e)
  have hd := deriv_spaceCircle_ne_zero
  refine ⟨fun t => σ t + Q (b, t), hσ.add (hQ.comp (contDiff_const.prodMk contDiff_id)),
    fun t => by simp only [hper t, (hQper b) t], fun t => by simpa using hb0 t, fun t => ?_,
    fun t => hreg1 () t one_ne_zero (hd t),
    fun s t h e => hreg2 () () s t one_ne_zero one_ne_zero (hd s) (hd t) (hne h) e,
    fun s t u h h' h'' e => hreg3 () () () s t u one_ne_zero one_ne_zero one_ne_zero (hd s) (hd t)
      (hd u) (hne h) (hne h') (hne h'') e⟩
  rw [((hσ.differentiable (by simp)).differentiableAt.hasDerivAt.fun_add (hQd b t)).deriv,
    add_sub_cancel_left]
  exact hb1 t

end GoldmanTuraev

end
