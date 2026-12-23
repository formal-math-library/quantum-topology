/-
Cylindrical ends of discs under cotangent lifts.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StripDecay

/-!
# Ends of discs under cotangent lifts

The cotangent lift of a diffeomorphism of space is smooth and commutes with the scalings of the
covectors, so it keeps exponential convergence to cylinders.

## Main results

* `KnotContact.Compactness.isAsymptoticToCylinder_lift_iff`
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact.Compactness

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {u : ℂ → Phase} {a σ R A : ℝ}

/-- The cotangent lift keeps exponential convergence to a map whose covectors grow exponentially
along the strip. -/
theorem _root_.KnotContact.IsAsymptoticToCylinder.lift_comp (hσ : σ = 1 ∨ σ = -1) {β : ℝ → Phase}
    (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ t, (β t).2 ≠ 0)
    (hu : ContDiffOn ℝ ∞ (fun w => u (a + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u a σ fun w => scaleFibre (Real.exp (A * w.re)) (β w.im)) :
    IsAsymptoticToCylinder (cotangentLift φ ∘ u) a σ fun w =>
      scaleFibre (Real.exp (A * w.re)) (cotangentLift φ (β w.im)) := by
  obtain ⟨s, hs, hg⟩ := h
  have hΦ := contDiff_cotangentLift φ
  have hΦ0 : ∀ t, (cotangentLift φ (β t)).2 ≠ 0 := fun t => cotangentLift_snd_ne_zero φ (hβ0 t)
  -- the point at the relative distance `y` from the line
  set m : ℝ × Phase → Phase := fun x =>
    ((β x.1).1 + x.2.1, s • (β x.1).2 + ‖(β x.1).2‖ • x.2.2) with hm
  set G : ℝ × Phase → Phase := fun x => ((cotangentLift φ (m x)).1 - (cotangentLift φ (β x.1)).1,
    ‖(cotangentLift φ (β x.1)).2‖⁻¹ •
      ((cotangentLift φ (m x)).2 - s • (cotangentLift φ (β x.1)).2)) with hG
  have hβ1 : ContDiff ℝ ∞ fun x : ℝ × Phase => β x.1 := hβ.comp contDiff_fst
  have hm' : ContDiff ℝ ∞ m := (hβ1.fst.add contDiff_snd.fst).prodMk
    ((hβ1.snd.const_smul s).add ((hβ1.snd.norm ℝ fun x => hβ0 x.1).smul contDiff_snd.snd))
  have hG' : ContDiff ℝ ∞ G := ((hΦ.comp hm').fst.sub (hΦ.comp hβ1).fst).prodMk
    ((((hΦ.comp hβ1).snd.norm ℝ fun x => hΦ0 x.1).inv fun x => norm_ne_zero_iff.2 (hΦ0 x.1)).smul
      ((hΦ.comp hm').snd.sub ((hΦ.comp hβ1).snd.const_smul s)))
  have hG0 : ∀ t, G (t, 0) = 0 := fun t => by
    have h1 : m (t, 0) = scaleFibre s (β t) := by simp [hm, scaleFibre]
    simp only [hG, h1, cotangentLift_scaleFibre]
    simp [scaleFibre]
  set g : ℂ → Phase := fun w => ((u (a + Complex.exp w)).1 - (β w.im).1,
    ‖Real.exp (A * w.re) • (β w.im).2‖⁻¹ •
      ((u (a + Complex.exp w)).2 - s • Real.exp (A * w.re) • (β w.im).2)) with hgdef
  have key : ∀ w, u (a + Complex.exp w) = scaleFibre (Real.exp (A * w.re)) (m (w.im, g w)) :=
    fun w => by
      have h1 := Real.exp_pos (A * w.re)
      have h2 := norm_ne_zero_iff.2 (hβ0 w.im)
      refine Prod.ext (add_sub_cancel _ _).symm ?_
      simp only [hm, hgdef, scaleFibre, smul_add, smul_smul, norm_smul, Real.norm_of_nonneg h1.le]
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero h1.ne' h2), one_smul, mul_comm s,
        add_sub_cancel]
  have hgs : ContDiffOn ℝ ∞ g {w ∈ endStrip | R ≤ σ * w.re} := by
    have h1 : ContDiff ℝ ∞ fun w : ℂ => β w.im := hβ.comp Complex.imCLM.contDiff
    have h2 : ContDiff ℝ ∞ fun w : ℂ => Real.exp (A * w.re) • (β w.im).2 :=
      (Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).smul h1.snd
    have h3 : ∀ w : ℂ, Real.exp (A * w.re) • (β w.im).2 ≠ 0 := fun w =>
      smul_ne_zero (Real.exp_pos _).ne' (hβ0 _)
    exact (hu.fst.sub h1.fst.contDiffOn).prodMk
      (((h2.norm ℝ h3).inv fun w => norm_ne_zero_iff.2 (h3 w)).contDiffOn.smul
        (hu.snd.sub (h2.const_smul s).contDiffOn))
  refine ⟨s, hs, (congrArg (IsExpDecaying σ) (funext fun w => ?_)).mpr
    (IsExpDecaying.comp_smooth hσ hG' hG0 (g := g) hg hgs)⟩
  have h1 := Real.exp_pos (A * w.re)
  rw [Function.comp_apply, key w, cotangentLift_scaleFibre]
  refine Prod.ext rfl ?_
  simp only [hG, scaleFibre, norm_smul, Real.norm_of_nonneg h1.le, mul_inv]
  rw [smul_comm s, ← smul_sub, smul_smul, mul_right_comm, inv_mul_cancel₀ h1.ne', one_mul]

/-- The line over which a cylinder stands. -/
def chordLine (x : Phase) (A t : ℝ) : Phase :=
  (x.1 + (t / Real.pi * A) • x.2, x.2)

/-- **Ends under cotangent lifts.**  A map converges exponentially to the cylinder moved back by a
cotangent lift if and only if its image under the lift converges to the cylinder. -/
theorem isAsymptoticToCylinder_lift_iff (hσ : σ = 1 ∨ σ = -1) {x : Phase} (hx : x.2 ≠ 0)
    (hu : ContDiffOn ℝ ∞ (fun w => u (a + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re}) :
    IsAsymptoticToCylinder u a σ (cotangentLift φ.symm ∘ flowCylinder x A) ↔
      IsAsymptoticToCylinder (cotangentLift φ ∘ u) a σ (flowCylinder x A) := by
  have hl : ContDiff ℝ ∞ (chordLine x A) := (contDiff_const.add
    (((contDiff_id.div_const _).mul contDiff_const).smul contDiff_const)).prodMk contDiff_const
  have he : cotangentLift φ.symm ∘ flowCylinder x A = fun w => scaleFibre
      (Real.exp (A / Real.pi * w.re)) (cotangentLift φ.symm (chordLine x A w.im)) :=
    funext fun w => cotangentLift_scaleFibre φ.symm _ (chordLine x A w.im)
  rw [he]
  constructor <;> intro h
  · have h1 := IsAsymptoticToCylinder.lift_comp φ hσ ((contDiff_cotangentLift φ.symm).comp hl)
      (fun _ => cotangentLift_snd_ne_zero φ.symm hx) hu h
    simp only [Function.comp_apply, cotangentLift_apply_symm] at h1
    exact h1
  · have h1 := IsAsymptoticToCylinder.lift_comp φ.symm hσ hl (fun _ => hx)
      ((contDiff_cotangentLift φ).comp_contDiffOn hu) h
    rw [show cotangentLift φ.symm ∘ cotangentLift φ ∘ u = u from
      funext fun z => cotangentLift_symm_apply φ (u z)] at h1
    exact h1

end KnotContact.Compactness
