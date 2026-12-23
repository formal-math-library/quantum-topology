import Canon.Lemmas.Knot.MeridianPair
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A meridian threaded by a push-off

In the standard tube of the great circle of the 3-sphere: the core, a meridian circle and a
push-off of the core at radius less than one, which crosses the meridian disc once.

## Main definitions

* `Knot.Threaded.pair c hc`: the push-off at radius `c` and the meridian.
* `Knot.Threaded.link`: the core, the meridian and the push-off at radius `1 / 2`.

## Main results

* `Knot.Threaded.sphereLinkingNumber_link`: the push-off links the meridian once.
-/

open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace Knot.Threaded

open SphereTube

/-- The curves in the tube: a push-off at radius `c`, and the meridian. -/
def curve (c : ℂ) (b : Bool) (t : ℝ) : ℝ × ℂ :=
  bif b then (0, Complex.exp (t * Complex.I)) else (t, c)

theorem mfderiv_tube_curve_ne_zero (c : ℂ) (b : Bool) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => tube 0 0 (curve c b s)) t ≠ 0 := by
  cases b
  · exact Tube.mfderiv_comp_ne_zero ((tube 0).contMDiff 0) (hasDerivAt_id t)
      (hasDerivAt_const t c) (Or.inl one_ne_zero) ((tube 0).mfderiv_injective 0 _)
  · exact ((tube 0).meridian 0).mfderiv_ne_zero 0 t

theorem periodic_tube_curve (c : ℂ) (b : Bool) :
    Function.Periodic (fun s => tube 0 0 (curve c b s)) (2 * Real.pi) := by
  cases b
  · exact fun t => (tube 0).periodic 0 t c
  · exact ((tube 0).meridian 0).periodic 0

theorem contMDiff_tube_curve (c : ℂ) (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => tube 0 0 (curve c b s) := by
  cases b
  · exact Tube.contMDiff_comp_curve ((tube 0).contMDiff 0) contDiff_id contDiff_const
  · exact ((tube 0).meridian 0).contMDiff 0

theorem eq_of_tube_curve {c c' : ℂ} (hc : ‖c‖ < 1) (hc' : ‖c'‖ < 1) {b b' : Bool} {s t : ℝ}
    (h : tube 0 0 (curve c b s) = tube 0 0 (curve c' b' t)) :
    b = b' ∧ (b = false → c = c') ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  cases b <;> cases b'
  · exact ⟨rfl, fun _ => ((tube 0).injective h).2.1, ((tube 0).injective h).2.2⟩
  · have he : ‖c‖ = 1 := by
      rw [(tube 0).disc_eq_of_apply_eq h, Complex.norm_exp_ofReal_mul_I]
    exact absurd he hc.ne
  · have he : ‖c'‖ = 1 := by
      rw [← (tube 0).disc_eq_of_apply_eq h, Complex.norm_exp_ofReal_mul_I]
    exact absurd he hc'.ne
  · exact ⟨rfl, fun hb => Bool.noConfusion hb, (((tube 0).meridian 0).injective
      (i := 0) (j := 0) h).2⟩

/-- The push-off at radius `c` and the meridian. -/
def pair (c : ℂ) (hc : ‖c‖ < 1) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 where
  toFun i s := tube 0 0 (curve c (i == 1) s)
  contMDiff' i := contMDiff_tube_curve c _
  periodic' i := periodic_tube_curve c _
  mfderiv_ne_zero' i t := mfderiv_tube_curve_ne_zero c _ t
  injective' i j s t h := by
    obtain ⟨hb, -, hk⟩ := eq_of_tube_curve hc hc h
    refine ⟨?_, hk⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl <;> simp at hb ⊢

theorem norm_half : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real]; norm_num

/-- The core, the meridian and the push-off at radius `1 / 2`. -/
def link : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 where
  toFun i s := tube 0 0 (curve (if i = 0 then 0 else ((1 / 2 : ℝ) : ℂ)) (i == 1) s)
  contMDiff' i := contMDiff_tube_curve _ _
  periodic' i := periodic_tube_curve _ _
  mfderiv_ne_zero' i t := mfderiv_tube_curve_ne_zero _ _ t
  injective' i j s t h := by
    have hn : ∀ i : Fin 3, ‖(if i = 0 then (0 : ℂ) else ((1 / 2 : ℝ) : ℂ))‖ < 1 := fun i => by
      split_ifs
      · simp
      · exact norm_half
    obtain ⟨hb, hcc, hk⟩ := eq_of_tube_curve (hn i) (hn j) h
    refine ⟨?_, hk⟩
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j with rfl | rfl | rfl <;>
        simp at hb hcc ⊢

/-- The push-off links the meridian once. -/
theorem sphereLinkingNumber_link : link.sphereLinkingNumber 2 1 = 1 := by
  let f : Fin 2 ↪ Fin 3 := ⟨![2, 1], by decide⟩
  have h1 : link.sublink f = pair _ norm_half := Link.ext fun i t => by
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;> rfl
  let c : ℝ → ℂ := fun u => ((1 / 2 * Real.smoothTransition u : ℝ) : ℂ)
  have hc : ∀ u, ‖c u‖ < 1 := fun u => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]
  have hfam : Link.IsSmoothFamily fun u => pair (c u) (hc u) := fun i => by
    refine ((tube 0).contMDiff 0).comp ?_
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact contMDiff_snd.prodMk (((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul Real.smoothTransition.contDiff)).contMDiff).comp contMDiff_fst)
    · exact contMDiff_const.prodMk ((Tube.contDiff_cexp_mul_I.contMDiff).comp contMDiff_snd)
  have h0 : pair (c 0) (hc 0) = (tube 0).meridianPair 0 := Link.ext fun i t => by
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · show tube 0 0 (t, c 0) = greatCircle 0 t
      rw [← (tube 0).core 0 t]
      simp [c]
    · rfl
  have h2 : pair (c 1) (hc 1) = pair _ norm_half := Link.ext fun i t => by
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      simp [pair, c, curve]
  have h := (Link.isotopic_of_isSmoothFamily hfam 0 1).sphereLinkingNumber_eq 0 1
  rw [h0, h2, ← h1, sphereLinkingNumber_meridianPair_tube, Link.sphereLinkingNumber_sublink] at h
  exact h.symm

end Knot.Threaded
