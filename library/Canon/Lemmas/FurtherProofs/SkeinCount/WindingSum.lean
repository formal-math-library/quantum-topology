/-
The winding number of two links, one around the other.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Winding
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.FurtherProofs.SkeinCount.Meridian

/-!
# The winding number of a union

The product of the skein of the annulus draws one link in the outer half and the other in the inner
half of the annulus. The winding numbers add up.

## Main results

* `SkeinCount.integral_radialHalf`: the maps onto the halves keep winding numbers.
* `SkeinCount.HasWinding.push`: the winding number of the union.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly Homfly.Annulus
open scoped ContDiff Real

/-- The maps of the annulus onto its halves keep the winding numbers of closed curves. -/
theorem integral_radialHalf {a : ℝ} (ha : 0 ≤ a) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) (hp : Periodic c 1) (h0 : ∀ t, shadow (c t) ≠ 0) :
    ∫ t in (0 : ℝ)..1, deriv (fun t => shadow (radialHalf a (c t))) t /
        shadow (radialHalf a (c t)) =
      ∫ t in (0 : ℝ)..1, deriv (fun t => shadow (c t)) t / shadow (c t) := by
  obtain ⟨f, k, hf, he, hk, hi⟩ := exists_log (contDiff_shadow.comp hc)
    (fun t => congrArg shadow (hp t)) h0
  have hre : ContDiff ℝ 1 fun t => (f t).re := (Complex.reCLM.contDiff.comp hf).of_le (by norm_cast)
  have him : ContDiff ℝ 1 fun t => (f t).im := (Complex.imCLM.contDiff.comp hf).of_le (by norm_cast)
  have hpos : ∀ t, 0 < (Real.exp (f t).re + a) / 2 := fun t => by positivity
  let g : ℝ → ℂ := fun t => Real.log ((Real.exp (f t).re + a) / 2) + (f t).im * Complex.I
  have hg : ContDiff ℝ 1 g := (Complex.ofRealCLM.contDiff.comp
    (((hre.exp.add contDiff_const).div_const 2).log fun t => (hpos t).ne')).add
      ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
  have hge : ∀ t, Complex.exp (g t) = shadow (radialHalf a (c t)) := fun t => by
    have h1 : shadow (c t) = Real.exp (f t).re * Complex.exp ((f t).im * Complex.I) := by
      rw [← show Complex.exp (f t) = shadow (c t) from he t, Complex.ofReal_exp, ← Complex.exp_add,
        Complex.re_add_im]
    have h2 : ‖shadow (c t)‖ = Real.exp (f t).re := by
      rw [← show Complex.exp (f t) = shadow (c t) from he t, Complex.norm_exp]
    have h3 : shadow (radialHalf a (c t)) =
        shadow (c t) / (‖shadow (c t)‖ : ℂ) * (((‖shadow (c t)‖ + a) / 2 : ℝ) : ℂ) := rfl
    rw [h3, h2, h1, mul_div_cancel_left₀ _ (by exact_mod_cast (Real.exp_pos _).ne'),
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos t), mul_comm]
  refine (integral_deriv_div_eq hg hge).trans (Eq.trans ?_ hi.symm)
  have h1 := hk 0
  rw [zero_add] at h1
  have hr : (f 1).re = (f 0).re := by rw [h1]; simp
  have hm : (f 1).im = (f 0).im + 2 * π * k := by rw [h1]; simp
  simp only [g, hr, hm]
  push_cast
  ring

/-- **Winding numbers add up** when one link is drawn around the other. -/
theorem HasWinding.push {D D' : ClosedLink region} {k l : ℤ} (h : HasWinding D k)
    (h' : HasWinding D' l) : HasWinding (isEmbeddingFamily_halves.push ![D, D']) (k + l) := by
  have key : ∀ (a : ℝ), 0 ≤ a → ∀ (D : ClosedLink region) (j : Fin D.1.2.1),
      ∫ t in (0 : ℝ)..1, deriv (fun t => shadow (radialHalf a ((D.1.2.2.2 j).1 t))) t /
        shadow (radialHalf a ((D.1.2.2.2 j).1 t)) =
      ∫ t in (0 : ℝ)..1, deriv (fun t => shadow ((D.1.2.2.2 j).1 t)) t /
        shadow ((D.1.2.2.2 j).1 t) := fun a ha D j =>
    integral_radialHalf ha (D.2.2.1 j).1 (D.2.2.1 j).2.2.1 fun t h => by
      have := (mem_thickening_region.1 (D.2.2.2.2.2.2.2.1 j t)).1
      rw [h, norm_zero] at this
      linarith
  refine (Fintype.sum_equiv finSigmaFinEquiv.symm _ (fun q : Σ i : Fin 2, Fin (![D, D'] i).1.2.1 =>
    ∫ t in (0 : ℝ)..1, deriv (fun t => shadow (![outerHalf, innerHalf] q.1
      (((![D, D'] q.1).1.2.2.2 q.2).1 t))) t / shadow (![outerHalf, innerHalf] q.1
        (((![D, D'] q.1).1.2.2.2 q.2).1 t))) fun j => rfl).trans ?_
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  refine (congrArg₂ (· + ·) ((Finset.sum_congr rfl fun j _ => key 2 zero_le_two D j).trans h)
    ((Finset.sum_congr rfl fun j _ => key 1 zero_le_one D' j).trans h')).trans ?_
  push_cast
  ring

end SkeinCount
