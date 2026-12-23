/-
The isotopy of the plane that ends in the monodromy of a framed pure braid.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.FramedQuotient

/-!
# The flow of the page

The monodromy of the open book of a framed braid word is the end of an isotopy of the plane: at the
time `t` the page is turned about its holes by the part `t` of the framings and moved along the
part `t` of the braid.  The isotopy is smooth in the time and the point, it is the identity outside
a box about the slots and near a slot it turns about the strand.

## Main definitions

* `FurtherProofs.KuperbergHennings.pageFlow w κ t`: the isotopy.

## Main results

* `contDiff_pageFlow`, `pageFlow_injective`, `det_fderiv_pageFlow_pos`: it consists of
  diffeomorphisms which preserve the orientation and depend smoothly on the time.
* `pageFlow_near`: near a slot it is a rotation about the strand.
-/

open scoped ContDiff Topology
open Complex (I)
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ)

/-- The page at the time `t`: turned about its holes by the part `t` of the framings `κ` and moved
along the part `t` of the braid of `w`. -/
def pageFlow (t : ℝ) (p : ℂ) : ℂ :=
  turn w (w.length * t) (holeTurn κ t p)

/-- At the time `1` the flow is the monodromy. -/
theorem pageFlow_one (p : ℂ) : pageFlow w κ 1 p = framedMonodromy w κ p := by
  rw [pageFlow, mul_one]
  rfl

/-- At the time `0` the flow is the identity. -/
theorem pageFlow_zero (p : ℂ) : pageFlow w κ 0 p = p := by
  rw [pageFlow, mul_zero, turn_zero, holeTurn_zero]

/-- Near the slot `k` the page turned about its holes is rotated. -/
theorem holeTurn_add (k : Fin n) (t : ℝ) {o : ℂ} (ho : ‖o‖ ≤ 1 / 15) :
    holeTurn κ t (k.val + o) =
      k.val + Complex.exp (((-(2 * Real.pi * κ k * t) : ℝ) : ℂ) * I) * o := by
  rw [holeTurn_of_near κ (k := k) (by simpa using ho.trans (by norm_num)), add_sub_cancel_left,
    turnFactor, turnProfile_of_le ho, mul_one]

/-- The page turned about its holes is smooth in the time and the point together. -/
theorem contDiff_holeTurn : ContDiff ℝ ∞ fun y : ℂ × ℝ => holeTurn κ y.2 y.1 := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : ∃ k : Fin n, x.1 = k.val
  · obtain ⟨k, hk⟩ := h
    have hs : ContDiff ℝ ∞ fun y : ℂ × ℝ => (k.val : ℂ) +
        Complex.exp (((-(2 * Real.pi * κ k * y.2) : ℝ) : ℂ) * I) * (y.1 - k.val) := by
      refine contDiff_const.add (ContDiff.mul ?_ (contDiff_fst.sub contDiff_const))
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_snd).neg).mul contDiff_const)
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    have hn : ∀ᶠ y : ℂ × ℝ in 𝓝 x, ‖y.1 - k.val‖ < 1 / 15 := by
      have hc : ContinuousAt (fun y : ℂ × ℝ => ‖y.1 - k.val‖) x := by fun_prop
      exact hc.eventually_lt_const (by simp [hk])
    filter_upwards [hn] with y hy
    have := holeTurn_add κ k y.2 hy.le
    rwa [add_sub_cancel] at this
  · push Not at h
    exact contDiffAt_holeTurn κ h

variable {w κ}

/-- The flow is smooth in the time and the point together. -/
theorem contDiff_pageFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E → ℝ}
    {f : E → ℂ} (hs : ContDiff ℝ ∞ s) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => pageFlow w κ (s x) (f x) :=
  contDiff_turn w (contDiff_const.mul hs) ((contDiff_holeTurn κ).comp (hf.prodMk hs))

/-- The maps of the flow are injective. -/
theorem pageFlow_injective (t : ℝ) : Function.Injective (pageFlow w κ t) :=
  (turn_injective w _).comp (holeTurn_injective κ t)

/-- **The maps of the flow preserve the orientation.** -/
theorem det_fderiv_pageFlow_pos (t : ℝ) (p : ℂ) : 0 < (fderiv ℝ (pageFlow w κ t) p).det := by
  refine det_pos_of_inverse (G := fun u q => holeTurn κ (-u) (turnInv w (w.length * u) q))
    (u₀ := 0) (contDiff_pageFlow contDiff_fst contDiff_snd) (fun u => ?_) (fun u q => ?_)
    (fun q => ?_) t p
  · exact (contDiff_holeTurn κ).comp
      ((contDiff_turnInv w contDiff_const contDiff_id).prodMk contDiff_const)
  · rw [pageFlow, turnInv_turn, holeTurn_neg]
  · rw [show pageFlow w κ 0 = id from funext (pageFlow_zero w κ), fderiv_id]
    simp [ContinuousLinearMap.det]

/-- The distance from a slot is at least the height. -/
theorem abs_im_le_norm_sub (p : ℂ) (k : ℕ) : |p.im| ≤ ‖p - k‖ := by
  simpa using Complex.abs_im_le_norm (p - k)

/-- Above and below the box the flow is the identity. -/
theorem pageFlow_of_one_le {t : ℝ} {p : ℂ} (h : 1 ≤ |p.im|) : pageFlow w κ t p = p := by
  rw [pageFlow, holeTurn_of_far κ fun k => ?_, turn_of_notMem_box w _ fun hb => ?_]
  · exact absurd hb.2.2 h.not_gt
  · exact (by norm_num : (1 : ℝ) / 12 ≤ 1).trans (h.trans (abs_im_le_norm_sub p _))

/-- **Near a slot the flow turns about the strand.** -/
theorem pageFlow_near (k : Fin n) (t : ℝ) {o : ℂ} (ho : ‖o‖ ≤ 1 / 15) :
    pageFlow w κ t (k.val + o) = Braid.strand w k (w.length * t) +
      Complex.exp (((-(2 * Real.pi * κ k * t) : ℝ) : ℂ) * I) * o := by
  rw [pageFlow, holeTurn_add κ k t ho, turn_near]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ho.trans (by norm_num)

/-- The flow moves a slot along its strand. -/
theorem pageFlow_slot (k : Fin n) (t : ℝ) :
    pageFlow w κ t k.val = Braid.strand w k (w.length * t) := by
  simpa using pageFlow_near (w := w) (κ := κ) k t (o := 0) (by norm_num)

/-- The flow keeps the half-plane to the left of the axis. -/
theorem re_pageFlow_lt {t : ℝ} {p : ℂ} (h : p.re < n) : (pageFlow w κ t p).re < n := by
  rw [pageFlow, re_turn_lt_iff]
  by_cases hk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 2
  · obtain ⟨k, hk⟩ := hk
    have h₁ := norm_holeTurn_sub κ (t := t) hk
    have h₂ := Complex.re_le_norm (holeTurn κ t p - k.val)
    rw [h₁, Complex.sub_re, Complex.natCast_re] at h₂
    have h₃ : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith
  · push Not at hk
    rwa [holeTurn_of_far κ fun k => by linarith [hk k]]

end FurtherProofs.KuperbergHennings

end
