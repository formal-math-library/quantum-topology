/-
Closed curves with a field of even self-linking deform to the round circle with the vertical field.
-/
import Canon.Lemmas.Knot.AlexanderOne.FramedCurve
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber

/-!
# Closed curves whose offsets link them evenly

A smooth simple closed curve of `ℝ³` with a field nowhere parallel to its velocity, whose offsets
by small amounts along the field have an even linking number with it, deforms through framed
curves to the round circle with the vertical field.

## Main results

* `Knot.AlexanderOne.isFramedHomotopic_circle_of_offsets`: the deformation.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter

noncomputable section

namespace Knot.AlexanderOne

/-- **Curves whose offsets link them evenly** deform to the round circle with the vertical
field. -/
theorem isFramedHomotopic_circle_of_offsets {c v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) (hp : Periodic c (2 * π)) (hc' : ∀ t, deriv c t ≠ 0)
    (hinj : ∀ s t, c s = c t → ∃ m : ℤ, s - t = m * (2 * π))
    (hv : ContDiff ℝ ∞ v) (hvp : Periodic v (2 * π)) (hcr : ∀ t, cross (deriv c t) (v t) ≠ 0)
    {z : ℤ} (hz : Even z)
    (hlk : ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber c (fun t => c t + ε • v t) = z) :
    IsFramedHomotopic (circleCurve 1) (fun _ => vert) c v := by
  let L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun _ => c
      contMDiff' := fun _ => hc.contMDiff
      periodic' := fun _ => hp
      mfderiv_ne_zero' := fun _ t h => hc' t (by
        rw [mfderiv_eq_fderiv] at h
        rw [← fderiv_apply_one_eq_deriv, h]
        rfl)
      injective' := fun i j s t h => ⟨Subsingleton.elim _ _, hinj s t h⟩
      framing := fun _ => v
      contDiff_framing' := fun _ => hv
      periodic_framing' := fun _ => hvp
      not_tangent' := fun _ t a h => hcr t (by
        ext i
        fin_cases i <;> simp [cross, h] <;> ring) }
  obtain ⟨k, ε₀, hε₀, hk⟩ := L.exists_int_forall_linkingIntegral_pushoff
  obtain ⟨ε, hlk, hε, hle⟩ : ∃ ε, curveLinkingNumber c (fun t => c t + ε • v t) = z ∧
      0 < ε ∧ ε ≤ ε₀ := (hlk.and (Ioc_mem_nhdsGT hε₀)).exists
  have h0 : k 0 = z := by
    rw [← hlk, curveLinkingNumber]
    show k 0 = round (linkingIntegral (L.toFun 0) (L.pushoff 0 ε) / (4 * π))
    rw [(hk ε hε hle 0).1, mul_div_cancel_left₀ _ (by positivity), round_intCast]
  obtain ⟨ε₁, hε₁, h⟩ := L.exists_pos_forall_link_pushoff 0 (z := z) hε₀
    fun ε hε hle => by rw [(hk ε hε hle 0).1, h0]
  exact isFramedHomotopic_circle_of_selfLinking_even L ⟨ε₁, hε₁, h⟩ hz

end Knot.AlexanderOne
