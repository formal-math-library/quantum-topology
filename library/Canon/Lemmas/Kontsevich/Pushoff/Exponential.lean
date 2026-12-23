/-
The integral of a framed knot and its push-off is an exponential times its unframed part.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Deframing
import Canon.Lemmas.Kontsevich.Pushoff.Family
import Canon.Lemmas.Kontsevich.Pushoff.Linking
import Canon.Lemmas.Kontsevich.Pushoff.Removal
import Canon.Lemmas.Kontsevich.Pushoff.RemoveEndpoints
import Canon.Lemmas.Kontsevich.Pushoff.SelfLinking
import Canon.Lemmas.Kontsevich.Pushoff.Transversal

/-!
# The framing factor of the integral of a framed knot and its push-off

The removal of a chord multiplies the integral `Z(K, K_ε)` by half the linking number `w` of the two
knots. So this integral is, for every small `ε > 0`, the product of `exp (w Θ / 2)` and of the lift
of its unframed part (`Kontsevich.Pushoff.eventually_eq_expTheta_mul_toFramed`).
-/

open ChordDiagram Filter Topology Set

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {ε η : ℝ}

/-- **The framing factor.** For small `ε > 0` the integral of a framed knot with self-linking number
`w` and its push-off is the product of `exp (w Θ / 2)` and of the lift of its unframed part. -/
theorem eventually_eq_expTheta_mul_toFramed (h : IsArcs K G s up ξ ε η) {w : ℤ}
    (hw : K.IsSelfLinkingNumber w) : ∀ᶠ u in 𝓝[>] (0 : ℝ), preliminaryFramedIntegral K u =
      framedIntegral.expTheta ((w : ℂ) / 2) * framedIntegral.toFramed
        (Space.Completed.toReduced ℂ 1 (preliminaryFramedIntegral K u)) := by
  obtain ⟨d, hd, hdist⟩ := exists_mul_abs_le_norm_shiftPoint_sub K
  obtain ⟨ε₀, hε₀, hlink⟩ := exists_pos_forall_linkingIntegral_shiftPoint hw
  filter_upwards [nhdsWithin_le_nhds hdist, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h.zero_mem), nhdsWithin_le_nhds (Iic_mem_nhds hε₀)]
    with u hu hu0 huε hule
  have hP : ((family G s up ξ).pic 0).PresentsBy K.toLink s := by
    rw [← h.apply_zero]
    exact h.arcs.presentsBy h.zero_mem
  have hP' : Picture.PresentsBy { (family G s up ξ).pic 0 with
      pos := fun e => (family G s up ξ).pos e u } (G u) s :=
    { h.arcs.presentsBy huε with
      lo := fun e => (h.lo_eq huε e).symm.trans ((h.arcs.presentsBy huε).lo e)
      hi := fun e => (h.hi_eq huε e).symm.trans ((h.arcs.presentsBy huε).hi e) }
  have hK' : G u 0 = K.shiftPoint u := funext (h.apply u huε)
  have hδ : 0 < d * |u| := mul_pos hd (abs_pos.2 (ne_of_gt hu0))
  have hdd : ∀ x y, d * |u| ≤ ‖K.toFun 0 x - G u 0 y‖ := fun x y => by
    rw [norm_sub_rev, hK']
    exact hu x y
  have hκ : (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * totalForm ((family G s up ξ).pic 0)
      (fun e => (family G s up ξ).pos e u) = (w : ℂ) / 2 := by
    have hl : Knot.linkingIntegral (K.toLink 0) (G u 0) = 4 * Real.pi * w := by
      rw [hK']
      exact hlink u hu0 hule
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [totalForm_eq hP hP' hδ hdd, hl]
    push_cast
    field_simp
  refine eq_expTheta_mul_toFramed fun m => ?_
  have hterm := map_term_succ (m := m) hP hP' hK' hδ hdd (leaveOut 1) LinearMap.id
    leaveOut_one_ofEndpoints
  rwa [hκ] at hterm

end Pushoff

end Kontsevich

end
