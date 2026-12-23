/-
Our formalisation of the limit formula for the framed Kontsevich integral fails in Lean for framings in general position.
-/
import Canon.Lemmas.FurtherNotions.PushOffIntegral.RadialFraming
import Canon.Lemmas.FurtherNotions.PushOffIntegral.RadialLimit
import Canon.FurtherNotions.PushOffIntegral

/-!
# The framed Kontsevich integral is not the limit over the push-offs

Let `K` be a framed knot in `ℝ³ = ℂ × ℝ` with self-linking number `w`, and `K_ε` its copy at the
distance `ε` along the framing.  In Section 9.1 of *Introduction to Vassiliev Knot Invariants*,
Chmutov, Duzhin and Mostovoy take `K` and `K_ε` in general position for the height and say that the
integrals `Z(K, K_ε)` converge to `Z(K) · exp (w Θ / 2)` for `ε → 0`.  Read literally, with only general position assumed, this claim, as we formalise it, fails in Lean.

**The witness** is the unit circle in a vertical plane, framed by its radii.  The copies are the
concentric circles.  They are Morse knots, none of their critical levels is one of the circle, and
they are not linked with it, so `w = 0` and the formula gives the limit `1`.  But the coefficient of
the diagram with two crossing chords in `Z(K, K_ε)` does not tend to zero.

**Where the coefficient comes from.**  Near the top of the circle take two levels whose distance
from each other is less than `ε`.  The parameter of a point of the copy differs from that of the
point of the circle at the same level so much that half of the sixteen pairings of these two levels
have crossing chords, and all of them have the same weight, which is of the order of
`ε⁻²`.  The area of the set of these pairs of levels at a distance at most `ε` from the top is of
the order of `ε²`.  So they contribute a number that does not depend on `ε`, and so do those near
the bottom, with the same sign.

Where the framing is horizontal to first order at the critical points of the height, the copies have
the critical levels of the knot, there is no such contribution, and the formula is true
(`Kontsevich.FramedLimit.tendsto_preliminaryFramedIntegral`); but general position excludes these
framings.

## Main result

* `Kontsevich.PushOff.not_isFramedKontsevichIntegral_framedIntegral`: our formalisation of the formula fails in Lean.
-/

open scoped Manifold Topology
open ChordDiagram Filter

namespace Kontsevich.PushOff

/-- The integrals `Z(K, K_ε)` of the radially framed circle do not converge to its framed
Kontsevich integral, whatever the framing number: the parts with two chords stay apart. -/
theorem exists_not_tendsto_radialRound :
    ∃ φ : Space ℂ 1 →ₗ[ℂ] ℂ, ∀ w : Fin 1 → ℤ,
      ¬ Tendsto (fun ε : ℝ => φ (preliminaryFramedIntegral radialRound ε 2)) (𝓝[>] 0)
        (𝓝 (φ (framedIntegral radialRound.toLink w 2))) := by
  obtain ⟨φ, h0, hle⟩ := exists_linearMap_le_norm
  refine ⟨φ, fun w h => ?_⟩
  have hw : φ (framedIntegral radialRound.toLink w 2) = 0 := h0 w
  rw [hw] at h
  have hpos : 0 < 9 / (32768 * Real.pi ^ 2) := by positivity
  have h1 := h.norm.eventually_lt_const (norm_zero.trans_lt hpos)
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨ε, h3, h4⟩ := (h1.and h2).exists
  exact absurd h3 (hle ε h4.1 h4.2).not_gt

/-- **The framed Kontsevich integral is not the limit of the integrals over the push-offs.**  The
claim that is refuted: let `K` be a framed knot with self-linking number `w`, Morse for the height,
whose push-offs at small distances are Morse knots without a critical level of `K`; then the
integrals `Z(K, K_ε)` converge to `Z(K) · exp (w Θ / 2)` in every degree. -/
theorem not_isFramedKontsevichIntegral_framedIntegral :
    ¬ ∀ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink.IsMorse →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsPushoff ε K' ∧ K'.IsMorse ∧
          ∀ s s', deriv (fun t => K.toFun 0 t 2) s = 0 → deriv (fun t => K' 0 t 2) s' = 0 →
            K.toFun 0 s 2 ≠ K' 0 s' 2) →
      ∀ w : ℤ, K.IsSelfLinkingNumber w →
        FurtherNotions.IsFramedKontsevichIntegral K (framedIntegral K.toLink fun _ => w) := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_not_tendsto_radialRound
  refine hφ (fun _ => 0) (h radialRound isMorse_roundUnknot ?_ 0 isSelfLinkingNumber_radialRound 2 φ)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ⟨radialCopy hε, isPushoff_radialRound hε, isMorse_radialCopy hε,
    fun _ _ => height_ne_height_radialCopy hε⟩

end Kontsevich.PushOff

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
