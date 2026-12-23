/-
Copies of the positive part at given places of the bands.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ConnectedRim

/-!
# Copies of `R₊` at given places

A sheet whose copies of `R₊` climb in the bands by a multiple of the standard step is one with
copies in the sense of the library.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isProfile_bandClimb`
* `FurtherTheorems.ZeroSurgery.isShifted_of_bandClimb`
-/

noncomputable section

open Set Function Real Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- A multiple of a step is a profile. -/
theorem isProfile_step {w p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hw : p + q ≤ w) (k : ℕ) :
    IsProfile w k fun t => k * smoothTransition ((t - p) / q) where
  contDiff := contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))
  monotone s t hst := mul_le_mul_of_nonneg_left (smoothTransition.monotone (by gcongr))
    k.cast_nonneg
  eq_zero t ht := by
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hq.le),
      mul_zero]
  eq_natCast t ht := by
    rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ hq]; linarith), mul_one]

/-- The climb in the band is made of two profiles. -/
theorem exists_isProfile_bandClimb {ρ w : ℝ} (hρ : 0 < ρ) (hw : ρ / 8 ≤ w) (k : ℕ) :
    ∃ a b, IsProfile w k a ∧ IsProfile w k b ∧
      ∀ o t, k * bandClimb ρ o t = (1 - o) * a t + o * b (t + w) := by
  refine ⟨_, _, isProfile_step (p := ρ / 16) (q := ρ / 16) (by positivity) (by positivity)
    (by linarith) k, isProfile_step (p := w - ρ / 8) (q := ρ / 16) (by linarith) (by positivity)
    (by linarith) k, fun o t => ?_⟩
  rw [bandClimb, show t + w - (w - ρ / 8) = t + ρ / 8 by ring]
  ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ φ : N → ℂ} {o u : N → ℝ} {w ρ : ℝ} {k : ℕ}

/-- A map that differs from another by a multiple of the climb in the bands is a shifted one. -/
theorem isShifted_of_bandClimb (hρ : 0 < ρ) (hw : ρ / 8 ≤ w) (hu : ContinuousOn u P.side)
    (hφ : ∀ x ∈ P.side, φ x = φ₀ x * (Circle.exp (2 * π * u x) : ℂ))
    (hue : ∀ x ∈ P.edge, u x = k * bandClimb ρ (o x) (P.sign x)) : P.IsShifted φ₀ w o k φ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_isProfile_bandClimb hρ hw k
  exact ⟨a, b, u, ha, hb, hu, hφ, fun x hx => (hue x hx).trans (hab _ _)⟩

end FurtherTheorems.ZeroSurgery
