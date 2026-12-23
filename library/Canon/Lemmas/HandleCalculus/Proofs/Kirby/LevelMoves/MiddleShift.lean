/-
The middle loop of an exchange and its shifts.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.MiddleBlend

/-!
# Cores through the new core and their shifts

Cores in a manifold in which the circle of an exchange is surgered, of which one is the straight
middle loop through the new core.  Shifted along the middle to one side they are the cores of an
arc link.

## Main definitions

* `HandleCalculus.IsMiddleShift`, `HandleCalculus.shiftGerm`, `HandleCalculus.shiftArc`
* `HandleCalculus.loopTime`
* `HandleCalculus.IsMiddleCores`: cores with a straight middle loop, read in space.
* `HandleCalculus.coreFrame`: the tube of the new core turned to the middle line.

## Main results

* `HandleCalculus.coreFrame_polar`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A shift of the middle loop: periodic, small and only near the middle. -/
structure IsMiddleShift (r : ℝ) (D : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ D
  /-- The period is `2π`. -/
  periodic : Periodic D (2 * π)
  /-- It is small. -/
  abs_le : ∀ s, |D s| ≤ r
  /-- It lives near the middle. -/
  eq_zero : ∀ t ∈ Ioc (-π) π, 1 / 10 ≤ |t| → D t = 0

/-- Maps with the piece `i₀` shifted in the first normal coordinate. -/
def shiftGerm {X : Type*} {m : ℕ} (Γ : Fin m → ℝ × ℂ → X) (i₀ : Fin m) (D : ℝ → ℝ) (l : Fin m)
    (q : ℝ × ℂ) : X :=
  Γ l (q.1, q.2 + ((if l = i₀ then D q.1 else 0 : ℝ) : ℂ))

/-- The arc of a shift of the middle loop, the axis outside the window. -/
def shiftArc (D : ℝ → ℝ) (y : ℝ) : ℂ := ⟨-(4 / π) * (D (π / 4 * y) * Cerf.bump y), y⟩

/-- The time on the link at the parameter `s` of a tube: turned by a quarter on the piece which
moves. -/
def loopTime {m : ℕ} (i₀ l : Fin m) (s : ℝ) : ℝ :=
  if l = i₀ then middleTime s else s / (2 * π)

variable {G : ℝ → ℂ → E3} {W W' : SpatialFramedLink}
  {E : Fin W.numComponents ≃ Fin W'.numComponents} {i a : Fin W.numComponents} {σ : ℝ}
  {Z : ClosedOrientedManifold 3} {m : ℕ}

/-- Cores along the components `p` of the link of an exchange, seen in space through `χ`: the
piece `i₀` is straight in the tube `T` of the new core where it crosses it, and shifted to a side
they are the cores of an arc link. -/
structure IsMiddleCores (hex : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    (p : Fin m → Fin W.numComponents) (i₀ : Fin m) (χ : E3 → Z.carrier) (T : ℝ × ℂ → Z.carrier)
    (Γ : Fin m → ℝ × ℂ → Z.carrier) (e r : ℝ) : Prop where
  /-- The direction along the new core. -/
  sign : e = 1 ∨ e = -1
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The radius is small. -/
  radius_le : r ≤ 1 / 10
  /-- The middle loop is straight near the new core. -/
  window : ∀ (s : ℝ) (w : ℂ), |s| ≤ 1 / 10 → ‖w‖ ≤ r →
    Γ i₀ (s, w) = T (e * w.im, s + w.re * Complex.I)
  /-- Only the middle meets the new core. -/
  only : ∀ l s t, Γ l (s, 0) = T (t, 0) → l = i₀ ∧ ∃ n : ℤ, s = n * (2 * π)
  /-- The shifts are cores. -/
  isCores : ∀ D, IsMiddleShift r D → Cerf.IsCores (shiftGerm Γ i₀ D)
  /-- Shifted off the new core they are read in space as an arc link. -/
  band : ∀ D, IsMiddleShift r D → D 0 ≠ 0 → ∃ hp : IsArc (shiftArc D), ∀ l s,
    tangentMap (𝓡 3) (𝓡 3) χ (⟨(arcLink hex hp 1).curve (p l) (loopTime i₀ l s),
        (arcLink hex hp 1).framing (p l) (loopTime i₀ l s)⟩ : TangentBundle (𝓡 3) E3) =
      ⟨shiftGerm Γ i₀ D l (s, 0),
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (shiftGerm Γ i₀ D l) (s, 0) ((0 : ℝ), (1 : ℂ))⟩

/-- The tube `Q` of a new core with period `2π`, turned and scaled to the middle line. -/
def coreFrame {X : Type*} (Q : ℝ × ℂ → X) (q : ℝ × ℂ) : X :=
  Q (q.1 / (2 * π), ((10 / 9 * (4 / π) : ℝ) : ℂ) * Complex.I * q.2)

/-- Near the new core the turned tube reads space in the coordinates polar along the circle, when
the circle is surgered in the coordinates `G` narrowed to nine tenths. -/
theorem coreFrame_polar {χ : E3 → Z.carrier}
    {Q : ℝ × ℂ → Z.carrier}
    (hQ : ∀ t u r : ℝ, 0 < r → Q (t, r * Canon.unitPoint u) =
      χ (G u ((9 / 10 : ℝ) • Cerf.squeeze (r * Canon.unitPoint t))))
    {h : ℝ} {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 3 / 5) :
    coreFrame Q (2 * π * h, z) = χ (polarTube G (h, (4 / π : ℝ) • (Complex.I * z))) := by
  set ζ : ℂ := (4 / π : ℝ) • (Complex.I * z)
  have hζ : ζ ≠ 0 :=
    smul_ne_zero (div_pos four_pos pi_pos).ne' (mul_ne_zero Complex.I_ne_zero hz)
  have hn : ‖ζ‖ ≤ 9 / 10 := by
    simp only [ζ, norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs,
      abs_of_pos (div_pos four_pos pi_pos)]
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    nlinarith [pi_gt_three]
  have hu : ((10 / 9 * ‖ζ‖ : ℝ) : ℂ) * Canon.unitPoint (ζ.arg / (2 * π)) =
      ((10 / 9 * (4 / π) : ℝ) : ℂ) * Complex.I * z := by
    rw [Canon.unitPoint_eq_exp, mul_div_cancel₀ _ two_pi_pos.ne', Complex.ofReal_mul,
      mul_assoc, Complex.norm_mul_exp_arg_mul_I]
    simp only [ζ, Complex.real_smul]
    push_cast
    ring
  rw [coreFrame, mul_div_cancel_left₀ _ two_pi_pos.ne', ← hu,
    hQ h _ _ (mul_pos (by norm_num) (norm_pos_iff.2 hζ)), Cerf.squeeze_of_norm_le]
  · simp only [polarTube, Complex.real_smul]
    congr 2
    push_cast
    ring
  · rw [norm_mul, Canon.norm_unitPoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    linarith

end HandleCalculus

end
