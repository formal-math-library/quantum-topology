/-
The pair of height and suture function of a rounded cut on two vectors.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Comparison

/-!
# The cut on a vector of growing gauge

Let a vector keep the height and the suture function of a piece and raise the gauge of a sheet.
It raises the height of the rounded cut, and at a zero of the suture function of the cut its
determinant with a second vector, on the height and the suture function of the cut, is a positive
multiple of `2 y² b - y a (c + 2)`: here `φ = c + y i` and `a`, `b` are the derivatives of the
height and the suture function of the piece along the second vector.  This is positive when `a`
has the sign opposite to `y` and `y b` is small against `a`.

## Main results

* `FloerLinks.Detection.cutHeight_deriv_pos`
* `FloerLinks.Detection.cut_det_pos`
* `FloerLinks.Detection.slope_pos`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The derivatives of the height and of the suture function of a rounded cut. -/
theorem cut_deriv (hφ : P.IsSheet φ) (δ : ℝ) (x : N) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (P.cutHeight φ δ) x v =
        Piece.cutGauge φ x * mvfderiv (𝓡 3) P.height x v +
          P.height x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x v ∧
      mvfderiv (𝓡 3) (P.cutSign φ) x v =
        (Piece.cutGauge φ x * mvfderiv (𝓡 3) P.sign x v +
            P.sign x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x v) -
          (P.height x * mvfderiv (𝓡 3) (fun z => (φ z).im) x v +
            (φ x).im * mvfderiv (𝓡 3) P.height x v) := by
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x (mvfderiv (𝓡 3) f x) := fun hf =>
    ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hG := hd (Piece.contMDiff_cutGauge hφ.contMDiff)
  have hH := hd P.isCompactSide.contMDiff
  constructor
  · have h := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      ((hG.mul hH).sub (hasMFDerivAt_const δ x)).mfderiv
    change mvfderiv (𝓡 3) (P.cutHeight φ δ) x v =
      (Piece.cutGauge φ x * mvfderiv (𝓡 3) P.height x v +
        P.height x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x v) - 0 at h
    rwa [sub_zero] at h
  · exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      ((hG.mul (hd P.contMDiff_sign)).sub
        (hH.mul (hd (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)))).mfderiv

/-- A vector that keeps the height and raises the gauge raises the height of the cut inside. -/
theorem cutHeight_deriv_pos (hφ : P.IsSheet φ) (δ : ℝ) {x : N} (hH : 0 < P.height x)
    {Z : TangentSpace (𝓡 3) x} (hZH : mvfderiv (𝓡 3) P.height x Z = 0)
    (hZG : 0 < mvfderiv (𝓡 3) (Piece.cutGauge φ) x Z) :
    0 < mvfderiv (𝓡 3) (P.cutHeight φ δ) x Z := by
  rw [(cut_deriv hφ δ x Z).1, hZH, mul_zero, zero_add]
  exact mul_pos hH hZG

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- At a zero of the suture function of the cut a vector that keeps the height and the suture
function of the piece and raises the gauge makes a positive pair with a vector of positive
slope. -/
theorem cut_det_pos (hφ : P.IsSheet φ) (δ : ℝ) {x : N} (hH : 0 < P.height x)
    (hs : P.cutSign φ x = 0) {Z W : TangentSpace (𝓡 3) x}
    (hZH : mvfderiv (𝓡 3) P.height x Z = 0) (hZT : mvfderiv (𝓡 3) P.sign x Z = 0)
    (hZG : 0 < mvfderiv (𝓡 3) (Piece.cutGauge φ) x Z)
    (hW : 0 < 2 * (φ x).im ^ 2 * mvfderiv (𝓡 3) P.sign x W -
      (φ x).im * mvfderiv (𝓡 3) P.height x W * ((φ x).re + 2)) :
    0 < mvfderiv (𝓡 3) (P.cutHeight φ δ) x Z * mvfderiv (𝓡 3) (P.cutSign φ) x W -
      mvfderiv (𝓡 3) (P.cutHeight φ δ) x W * mvfderiv (𝓡 3) (P.cutSign φ) x Z := by
  obtain ⟨hcd, hone, hg⟩ := circle_identities hφ hH
  obtain ⟨hCZ, hSZ⟩ := cut_deriv hφ δ x Z
  obtain ⟨hCW, hSW⟩ := cut_deriv hφ δ x W
  rw [hZH] at hCZ hSZ
  rw [hZT] at hSZ
  rw [hCZ, hCW, hSZ, hSW]
  obtain ⟨hcZ, hgZ⟩ := hcd Z
  obtain ⟨hcW, hgW⟩ := hcd W
  have hs0 : Piece.cutGauge φ x * P.sign x = P.height x * (φ x).im := sub_eq_zero.1 hs
  set G := Piece.cutGauge φ x
  set H := P.height x
  set T := P.sign x
  set c := (φ x).re
  set y := (φ x).im
  set gZ := mvfderiv (𝓡 3) (Piece.cutGauge φ) x Z
  set gW := mvfderiv (𝓡 3) (Piece.cutGauge φ) x W
  set cZ := mvfderiv (𝓡 3) (fun z => (φ z).re) x Z
  set cW := mvfderiv (𝓡 3) (fun z => (φ z).re) x W
  set yZ := mvfderiv (𝓡 3) (fun z => (φ z).im) x Z
  set yW := mvfderiv (𝓡 3) (fun z => (φ z).im) x W
  set a := mvfderiv (𝓡 3) P.height x W
  set b := mvfderiv (𝓡 3) P.sign x W
  have hy : y ≠ 0 := fun h => by
    have : c * cZ = 0 := by simpa [h] using hcZ
    have hc : c ≠ 0 := fun h' => by simp [h, h'] at hone
    rw [hgZ, (mul_eq_zero.1 this).resolve_left hc, mul_zero] at hZG
    exact lt_irrefl _ hZG
  have hc1 : c < 1 := by nlinarith [sq_nonneg (c - 1), mul_self_pos.2 hy]
  -- the two differentials of the map to the circle are proportional
  have hprop : gW * yZ - gZ * yW = 0 := by
    linear_combination yZ * hgW - yW * hgZ + (2 * (cW * yZ - cZ * yW)) * hone -
      2 * (c * yZ - y * cZ) * hcW + 2 * (c * yW - y * cW) * hcZ
  refine pos_of_mul_pos_right (a := y * y) ?_ (mul_self_nonneg _)
  have hkey : y * (G * yZ - 2 * y * gZ) = -gZ * ((1 - c) * (c + 2)) := by
    linear_combination (y * yZ) * hg + (2 - 2 * c) * hcZ + 4 * cZ * hone +
      ((1 - c) * (c + 2) - 2 * y ^ 2) * hgZ
  have hval : y * y * ((G * 0 + H * gZ) * (G * b + T * gW - (H * yW + y * a)) -
      (G * a + H * gW) * (G * 0 + T * gZ - (H * yZ + y * 0))) =
      H * gZ * ((1 - c) * (2 * y ^ 2 * b - y * a * (c + 2))) := by
    linear_combination y * y * (-(a * gZ)) * hs0 + y * y * (H * H) * hprop +
      a * H * y * hkey + y * y * H * gZ * b * hg
  rw [hval]
  exact mul_pos (mul_pos hH hZG) (mul_pos (by linarith) hW)

/-- A slope is positive when the derivative of the height has the sign opposite to `y` and bounds
that of the suture function, or vanishes and the suture function grows. -/
theorem slope_pos {c y a b C : ℝ} (hc : 0 ≤ c) (hy : y ≠ 0) (hya : y * a ≤ 0)
    (hC : |y| * C < 1) (hb : |b| ≤ C * |a|) (ha : a ≠ 0) :
    0 < 2 * y ^ 2 * b - y * a * (c + 2) := by
  have h1 : y ^ 2 * |b| ≤ |y| * |a| * (|y| * C) := by
    rw [← sq_abs y]
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg |y|)]
  have h2 : 0 < |y| * |a| := mul_pos (abs_pos.2 hy) (abs_pos.2 ha)
  have h3 : |y| * |a| * (|y| * C) < |y| * |a| * 1 := mul_lt_mul_of_pos_left hC h2
  have h4 : -(y * a) = |y| * |a| := by rw [← abs_mul, abs_of_nonpos hya]
  nlinarith [neg_abs_le b, mul_le_mul_of_nonneg_left (neg_abs_le b) (sq_nonneg y),
    mul_nonneg (mul_nonneg (abs_nonneg y) (abs_nonneg a)) hc]

end FloerLinks.Detection

end
