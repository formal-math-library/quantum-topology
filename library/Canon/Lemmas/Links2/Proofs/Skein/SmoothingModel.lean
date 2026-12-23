/-
The arcs and the bands of the two smoothings of a crossing.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.CornerShapes
import Canon.Published2.KauffmanBracket.Smoothing
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The standard pictures of the smoothings of a crossing

The picture `Canon.Skein.SpaceBracket.smoothingModel σ` of a smoothing of a crossing consists of two
arcs of a horizontal plane, whose framings are given apart.  The official
`Published2.KauffmanBracket.smoothingModel s` consists of two flat bands.  A diffeomorphism of space
carries the arcs to the centre lines of the bands.  It stretches the direction across one diagonal,
by factors that depend on the coordinate along this diagonal and are one where that is large.

## Main results

* `Published2.Links.KauffmanBracket.smoothingModel_eq`: the official picture is swept out by the
  segments across the arcs, moved by the diffeomorphism.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Published2.Links.KauffmanBracket

open Skein (smoothAbs)
open Canon.Skein (smoothingWidth)

/-- The sign of a smoothing, `1` for the smoothing `L₀` and `-1` for `L∞`. -/
def sign (s : Bool) : ℝ := if s then -1 else 1

/-- The square of the sign is one. -/
theorem sign_mul_sign (s : Bool) : sign s * sign s = 1 := by
  cases s <;> norm_num [sign]

/-- The plane map which multiplies the coordinate across the diagonal of a smoothing by a function
of the coordinate along it. -/
def stretch (s : Bool) (r : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 - sign s * ((r (p 1 + sign s * p 0) - 1) * (p 1 - sign s * p 0)) / 2,
    p 1 + (r (p 1 + sign s * p 0) - 1) * (p 1 - sign s * p 0) / 2, p 2]

/-- The coordinates of a stretched point along and across the diagonal. -/
theorem stretch_apply (s : Bool) (r : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    stretch s r p 1 + sign s * stretch s r p 0 = p 1 + sign s * p 0 ∧
      stretch s r p 1 - sign s * stretch s r p 0 =
        r (p 1 + sign s * p 0) * (p 1 - sign s * p 0) ∧ stretch s r p 2 = p 2 := by
  have h := sign_mul_sign s
  have h0 : stretch s r p 0 =
    p 0 - sign s * ((r (p 1 + sign s * p 0) - 1) * (p 1 - sign s * p 0)) / 2 := rfl
  have h1 : stretch s r p 1 =
    p 1 + (r (p 1 + sign s * p 0) - 1) * (p 1 - sign s * p 0) / 2 := rfl
  refine ⟨?_, ?_, rfl⟩ <;> rw [h0, h1]
  · linear_combination -((r (p 1 + sign s * p 0) - 1) * (p 1 - sign s * p 0)) / 2 * h
  · linear_combination ((r (p 1 + sign s * p 0) - 1) * (p 1 - sign s * p 0)) / 2 * h

/-- Two points of space with the same coordinates along and across the diagonal and the same height
are equal. -/
theorem ext_diagonal (s : Bool) {p q : EuclideanSpace ℝ (Fin 3)}
    (h : p 1 + sign s * p 0 = q 1 + sign s * q 0) (h' : p 1 - sign s * p 0 = q 1 - sign s * q 0)
    (h2 : p 2 = q 2) : p = q := by
  have h0 : p 0 = q 0 := by
    linear_combination sign s / 2 * h - sign s / 2 * h' - (p 0 - q 0) * sign_mul_sign s
  have h1 : p 1 = q 1 := by linarith
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- Stretching by a smooth function is smooth. -/
theorem contDiff_stretch (s : Bool) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (stretch s r) := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have h0 := h 0
  have h1 := h 1
  fin_cases i
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      p 0 - sign s * ((r (p 1 + sign s * p 0) - 1) * (p 1 - sign s * p 0)) / 2
    fun_prop
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      p 1 + (r (p 1 + sign s * p 0) - 1) * (p 1 - sign s * p 0) / 2
    fun_prop
  · exact h 2

/-- Stretching by a function undoes stretching by its inverse. -/
theorem stretch_stretch (s : Bool) {r r' : ℝ → ℝ} (h : ∀ u, r u * r' u = 1)
    (p : EuclideanSpace ℝ (Fin 3)) : stretch s r (stretch s r' p) = p := by
  obtain ⟨h1, h2, h3⟩ := stretch_apply s r' p
  obtain ⟨h4, h5, h6⟩ := stretch_apply s r (stretch s r' p)
  refine ext_diagonal s (h4.trans h1) ?_ (h6.trans h3)
  rw [h5, h1, h2, ← mul_assoc, h, one_mul]

/-- The diffeomorphism of space that carries the arcs of a smoothing to the centre lines of the
official bands. -/
def straighten (s : Bool) : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := stretch s fun u => smoothAbs u / smoothingWidth u
  invFun := stretch s fun u => smoothingWidth u / smoothAbs u
  left_inv := stretch_stretch s fun u => by
    have := (Skein.smoothAbs_pos u).ne'
    have := (Canon.Skein.smoothingWidth_pos u).ne'
    field_simp
  right_inv := stretch_stretch s fun u => by
    have := (Skein.smoothAbs_pos u).ne'
    have := (Canon.Skein.smoothingWidth_pos u).ne'
    field_simp
  contMDiff_toFun := (contDiff_stretch s (Skein.contDiff_smoothAbs.div
    Canon.Skein.contDiff_smoothingWidth fun u => (Canon.Skein.smoothingWidth_pos u).ne')).contMDiff
  contMDiff_invFun := (contDiff_stretch s (Canon.Skein.contDiff_smoothingWidth.div
    Skein.contDiff_smoothAbs fun u => (Skein.smoothAbs_pos u).ne')).contMDiff

/-- The diffeomorphism fixes the points whose coordinate along the diagonal has an absolute value of
at least `√2`. -/
theorem straighten_eq_self (s : Bool) {p : EuclideanSpace ℝ (Fin 3)}
    (h : 2 ≤ (p 1 + sign s * p 0) ^ 2) : straighten s p = p := by
  obtain ⟨h1, h2, h3⟩ := stretch_apply s (fun u => smoothAbs u / smoothingWidth u) p
  refine ext_diagonal s h1 (h2.trans ?_) h3
  rw [Skein.smoothAbs_eq_abs (by rwa [← sq]), Canon.Skein.smoothingWidth_eq_abs
    (Canon.Skein.bend_eq_zero (by linarith)), div_self, one_mul]
  exact abs_ne_zero.2 fun h0 => by norm_num [h0] at h

/-- The arcs of a smoothing in the coordinates along and across the diagonal. -/
theorem mem_smoothingModel_iff (s : Bool) {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ Canon.Skein.SpaceBracket.smoothingModel (sign s) ↔
      |q 1 - sign s * q 0| = smoothingWidth (q 1 + sign s * q 0) ∧ q 2 = 0 := by
  have h := sign_mul_sign s
  refine and_congr_left' ?_
  rw [← sq_eq_sq₀ (abs_nonneg _) (Canon.Skein.smoothingWidth_pos _).le, sq_abs,
    Canon.Skein.sq_smoothingWidth, show (q 0 + sign s * q 1) ^ 2 = (q 1 + sign s * q 0) ^ 2 by
      linear_combination (q 1 ^ 2 - q 0 ^ 2) * h]
  constructor <;> intro h'
  · linear_combination -4 * sign s * h' + 4 * Canon.Skein.bend ((q 1 + sign s * q 0) ^ 2) * h
  · linear_combination -sign s / 4 * h' - q 0 * q 1 * h

/-- The official bands of a smoothing in the coordinates along and across the diagonal. -/
theorem mem_official_iff (s : Bool) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ Published2.KauffmanBracket.smoothingModel s ↔
      p 2 = 0 ∧ |(|p 1 - sign s * p 0|) - smoothAbs (p 1 + sign s * p 0)| ≤ 1 / 2 := by
  cases s
  · simp [Published2.KauffmanBracket.smoothingModel, Skein.zeroSmoothing, sign, add_comm]
  · simp [Published2.KauffmanBracket.smoothingModel, Skein.inftySmoothing, sign, add_comm,
      sub_eq_add_neg]

/-- **The two pictures of a smoothing.**  The official bands are swept out by the segments across
the arcs of the proofs, moved by the diffeomorphism: a point of the bands lies in the plane of the
arcs, at the same place along the diagonal as a point of an arc, and its coordinate across the
diagonal differs from that of the point by at most `1 / 2`. -/
theorem smoothingModel_eq (s : Bool) : Published2.KauffmanBracket.smoothingModel s =
    {p | ∃ q ∈ straighten s '' Canon.Skein.SpaceBracket.smoothingModel (sign s),
      p 1 + sign s * p 0 = q 1 + sign s * q 0 ∧
        |(p 1 - sign s * p 0) - (q 1 - sign s * q 0)| ≤ 1 / 2 ∧ p 2 = q 2} := by
  ext p
  rw [mem_official_iff]
  constructor
  · rintro ⟨h2, h⟩
    -- the point of the centre line at the same place along the diagonal, on the same side
    have hS := Skein.one_le_smoothAbs (p 1 + sign s * p 0)
    set S := smoothAbs (p 1 + sign s * p 0)
    have hv : |p 1 - sign s * p 0| ≠ 0 := by linarith [(abs_le.1 h).1]
    obtain ⟨h3, h4, h5⟩ := stretch_apply s (fun _ => S / |p 1 - sign s * p 0|) p
    set q := stretch s (fun _ => S / |p 1 - sign s * p 0|) p
    refine ⟨q, ⟨(straighten s).symm q, (mem_smoothingModel_iff s).2 ?_,
      (straighten s).apply_symm_apply q⟩, h3.symm, ?_, h5.symm⟩
    · obtain ⟨h6, h7, h8⟩ := stretch_apply s (fun u => smoothingWidth u / smoothAbs u) q
      have hW := Canon.Skein.smoothingWidth_pos (p 1 + sign s * p 0)
      refine ⟨(congrArg abs h7).trans (Eq.trans ?_ (congrArg smoothingWidth (h6.trans h3).symm)),
        (h8.trans h5).trans h2⟩
      rw [h3, h4, abs_mul, abs_mul, abs_div, abs_div, abs_abs, div_mul_cancel₀ _ hv,
        abs_of_pos hW, div_mul_cancel₀ _ (abs_ne_zero.2 (by linarith : S ≠ 0))]
    · rw [h4]
      rcases abs_choice (p 1 - sign s * p 0) with h6 | h6 <;> rw [h6] at h hv ⊢
      · rwa [div_mul_cancel₀ _ hv]
      · rw [div_neg, neg_mul, div_mul_cancel₀ _ (neg_ne_zero.1 hv), ← abs_neg]
        convert h using 2
        ring
  · rintro ⟨_, ⟨q, hq, rfl⟩, hu, hv, h2⟩
    obtain ⟨hq, hq2⟩ := (mem_smoothingModel_iff s).1 hq
    obtain ⟨h3, h4, h5⟩ := stretch_apply s (fun u => smoothAbs u / smoothingWidth u) q
    have hW := Canon.Skein.smoothingWidth_pos (q 1 + sign s * q 0)
    have hS := Skein.smoothAbs_pos (q 1 + sign s * q 0)
    refine ⟨(h2.trans h5).trans hq2, ?_⟩
    have h6 : |straighten s q 1 - sign s * straighten s q 0| =
        smoothAbs (p 1 + sign s * p 0) := by
      refine (congrArg abs h4).trans ?_
      rw [hu, abs_mul, hq, abs_of_pos (div_pos hS hW), div_mul_cancel₀ _ hW.ne']
      exact congrArg smoothAbs h3.symm
    rw [← h6]
    exact (abs_abs_sub_abs_le _ _).trans hv

end Published2.Links.KauffmanBracket
