/-
The product of the 2-sphere and the disc is the 0-trace of the unknot.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Kirby.DiscPoint
import Canon.Lemmas.Kirby.DottedUnknot
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Knot.GreatCircleDisc
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# `S² × D²` is the 0-trace of the unknot

Write `a = |u|²`, `b = |v|²` for a point `(u, v)` of the bidisc.  The map
`(u, v) ↦ (√(1 - b/2) u, √(1 - a/2) v)` carries the bidisc onto the ball `B⁴` and the solid torus
`∂D² × D²` onto the tube `|w|² ≤ 1/2` of the great circle; its inverse is smooth off the torus
`|z|² = |w|² = 1/2`.  Composed with the inverse of this map, the northern hemisphere times the
disc is the ball of the trace, and the southern hemisphere times the disc is the handle, the disc
coordinate of the handle being stretched by `b ↦ √(2/(1 + |b|²)) b`.

## Main results

* `Kirby.UnknotZeroTrace.traceHomeomorph`: the trace of the standard tube is `S² × D²`.
* `Kirby.UnknotZeroTrace.isLocalDiffeomorphWithinAt_ballMap`,
  `Kirby.UnknotZeroTrace.isLocalDiffeomorphWithinAt_handleMap`: off the corner the two maps are
  local diffeomorphisms up to the boundary.
* `Kirby.UnknotZeroTrace.exists_orientation`: the map of the ball is orientation-preserving for
  one of the orientations.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module

noncomputable section

namespace Kirby.UnknotZeroTrace


/-- The square modulus of the coordinate `u` of a point of the ball. -/
def uSq (p : R4) : ℝ := (2 + fstSq p - sndSq p - √(disc p)) / 2

/-- The square modulus of the coordinate `v` of a point of the ball. -/
def vSq (p : R4) : ℝ := (2 + sndSq p - fstSq p - √(disc p)) / 2

/-- The point of `ℝ²` with the coordinates of a complex number. -/
def toPlane (z : ℂ) : R2 := !₂[z.re, z.im]

/-- The passage from `ℂ` to `ℝ²` keeps the norm. -/
theorem norm_toPlane_sq (z : ℂ) : ‖toPlane z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [toPlane, Real.norm_eq_abs, sq]

/-- The passage from `ℂ` to `ℝ²` is smooth. -/
theorem contDiff_toPlane : ContDiff ℝ ∞ toPlane := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff

/-- The complex number with the given real and imaginary parts. -/
def cmk (x y : ℝ) : ℂ := ⟨x, y⟩

/-- The real part of the built number is the first entry. -/
@[simp] theorem cmk_re (x y : ℝ) : (cmk x y).re = x := rfl

/-- The imaginary part of the built number is the second entry. -/
@[simp] theorem cmk_im (x y : ℝ) : (cmk x y).im = y := rfl

/-- Scaling the built number scales both entries. -/
theorem smul_cmk (r x y : ℝ) : r • cmk x y = cmk (r * x) (r * y) :=
  Complex.ext (Complex.smul_re r _) (Complex.smul_im r _)

/-- Building a complex number from two reals is smooth. -/
theorem contDiff_cmk : ContDiff ℝ ∞ fun q : ℝ × ℝ => cmk q.1 q.2 :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff

/-- The first pair of coordinates has nonnegative square modulus. -/
theorem fstSq_nonneg (p : R4) : 0 ≤ fstSq p := by unfold fstSq; positivity

/-- The second pair of coordinates has nonnegative square modulus. -/
theorem sndSq_nonneg (p : R4) : 0 ≤ sndSq p := by unfold sndSq; positivity

/-- The two square moduli add up to the squared norm. -/
theorem fstSq_add_sndSq (p : R4) : fstSq p + sndSq p = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [fstSq, sndSq, Real.norm_eq_abs, sq_abs]
  ring

/-- On the ball the two square moduli add up to at most one. -/
theorem fstSq_add_sndSq_le {p : R4} (hp : ‖p‖ ≤ 1) : fstSq p + sndSq p ≤ 1 := by
  rw [fstSq_add_sndSq]
  exact pow_le_one₀ (norm_nonneg p) hp

/-- The facts used on the closed ball about the square moduli of the two coordinates. -/
theorem sq_spec {p : R4} (hp : ‖p‖ ≤ 1) :
    0 ≤ uSq p ∧ uSq p ≤ 1 ∧ 0 ≤ vSq p ∧ vSq p ≤ 1 ∧
      uSq p * (1 - vSq p / 2) = fstSq p ∧ vSq p * (1 - uSq p / 2) = sndSq p := by
  have hA := fstSq_nonneg p
  have hB := sndSq_nonneg p
  have hAB := fstSq_add_sndSq_le hp
  have hD : disc p = (fstSq p - sndSq p) ^ 2 + 4 * (1 - fstSq p - sndSq p) := by
    unfold disc; ring
  have hD0 : 0 ≤ disc p := by nlinarith [sq_nonneg (fstSq p - sndSq p)]
  have hs := Real.sq_sqrt hD0
  have hs0 := Real.sqrt_nonneg (disc p)
  have h1 : |fstSq p - sndSq p| ≤ √(disc p) :=
    Real.abs_le_sqrt (by rw [hD]; linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 h1
  have h3 : √(disc p) ≤ 2 + fstSq p - sndSq p :=
    Real.sqrt_le_iff.2 ⟨by linarith, by unfold disc; linarith⟩
  have h4 : √(disc p) ≤ 2 + sndSq p - fstSq p :=
    Real.sqrt_le_iff.2 ⟨by linarith, by rw [hD]; nlinarith⟩
  unfold uSq vSq
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩ <;>
    (unfold disc at hs ⊢; nlinarith)

/-- The normalising denominator of `v` is positive on the ball. -/
theorem one_sub_uSq_pos {p : R4} (hp : ‖p‖ ≤ 1) : 0 < 1 - uSq p / 2 := by
  linarith [(sq_spec hp).2.1]

/-- The normalising denominator of `u` is positive on the ball. -/
theorem one_sub_vSq_pos {p : R4} (hp : ‖p‖ ≤ 1) : 0 < 1 - vSq p / 2 := by
  linarith [(sq_spec hp).2.2.2.1]

/-- The coordinate `u` of a point of the ball. -/
def uCoord (p : R4) : ℂ := (√(1 - vSq p / 2))⁻¹ • cmk (p 0) (p 1)

/-- The coordinate `v` of a point of the ball. -/
def vCoord (p : R4) : R2 :=
  (√(1 - uSq p / 2))⁻¹ • toPlane (cmk (p 2) (p 3))

/-- The squared norm of the coordinate `u` is `uSq`. -/
theorem norm_uCoord_sq {p : R4} (hp : ‖p‖ ≤ 1) : ‖uCoord p‖ ^ 2 = uSq p := by
  have h := (sq_spec hp).2.2.2.2.1
  have hz : ‖cmk (p 0) (p 1)‖ ^ 2 = fstSq p := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [fstSq]
    ring
  rw [uCoord, norm_smul, mul_pow, hz, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (one_sub_vSq_pos hp).le, ← h]
  have h2 : 2 - vSq p ≠ 0 := by linarith [one_sub_vSq_pos hp]
  field_simp

/-- The squared norm of the coordinate `v` is `vSq`. -/
theorem norm_vCoord_sq {p : R4} (hp : ‖p‖ ≤ 1) : ‖vCoord p‖ ^ 2 = vSq p := by
  have h := (sq_spec hp).2.2.2.2.2
  have hz : ‖cmk (p 2) (p 3)‖ ^ 2 = sndSq p := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sndSq]
    ring
  rw [vCoord, norm_smul, mul_pow, norm_toPlane_sq, hz, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (one_sub_uSq_pos hp).le, ← h]
  have h2 : 2 - uSq p ≠ 0 := by linarith [one_sub_uSq_pos hp]
  field_simp

/-- The coordinate `u` has norm at most one on the ball. -/
theorem norm_uCoord_le {p : R4} (hp : ‖p‖ ≤ 1) : ‖uCoord p‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).1 ((norm_uCoord_sq hp).trans_le (sq_spec hp).2.1)

/-- The coordinate `v` has norm at most one on the ball. -/
theorem norm_vCoord_le {p : R4} (hp : ‖p‖ ≤ 1) : ‖vCoord p‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).1 ((norm_vCoord_sq hp).trans_le (sq_spec hp).2.2.2.1)

/-- The inverse stereographic projection from the pole `(0, 0, -s)`, for `s = ±1`. -/
def capVec (s : ℝ) (u : ℂ) : R3 :=
  (1 + ‖u‖ ^ 2)⁻¹ • !₂[2 * u.re, 2 * u.im, s * (1 - ‖u‖ ^ 2)]

/-- The three entries of the inverse stereographic projection. -/
theorem capVec_apply (s : ℝ) (u : ℂ) :
    capVec s u 0 = (1 + ‖u‖ ^ 2)⁻¹ * (2 * u.re) ∧ capVec s u 1 = (1 + ‖u‖ ^ 2)⁻¹ * (2 * u.im) ∧
      capVec s u 2 = (1 + ‖u‖ ^ 2)⁻¹ * (s * (1 - ‖u‖ ^ 2)) := by
  simp [capVec]

/-- The inverse stereographic projection lands in the unit sphere. -/
theorem capVec_mem {s : ℝ} (hs : s ^ 2 = 1) (u : ℂ) :
    capVec s u ∈ sphere (0 : R3) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  obtain ⟨h0, h1, h2⟩ := capVec_apply s u
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
  have hn : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hu : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  field_simp
  rw [hs]
  linear_combination -4 * hu

/-- The inverse stereographic projection from the pole `(0, 0, -s)` as a map into the sphere. -/
def cap (s : ℝ) (hs : s ^ 2 = 1) (u : ℂ) : (sphere (0 : R3) 1) := ⟨capVec s u, capVec_mem hs u⟩

/-- The inverse stereographic projection is smooth. -/
theorem contDiff_capVec (s : ℝ) : ContDiff ℝ ∞ (capVec s) := by
  unfold capVec
  refine ContDiff.smul ((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun u => by positivity) ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff
  · exact contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The inverse stereographic projection is smooth as a map to the sphere. -/
theorem contMDiff_cap {s : ℝ} (hs : s ^ 2 = 1) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (cap s hs) := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contDiff_capVec s).contMDiff.codRestrict_sphere (capVec_mem hs)

/-- The stereographic projection from the pole `(0, 0, -s)`. -/
def capInv (s : ℝ) (y : R3) : ℂ :=
  (1 + s * y 2)⁻¹ • cmk (y 0) (y 1)

/-- The height above the pole of an inverse projection. -/
theorem one_add_capVec_two {s : ℝ} (hs : s ^ 2 = 1) (u : ℂ) :
    1 + s * capVec s u 2 = 2 / (1 + ‖u‖ ^ 2) := by
  rw [(capVec_apply s u).2.2]
  have hn : 0 < 1 + ‖u‖ ^ 2 := by positivity
  field_simp
  rw [hs]
  ring

/-- Projecting an inverse projection gives the point back. -/
theorem capInv_capVec {s : ℝ} (hs : s ^ 2 = 1) (u : ℂ) : capInv s (capVec s u) = u := by
  have hn : (1 + ‖u‖ ^ 2) ≠ 0 := by positivity
  obtain ⟨h0, h1, -⟩ := capVec_apply s u
  unfold capInv
  rw [one_add_capVec_two hs, h0, h1]
  rw [smul_cmk]
  apply Complex.ext <;> simp only [cmk_re, cmk_im] <;> field_simp

/-- Off the pole the inverse projection undoes the projection. -/
theorem cap_capInv {s : ℝ} (hs : s ^ 2 = 1) (y : (sphere (0 : R3) 1)) (hy : 0 < 1 + s * y.1 2) :
    cap s hs (capInv s y.1) = y := by
  have hn : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 y.2
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hne := hy.ne'
  have hu : ‖capInv s y.1‖ ^ 2 = (1 - s * y.1 2) / (1 + s * y.1 2) := by
    rw [capInv, norm_smul, mul_pow, Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs,
      sq_abs, inv_pow]
    simp only
    simp
    field_simp
    linear_combination hn - y.1 2 ^ 2 * (-hs)
  have h2 : 1 + ‖capInv s y.1‖ ^ 2 = 2 / (1 + s * y.1 2) := by
    rw [hu]; field_simp; ring
  have h3 : 1 - ‖capInv s y.1‖ ^ 2 = 2 * (s * y.1 2) / (1 + s * y.1 2) := by
    rw [hu]; field_simp; ring
  apply Subtype.ext
  obtain ⟨h0, h1, h2'⟩ := capVec_apply s (capInv s y.1)
  ext i
  fin_cases i
  · change capVec s (capInv s y.1) 0 = y.1 0
    rw [h0, h2]
    rw [capInv, smul_cmk]
    simp only [cmk_re]
    field_simp
  · change capVec s (capInv s y.1) 1 = y.1 1
    rw [h1, h2]
    rw [capInv, smul_cmk]
    simp only [cmk_im]
    field_simp
  · change capVec s (capInv s y.1) 2 = y.1 2
    rw [h2', h3, h2]
    field_simp
    rw [hs]
    ring

/-- The map of the ball: the northern hemisphere times the disc. -/
def ballMap (p : R4) : Space := (cap 1 (by norm_num) (uCoord p), toDisc (vCoord p))

/-- The stretched disc coordinate of the handle. -/
def stretch (b : ℂ) : R2 := √(2 / (1 + ‖b‖ ^ 2)) • toPlane b

/-- The squared norm of the stretched coordinate. -/
theorem norm_stretch_sq (b : ℂ) : ‖stretch b‖ ^ 2 = 2 / (1 + ‖b‖ ^ 2) * ‖b‖ ^ 2 := by
  rw [stretch, norm_smul, mul_pow, norm_toPlane_sq, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]

/-- The stretched coordinate has norm at most one on the closed disc. -/
theorem norm_stretch_le {b : ℂ} (hb : ‖b‖ ≤ 1) : ‖stretch b‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_stretch_sq, div_mul_eq_mul_div,
    div_le_one (by positivity)]
  nlinarith [pow_le_one₀ (n := 2) (norm_nonneg b) hb]

/-- The map of the handle: the southern hemisphere times the disc. -/
def handleMap (q : ℂ × ℂ) : Space := (cap (-1) (by norm_num) q.1, toDisc (stretch q.2))

/-- The inverse of the map of the ball. -/
def ballBack (w : R3 × R2) : R4 :=
  !₂[√(1 - ‖w.2‖ ^ 2 / 2) * (capInv 1 w.1).re, √(1 - ‖w.2‖ ^ 2 / 2) * (capInv 1 w.1).im,
    √(1 - ‖capInv 1 w.1‖ ^ 2 / 2) * w.2 0, √(1 - ‖capInv 1 w.1‖ ^ 2 / 2) * w.2 1]

/-- The inverse of the map of the handle. -/
def handleBack (w : R3 × R2) : ℂ × ℂ :=
  (capInv (-1) w.1, (√(2 - ‖w.2‖ ^ 2))⁻¹ • cmk (w.2 0) (w.2 1))

/-- The coordinates in `ℝ³ × ℝ²` of a point of `S² × D²`. -/
def coords (x : Space) : R3 × R2 := (x.1.1, x.2.val)

/-- The coordinates of the image of a point of the ball. -/
theorem coords_ballMap {p : R4} (hp : ‖p‖ ≤ 1) :
    coords (ballMap p) = (capVec 1 (uCoord p), vCoord p) :=
  Prod.ext rfl (val_toDisc (norm_vCoord_le hp))

/-- The coordinates of the image of a point of the handle. -/
theorem coords_handleMap {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 1) :
    coords (handleMap q) = (capVec (-1) q.1, stretch q.2) :=
  Prod.ext rfl (val_toDisc (norm_stretch_le hq))

/-- The inverse of the map of the ball recovers the point. -/
theorem ballBack_ballMap {p : R4} (hp : ‖p‖ ≤ 1) : ballBack (coords (ballMap p)) = p := by
  rw [coords_ballMap hp]
  unfold ballBack
  rw [capInv_capVec (by norm_num), norm_vCoord_sq hp, norm_uCoord_sq hp]
  have h1 := (Real.sqrt_pos.2 (one_sub_uSq_pos hp)).ne'
  have h2 := (Real.sqrt_pos.2 (one_sub_vSq_pos hp)).ne'
  ext i
  fin_cases i <;>
    simp [uCoord, vCoord, toPlane, mul_inv_cancel_left₀ h1, mul_inv_cancel_left₀ h2]

/-- The inverse of the map of the handle recovers the point. -/
theorem handleBack_handleMap {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 1) :
    handleBack (coords (handleMap q)) = q := by
  rw [coords_handleMap hq]
  unfold handleBack
  rw [capInv_capVec (by norm_num), norm_stretch_sq]
  have hn : 0 < 1 + ‖q.2‖ ^ 2 := by positivity
  have h1 : 2 - 2 / (1 + ‖q.2‖ ^ 2) * ‖q.2‖ ^ 2 = 2 / (1 + ‖q.2‖ ^ 2) := by
    field_simp; ring
  have h2 := (Real.sqrt_pos.2 (div_pos two_pos hn)).ne'
  rw [h1]
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;>
    simp [stretch, toPlane] <;> field_simp

/-- On the attaching region the two maps agree. -/
theorem ballMap_handleFun {q : ℂ × ℂ} (ha : ‖q.1‖ = 1) (hb : ‖q.2‖ ≤ 1) :
    ballMap (DottedUnknot.handleFun q) = handleMap q := by
  have hn : 0 < 1 + ‖q.2‖ ^ 2 := by positivity
  have hB : sndSq (DottedUnknot.handleFun q) = ‖q.2‖ ^ 2 / (1 + ‖q.2‖ ^ 2) := by
    rw [sndSq, ← DottedCircle.norm_secondCoord_sq, DottedUnknot.norm_secondCoord_handleFun_sq]
  have hA : fstSq (DottedUnknot.handleFun q) = 1 / (1 + ‖q.2‖ ^ 2) := by
    have h := fstSq_add_sndSq (DottedUnknot.handleFun q)
    rw [hB, DottedUnknot.norm_handleFun_sq, ha] at h
    rw [one_pow] at h
    field_simp at h ⊢
    linarith
  have hb2 : ‖q.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  have hd : √(disc (DottedUnknot.handleFun q)) =
      (1 - ‖q.2‖ ^ 2) / (1 + ‖q.2‖ ^ 2) := by
    rw [show disc (DottedUnknot.handleFun q) = ((1 - ‖q.2‖ ^ 2) / (1 + ‖q.2‖ ^ 2)) ^ 2 by
        rw [disc, hA, hB]; field_simp; ring,
      Real.sqrt_sq (div_nonneg (by linarith) hn.le)]
  have hu : uSq (DottedUnknot.handleFun q) = 1 := by
    rw [uSq, hd, hA, hB]; field_simp; ring
  have hv : 1 - vSq (DottedUnknot.handleFun q) / 2 = 1 / (1 + ‖q.2‖ ^ 2) := by
    rw [vSq, hd, hA, hB]; field_simp; ring
  obtain ⟨c0, c1, c2, c3⟩ := DottedUnknot.handleFun_apply q
  have hs := (Real.sqrt_pos.2 hn).ne'
  have hU : uCoord (DottedUnknot.handleFun q) = q.1 := by
    rw [uCoord, hv, c0, c1, Real.sqrt_div' _ hn.le, Real.sqrt_one]
    apply Complex.ext <;> simp <;> field_simp
  have hV : vCoord (DottedUnknot.handleFun q) = stretch q.2 := by
    rw [vCoord, hu, c2, c3, stretch, Real.sqrt_div' _ hn.le]
    norm_num
    ext i
    fin_cases i <;> simp [toPlane] <;> field_simp
  refine Prod.ext (Subtype.ext ?_) (congrArg toDisc hV)
  change capVec 1 (uCoord _) = capVec (-1) q.1
  rw [hU, capVec, capVec, ha]
  norm_num

/-- A point of the ball and a point of the handle with the same image are glued in the trace. -/
theorem eq_handleFun_of_ballMap_eq {p : R4} {q : ℂ × ℂ} (hp : ‖p‖ ≤ 1) (ha : ‖q.1‖ ≤ 1)
    (hb : ‖q.2‖ ≤ 1) (h : ballMap p = handleMap q) :
    ‖q.1‖ = 1 ∧ p = DottedUnknot.handleFun q := by
  have h2 : capVec 1 (uCoord p) 2 = capVec (-1) q.1 2 :=
    congrArg (fun x : Space => x.1.1 2) h
  rw [(capVec_apply _ _).2.2, (capVec_apply _ _).2.2] at h2
  have hu := pow_le_one₀ (n := 2) (norm_nonneg _) (norm_uCoord_le hp)
  have hu0 : 0 < 1 + ‖uCoord p‖ ^ 2 := by positivity
  have hq0 : 0 < 1 + ‖q.1‖ ^ 2 := by positivity
  have ha2 := pow_le_one₀ (n := 2) (norm_nonneg _) ha
  field_simp at h2
  have h1 : ‖q.1‖ ^ 2 = 1 := by nlinarith
  have ha' : ‖q.1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  refine ⟨ha', ?_⟩
  rw [← ballMap_handleFun ha' hb] at h
  rw [← ballBack_ballMap hp, h, ballBack_ballMap (DottedUnknot.norm_handleFun_le ha)]

/-- Every point of `S² × D²` is the image of a point of the ball or of the handle. -/
theorem exists_preimage (x : Space) :
    (∃ p : R4, ‖p‖ ≤ 1 ∧ ballMap p = x) ∨
      ∃ q : ℂ × ℂ, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 ∧ handleMap q = x := by
  obtain ⟨y, v⟩ := x
  have hv : ‖v.val‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) v.norm_val_le
  have hn : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 y.2
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hcap : ∀ s : ℝ, 0 ≤ s * y.1 2 → s ^ 2 = 1 → ‖capInv s y.1‖ ≤ 1 := fun s hs0 hs => by
    have h1 : 0 < 1 + s * y.1 2 := by linarith
    rw [← sq_le_one_iff₀ (norm_nonneg _), capInv, norm_smul, mul_pow, Complex.sq_norm,
      Complex.normSq_apply, Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_le_iff₀ (by positivity)]
    simp
    nlinarith [sq_nonneg (y.1 2)]
  rcases le_total 0 (y.1 2) with hy | hy
  · refine Or.inl ⟨ballBack (y.1, v.val), ?_, ?_⟩ <;>
      set u := capInv 1 y.1 with hu <;>
      have hu1 :=
        pow_le_one₀ (n := 2) (norm_nonneg _) (hcap 1 (by simpa using hy) (by norm_num)) <;>
      rw [← hu] at hu1 <;>
      have hs1 : 0 < 1 - ‖v.val‖ ^ 2 / 2 := (by linarith) <;>
      have hs2 : 0 < 1 - ‖u‖ ^ 2 / 2 := (by linarith)
    · rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [ballBack, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hs1.le,
        Real.sq_sqrt hs2.le, ← hu]
      have e1 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have e2 : v.val 0 ^ 2 + v.val 1 ^ 2 = ‖v.val‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hv)]
    · set p := ballBack (y.1, v.val) with hp
      have e1 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have e2 : v.val 0 ^ 2 + v.val 1 ^ 2 = ‖v.val‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      have hA : fstSq p = (1 - ‖v.val‖ ^ 2 / 2) * ‖u‖ ^ 2 := by
        simp [hp, fstSq, ballBack, mul_pow, Real.sq_sqrt hs1.le, ← hu, ← e1]; ring
      have hB : sndSq p = (1 - ‖u‖ ^ 2 / 2) * ‖v.val‖ ^ 2 := by
        simp [hp, sndSq, ballBack, mul_pow, Real.sq_sqrt hs2.le, ← hu, ← e2]; ring
      have hd : √(disc p) = 2 - ‖u‖ ^ 2 - ‖v.val‖ ^ 2 := by
        rw [show disc p = (2 - ‖u‖ ^ 2 - ‖v.val‖ ^ 2) ^ 2 by rw [disc, hA, hB]; ring,
          Real.sqrt_sq (by linarith)]
      have hU : uSq p = ‖u‖ ^ 2 := by rw [uSq, hd, hA, hB]; ring
      have hV : vSq p = ‖v.val‖ ^ 2 := by rw [vSq, hd, hA, hB]; ring
      have h1' := (Real.sqrt_pos.2 hs1).ne'
      have h2' := (Real.sqrt_pos.2 hs2).ne'
      have hUc : uCoord p = u := by
        rw [uCoord, hV, smul_cmk]
        apply Complex.ext <;> simp [hp, ballBack, ← hu, inv_mul_cancel_left₀ h1']
      have hVc : vCoord p = v.val := by
        rw [vCoord, hU]
        ext i
        fin_cases i <;> simp [hp, ballBack, toPlane, ← hu, inv_mul_cancel_left₀ h2']
      refine Prod.ext ?_ (Disc.ext ?_)
      · change cap 1 (by norm_num) (uCoord p) = y
        rw [hUc, hu]
        exact cap_capInv (by norm_num) y (by linarith)
      · change (toDisc (vCoord p)).val = v.val
        rw [hVc, val_toDisc v.norm_val_le]
  · refine Or.inr ⟨handleBack (y.1, v.val), hcap (-1) (by simpa using hy) (by norm_num), ?_, ?_⟩
    all_goals
      set b := (handleBack (y.1, v.val)).2 with hb
      have hs : 0 < 2 - ‖v.val‖ ^ 2 := by linarith
      have hbn : ‖b‖ ^ 2 = ‖v.val‖ ^ 2 / (2 - ‖v.val‖ ^ 2) := by
        rw [hb, handleBack, norm_smul, mul_pow, Complex.sq_norm, Complex.normSq_apply,
          Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two]
        simp
        ring
    · rw [← sq_le_one_iff₀ (norm_nonneg _), hbn, div_le_one hs]
      linarith
    · refine Prod.ext (cap_capInv (by norm_num) y (by linarith)) (Disc.ext ?_)
      change (toDisc (stretch b)).val = v.val
      have h1 : 2 / (1 + ‖b‖ ^ 2) = 2 - ‖v.val‖ ^ 2 := by
        rw [hbn]; field_simp; ring
      have h2 := (Real.sqrt_pos.2 hs).ne'
      have hst : stretch b = v.val := by
        rw [stretch, h1]
        ext i
        fin_cases i <;>
          simp [hb, handleBack, toPlane] <;> field_simp
      rw [hst, val_toDisc v.norm_val_le]

/-- A point of the ball at which the discriminant vanishes lies on the boundary torus of the
standard tube of the great circle. -/
theorem mem_boundaryTorus_of_disc_eq_zero {p : R4} (hp : ‖p‖ ≤ 1) (h : disc p = 0) :
    p ∈ Subtype.val '' (Knot.SphereTube.tube 0).boundaryTorus 0 := by
  have hA := fstSq_nonneg p
  have hAB := fstSq_add_sndSq_le hp
  have hD : disc p = (fstSq p - sndSq p) ^ 2 + 4 * (1 - fstSq p - sndSq p) := by
    unfold disc; ring
  rw [h] at hD
  have h1 : fstSq p + sndSq p = 1 := by nlinarith [sq_nonneg (fstSq p - sndSq p)]
  have h2 : sndSq p = 1 / 2 := by nlinarith
  have hn : ‖p‖ = 1 := by
    rw [fstSq_add_sndSq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  refine ⟨⟨p, mem_sphere_zero_iff_norm.2 hn⟩,
    (Manifold3.UnknotSurgery.mem_boundaryTorus_tube_iff 0 0 _).2 ?_, rfl⟩
  exact h2

/-- The discriminant is nonnegative on the ball. -/
theorem disc_nonneg {p : R4} (hp : ‖p‖ ≤ 1) : 0 ≤ disc p := by
  have hAB := fstSq_add_sndSq_le hp
  have hD : disc p = (fstSq p - sndSq p) ^ 2 + 4 * (1 - fstSq p - sndSq p) := by
    unfold disc; ring
  nlinarith [sq_nonneg (fstSq p - sndSq p)]

/-- The first square modulus is smooth. -/
theorem contDiff_fstSq : ContDiff ℝ ∞ fstSq :=
  ((DottedCircle.contDiff_coord 0).pow 2).add ((DottedCircle.contDiff_coord 1).pow 2)

/-- The second square modulus is smooth. -/
theorem contDiff_sndSq : ContDiff ℝ ∞ sndSq :=
  ((DottedCircle.contDiff_coord 2).pow 2).add ((DottedCircle.contDiff_coord 3).pow 2)

/-- The discriminant is smooth. -/
theorem contDiff_disc : ContDiff ℝ ∞ disc :=
  (((contDiff_const.add contDiff_fstSq).sub contDiff_sndSq).pow 2).sub
    (contDiff_const.mul contDiff_fstSq)

/-- A pair of coordinates as a complex number is smooth. -/
theorem contDiff_pair (i j : Fin 4) :
    ContDiff ℝ ∞ fun p : R4 => cmk (p i) (p j) :=
  contDiff_cmk.comp
    ((DottedCircle.contDiff_coord i).prodMk (DottedCircle.contDiff_coord j))

/-- The coordinate `u` is smooth where the discriminant does not vanish. -/
theorem contDiffAt_uCoord {p : R4} (hp : ‖p‖ ≤ 1) (hd : disc p ≠ 0) :
    ContDiffAt ℝ ∞ uCoord p := by
  have h : ContDiffAt ℝ ∞ vSq p :=
    (((contDiff_const.add contDiff_sndSq).sub contDiff_fstSq).contDiffAt.sub
      (contDiff_disc.contDiffAt.sqrt hd)).div_const 2
  exact (((contDiffAt_const.sub (h.div_const 2)).sqrt (one_sub_vSq_pos hp).ne').inv
    (Real.sqrt_pos.2 (one_sub_vSq_pos hp)).ne').smul (contDiff_pair 0 1).contDiffAt

/-- The coordinate `v` is smooth where the discriminant does not vanish. -/
theorem contDiffAt_vCoord {p : R4} (hp : ‖p‖ ≤ 1) (hd : disc p ≠ 0) :
    ContDiffAt ℝ ∞ vCoord p := by
  have h : ContDiffAt ℝ ∞ uSq p :=
    (((contDiff_const.add contDiff_fstSq).sub contDiff_sndSq).contDiffAt.sub
      (contDiff_disc.contDiffAt.sqrt hd)).div_const 2
  exact (((contDiffAt_const.sub (h.div_const 2)).sqrt (one_sub_uSq_pos hp).ne').inv
    (Real.sqrt_pos.2 (one_sub_uSq_pos hp)).ne').smul
      (contDiff_toPlane.comp (contDiff_pair 2 3)).contDiffAt

/-- The ambient coordinates of the model are smooth. -/
theorem contMDiff_coords : ContMDiff ((𝓡 2).prod (𝓡∂ 2)) 𝓘(ℝ, R3 × R2) ∞ coords := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst).prodMk_space
    (Disc.contMDiff_val.comp contMDiff_snd)

/-- A map differentiable in the ambient coordinates is differentiable on the model. -/
theorem mdifferentiableAt_back {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : R3 × R2 → F} {x : Space} (hL : DifferentiableAt ℝ L (coords x)) :
    MDifferentiableAt ((𝓡 2).prod (𝓡∂ 2)) 𝓘(ℝ, F) (L ∘ coords) x :=
  hL.mdifferentiableAt.comp x ((contMDiff_coords x).mdifferentiableAt (by simp))

/-- A map into `S² × D²` that is smooth on a convex body and has a differentiable left inverse
there is a local diffeomorphism up to the boundary of the body. -/
theorem isLocalDiffeomorphWithinAt_of_leftInverse {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : finrank ℝ V = 4) {f : V → Space}
    {L : R3 × R2 → V} {s : Set V} {p : V} (hs : Convex ℝ s) (hne : (interior s).Nonempty)
    (hp : p ∈ s) (hf : ContMDiffWithinAt 𝓘(ℝ, V) ((𝓡 2).prod (𝓡∂ 2)) ∞ f s p)
    (hL : DifferentiableAt ℝ L (coords (f p))) (hLf : ∀ q ∈ s, L (coords (f q)) = q) :
    IsLocalDiffeomorphWithinAt ((𝓡 2).prod (𝓡∂ 2)) f s p := by
  have hA := (hf.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  refine ⟨hf, _, hA, ?_⟩
  have hid := ((mdifferentiableAt_back hL).hasMFDerivAt.comp_hasMFDerivWithinAt p
    hA).congr_of_eventuallyEq (f₁ := id) ?_ (hLf p hp).symm
  · have he := UniqueMDiffWithinAt.eq ((uniqueDiffOn_convex hs hne) p hp).uniqueMDiffWithinAt
      hid (hasMFDerivWithinAt_id _ p)
    let A : V →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, V) ((𝓡 2).prod (𝓡∂ 2)) f s p
    let B : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] V :=
      mfderiv ((𝓡 2).prod (𝓡∂ 2)) 𝓘(ℝ, V) (L ∘ coords) (f p)
    have hAB : ∀ v, B (A v) = v := fun v => congrArg (fun T : V →L[ℝ] V => T v) he
    have hinj : Injective A := fun v w hvw => by rw [← hAB v, ← hAB w, hvw]
    have hsurj : Surjective A :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × R2))
        (by rw [hV, finrank_prod, finrank_euclideanSpace_fin])).1 hinj
    exact ⟨hinj, hsurj⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hLf q hq).symm

/-- The stereographic projection is smooth off its pole. -/
theorem contDiffAt_capInv {s : ℝ} {y : R3} (hy : 1 + s * y 2 ≠ 0) :
    ContDiffAt ℝ ∞ (capInv s) y := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : R3 => y i := fun i => contDiff_piLp_apply (p := 2)
  exact ((contDiff_const.add (contDiff_const.mul (hc 2))).contDiffAt.inv hy).smul
    (contDiff_cmk.comp
      ((hc 0).prodMk (hc 1))).contDiffAt

/-- The inverse of the map of the ball is differentiable at image points. -/
theorem differentiableAt_ballBack {p : R4} (hp : ‖p‖ ≤ 1) :
    DifferentiableAt ℝ ballBack (coords (ballMap p)) := by
  rw [coords_ballMap hp]
  have hy : 1 + (1 : ℝ) * capVec 1 (uCoord p) 2 ≠ 0 := by
    rw [one_add_capVec_two (by norm_num)]; positivity
  have hu : ContDiffAt ℝ ∞ (fun w : R3 × R2 => capInv 1 w.1) (capVec 1 (uCoord p), vCoord p) :=
    ContDiffAt.comp (f := Prod.fst) _ (contDiffAt_capInv hy) contDiffAt_fst
  have h1 : ContDiffAt ℝ ∞ (fun w : R3 × R2 => √(1 - ‖w.2‖ ^ 2 / 2))
      (capVec 1 (uCoord p), vCoord p) := by
    refine (contDiffAt_const.sub ((contDiffAt_snd.norm_sq ℝ).div_const 2)).sqrt ?_
    rw [norm_vCoord_sq hp]
    exact (one_sub_vSq_pos hp).ne'
  have h2 : ContDiffAt ℝ ∞ (fun w : R3 × R2 => √(1 - ‖capInv 1 w.1‖ ^ 2 / 2))
      (capVec 1 (uCoord p), vCoord p) := by
    refine (contDiffAt_const.sub ((hu.norm_sq ℝ).div_const 2)).sqrt ?_
    rw [capInv_capVec (by norm_num), norm_uCoord_sq hp]
    exact (one_sub_uSq_pos hp).ne'
  refine ContDiffAt.differentiableAt (n := ∞) (contDiffAt_euclidean.2 fun i => ?_) (by simp)
  fin_cases i
  · exact h1.mul (Complex.reCLM.contDiff.contDiffAt.comp _ hu)
  · exact h1.mul (Complex.imCLM.contDiff.contDiffAt.comp _ hu)
  · exact h2.mul ((contDiff_piLp_apply (p := 2)).contDiffAt.comp _ contDiffAt_snd)
  · exact h2.mul ((contDiff_piLp_apply (p := 2)).contDiffAt.comp _ contDiffAt_snd)

/-- The inverse of the map of the handle is differentiable at image points. -/
theorem differentiableAt_handleBack {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 1) :
    DifferentiableAt ℝ handleBack (coords (handleMap q)) := by
  rw [coords_handleMap hq]
  have hy : 1 + (-1 : ℝ) * capVec (-1) q.1 2 ≠ 0 := by
    rw [one_add_capVec_two (by norm_num)]; positivity
  have hu : ContDiffAt ℝ ∞ (fun w : R3 × R2 => capInv (-1) w.1) (capVec (-1) q.1, stretch q.2) :=
    ContDiffAt.comp (f := Prod.fst) _ (contDiffAt_capInv hy) contDiffAt_fst
  have hb : 0 < 2 - ‖stretch q.2‖ ^ 2 := by
    nlinarith [pow_le_one₀ (n := 2) (norm_nonneg _) (norm_stretch_le hq)]
  refine (hu.prodMk ?_).differentiableAt (n := ∞) (by simp)
  refine (((contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).sqrt hb.ne').inv
    (Real.sqrt_pos.2 hb).ne').smul ?_
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun v : R2 => v i := fun i => contDiff_piLp_apply (p := 2)
  exact (contDiff_cmk.comp ((hc 0).prodMk (hc 1))).contDiffAt.comp _ contDiffAt_snd

/-- The map of the ball is a local diffeomorphism within the ball where the discriminant does not
vanish. -/
theorem isLocalDiffeomorphWithinAt_ballMap {p : R4} (hp : ‖p‖ ≤ 1) (hd : disc p ≠ 0) :
    IsLocalDiffeomorphWithinAt ((𝓡 2).prod (𝓡∂ 2)) ballMap (closedBall 0 1) p := by
  refine isLocalDiffeomorphWithinAt_of_leftInverse finrank_euclideanSpace_fin
    (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    (mem_closedBall_zero_iff.2 hp) ?_ (differentiableAt_ballBack hp)
    fun q hq => ballBack_ballMap (mem_closedBall_zero_iff.1 hq)
  exact ((contMDiff_cap _).contMDiffAt.comp p
    (contDiffAt_uCoord hp hd).contMDiffAt).contMDiffWithinAt.prodMk
      (contMDiffWithinAt_toDisc_comp (contDiffAt_vCoord hp hd)
        (fun q hq => norm_vCoord_le (mem_closedBall_zero_iff.1 hq))
        (mem_closedBall_zero_iff.2 hp))

/-- The map of the handle is a local diffeomorphism within the handle. -/
theorem isLocalDiffeomorphWithinAt_handleMap {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    IsLocalDiffeomorphWithinAt ((𝓡 2).prod (𝓡∂ 2)) handleMap
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q := by
  refine isLocalDiffeomorphWithinAt_of_leftInverse
    (by rw [finrank_prod, Complex.finrank_real_complex])
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
    (by
      rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
      exact (nonempty_ball.2 one_pos).prod (nonempty_ball.2 one_pos))
    hq ?_ (differentiableAt_handleBack (mem_closedBall_zero_iff.1 hq.2))
    fun r hr => handleBack_handleMap (mem_closedBall_zero_iff.1 hr.2)
  have hst : ContDiff ℝ ∞ fun r : ℂ × ℂ => stretch r.2 := by
    refine (ContDiff.sqrt ?_ fun r => (by positivity)).smul (contDiff_toPlane.comp contDiff_snd)
    exact contDiff_const.div (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd))
      fun r => by positivity
  exact ((contMDiff_cap _).contMDiffAt.comp q
    contDiff_fst.contDiffAt.contMDiffAt).contMDiffWithinAt.prodMk
      (contMDiffWithinAt_toDisc_comp hst.contDiffAt
        (fun r hr => norm_stretch_le (mem_closedBall_zero_iff.1 hr.2)) hq)

/-- The passage to the disc is continuous on the closed unit disc. -/
theorem continuousOn_toDisc : ContinuousOn toDisc (closedBall 0 1) := fun _ hv =>
  Disc.isEmbedding_val.isInducing.continuousWithinAt_iff.2
    (continuousWithinAt_id.congr (fun _ hw => val_toDisc (mem_closedBall_zero_iff.1 hw))
      (val_toDisc (mem_closedBall_zero_iff.1 hv)))

/-- The map of the ball is continuous on the closed ball. -/
theorem continuous_ballMap_restrict :
    Continuous fun p : closedBall (0 : R4) 1 => ballMap p := by
  have hD : Continuous fun p : closedBall (0 : R4) 1 => √(disc p) :=
    (contDiff_disc.continuous.comp continuous_subtype_val).sqrt
  have hA := contDiff_fstSq.continuous.comp
    (continuous_subtype_val (p := (· ∈ closedBall (0 : R4) 1)))
  have hB := contDiff_sndSq.continuous.comp
    (continuous_subtype_val (p := (· ∈ closedBall (0 : R4) 1)))
  have hu : Continuous fun p : closedBall (0 : R4) 1 => uCoord p :=
    ((continuous_const.sub ((((continuous_const.add hB).sub hA).sub hD).div_const 2 |>.div_const
      2)).sqrt.inv₀ fun p =>
        (Real.sqrt_pos.2 (one_sub_vSq_pos (mem_closedBall_zero_iff.1 p.2))).ne').smul
      ((contDiff_pair 0 1).continuous.comp continuous_subtype_val)
  have hv : Continuous fun p : closedBall (0 : R4) 1 => vCoord p :=
    ((continuous_const.sub ((((continuous_const.add hA).sub hB).sub hD).div_const 2 |>.div_const
      2)).sqrt.inv₀ fun p =>
        (Real.sqrt_pos.2 (one_sub_uSq_pos (mem_closedBall_zero_iff.1 p.2))).ne').smul
      ((contDiff_toPlane.comp (contDiff_pair 2 3)).continuous.comp continuous_subtype_val)
  exact ((contMDiff_cap _).continuous.comp hu).prodMk (continuousOn_toDisc.comp_continuous hv
    fun p => mem_closedBall_zero_iff.2 (norm_vCoord_le (mem_closedBall_zero_iff.1 p.2)))

/-- The map of the handle is continuous on the closed handle. -/
theorem continuous_handleMap_restrict :
    Continuous fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      handleMap ((q.1 : ℂ), (q.2 : ℂ)) := by
  have hb : Continuous fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => (q.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hst : Continuous fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      stretch (q.2 : ℂ) :=
    (continuous_const.div (continuous_const.add (hb.norm.pow 2))
      fun q => (show (0 : ℝ) < 1 + ‖(q.2 : ℂ)‖ ^ 2 by positivity).ne').sqrt.smul
        (contDiff_toPlane.continuous.comp hb)
  exact ((contMDiff_cap _).continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuousOn_toDisc.comp_continuous hst fun q =>
      mem_closedBall_zero_iff.2 (norm_stretch_le (mem_closedBall_zero_iff.1 q.2.2)))

/-- The map of the disjoint union of the ball and the handle. -/
def preMap (x : closedBall (0 : R4) 1 ⊕
    Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : Space :=
  Sum.elim (fun p => ballMap p.1) (fun q => handleMap ((q.2.1 : ℂ), (q.2.2 : ℂ))) x

/-- The map of the trace onto `S² × D²`. -/
def traceMap : Trace DottedUnknot.att → Space :=
  Quot.lift preMap fun x y hxy => by
    obtain ⟨i, a, b, rfl, rfl⟩ := hxy
    change ballMap (DottedUnknot.att i (a, b) : R4) = handleMap ((a : ℂ), (b : ℂ))
    rw [DottedUnknot.coe_att]
    exact ballMap_handleFun a.norm_coe (mem_closedBall_zero_iff.1 b.2)

/-- The map of the trace is continuous. -/
theorem continuous_traceMap : Continuous traceMap :=
  (Trace.isQuotientMap_mk DottedUnknot.att).continuous_iff.2
    (continuous_ballMap_restrict.sumElim (continuous_handleMap_restrict.comp continuous_snd))

/-- The map of the trace is bijective. -/
theorem bijective_traceMap : Bijective traceMap := by
  have hle : ∀ p : closedBall (0 : R4) 1, ‖(p : R4)‖ ≤ 1 := fun p =>
    mem_closedBall_zero_iff.1 p.2
  constructor
  · intro x y he
    rcases Trace.exists_ball_or_handle DottedUnknot.att x with ⟨p, rfl⟩ | ⟨i, q, rfl⟩ <;>
      rcases Trace.exists_ball_or_handle DottedUnknot.att y with ⟨p', rfl⟩ | ⟨j, q', rfl⟩
    · change ballMap p = ballMap p' at he
      have h := congrArg (fun z => ballBack (coords z)) he
      simp only [ballBack_ballMap (hle _)] at h
      rw [Subtype.ext h]
    · change ballMap p = handleMap ((q'.1 : ℂ), (q'.2 : ℂ)) at he
      obtain ⟨ha, hp⟩ := eq_handleFun_of_ballMap_eq (hle _) (mem_closedBall_zero_iff.1 q'.1.2)
        (mem_closedBall_zero_iff.1 q'.2.2) he
      exact (Trace.ball_eq_handle_iff_exists DottedUnknot.att).2
        ⟨ha, hp.trans (DottedUnknot.coe_att j ⟨q'.1, mem_sphere_zero_iff_norm.2 ha⟩ q'.2).symm⟩
    · change handleMap ((q.1 : ℂ), (q.2 : ℂ)) = ballMap p' at he
      obtain ⟨ha, hp⟩ := eq_handleFun_of_ballMap_eq (hle _) (mem_closedBall_zero_iff.1 q.1.2)
        (mem_closedBall_zero_iff.1 q.2.2) he.symm
      exact ((Trace.ball_eq_handle_iff_exists DottedUnknot.att).2
        ⟨ha, hp.trans (DottedUnknot.coe_att i ⟨q.1, mem_sphere_zero_iff_norm.2 ha⟩
          q.2).symm⟩).symm
    · change handleMap ((q.1 : ℂ), (q.2 : ℂ)) = handleMap ((q'.1 : ℂ), (q'.2 : ℂ)) at he
      have h := congrArg (fun z => handleBack (coords z)) he
      rw [handleBack_handleMap (mem_closedBall_zero_iff.1 q.2.2),
        handleBack_handleMap (mem_closedBall_zero_iff.1 q'.2.2)] at h
      rw [Subsingleton.elim i j, Prod.ext (Subtype.ext (Prod.mk.inj h).1)
        (Subtype.ext (Prod.mk.inj h).2)]
  · intro x
    rcases exists_preimage x with ⟨p, hp, rfl⟩ | ⟨q, ha, hb, rfl⟩
    · exact ⟨Trace.ball _ ⟨p, mem_closedBall_zero_iff.2 hp⟩, rfl⟩
    · exact ⟨Trace.handle _ 0 (⟨q.1, mem_closedBall_zero_iff.2 ha⟩,
        ⟨q.2, mem_closedBall_zero_iff.2 hb⟩), rfl⟩

/-- For one of the orientations of `S² × D²` the map of the ball preserves orientation in the
open ball. -/
theorem exists_orientation : ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) Space,
    ∀ p ∈ ball (0 : R4) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o ballMap p := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : ∀ p ∈ ball (0 : R4) 1, disc p ≠ 0 := fun p hp h => by
    have hn := mem_ball_zero_iff.1 hp
    have h1 := fstSq_add_sndSq p
    have hlt : ‖p‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hn two_ne_zero
    have hD : disc p = (fstSq p - sndSq p) ^ 2 + 4 * (1 - fstSq p - sndSq p) := by
      unfold disc; ring
    nlinarith [sq_nonneg (fstSq p - sndSq p)]
  have hnh : ∀ p ∈ ball (0 : R4) 1, closedBall (0 : R4) 1 ∈ 𝓝 p := fun p hp =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hsm : ∀ p ∈ ball (0 : R4) 1, ContMDiffAt (𝓡 4) ((𝓡 2).prod (𝓡∂ 2)) ∞ ballMap p := fun p hp =>
    (isLocalDiffeomorphWithinAt_ballMap (mem_ball_zero_iff.1 hp).le (hd p hp)).1.contMDiffAt
      (hnh p hp)
  have hbij : ∀ p ∈ ball (0 : R4) 1,
      Bijective (mfderiv (𝓡 4) ((𝓡 2).prod (𝓡∂ 2)) ballMap p) := fun p hp => by
    obtain ⟨-, A, hA, hb⟩ :=
      isLocalDiffeomorphWithinAt_ballMap (mem_ball_zero_iff.1 hp).le (hd p hp)
    rw [(hA.hasMFDerivAt (hnh p hp)).mfderiv]
    exact hb
  have h0 : (0 : R4) ∈ ball (0 : R4) 1 := mem_ball_self one_pos
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    ((Manifold.sphereOrientation 2).prod Disc.orientation) (hbij 0 h0)
    with h | h
  · exact ⟨_, fun p hp => h.of_isPreconnected (convex_ball _ _).isPreconnected
      (fun x hx => (hsm x hx).of_le (by simp)) hbij h0 hp⟩
  · exact ⟨_, fun p hp => h.of_isPreconnected (convex_ball _ _).isPreconnected
      (fun x hx => (hsm x hx).of_le (by simp)) hbij h0 hp⟩

/-- The trace of the standard tube of the great circle is `S² × D²`. -/
def traceHomeomorph : Trace (attachingMap (Knot.SphereTube.tube 0)) ≃ₜ Space :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_traceMap)
    continuous_traceMap

/-- The homeomorphism restricts to the map of the ball. -/
theorem traceHomeomorph_ball (p : closedBall (0 : R4) 1) :
    ballMap p = traceHomeomorph (Trace.ball _ p) := rfl

/-- The homeomorphism restricts to the map of the handle. -/
theorem traceHomeomorph_handle (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    handleMap ((q.1 : ℂ), (q.2 : ℂ)) = traceHomeomorph (Trace.handle _ 0 q) := rfl

end Kirby.UnknotZeroTrace

end
