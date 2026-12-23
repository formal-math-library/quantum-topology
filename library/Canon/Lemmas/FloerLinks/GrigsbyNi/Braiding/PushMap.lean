/-
Carrying the complement of a circle or a vertical line onto the thickened annulus.
-/
import Canon.Knot.AnnularLink
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The complement of a meridian circle as a thickened annulus

For `ε ≠ 0` the set `obstacle a ε` is the circle of the plane `y = 0` through the point
`(a, 0, 1/2)` and the point `(a + 1/ε, 0, 1/2)` that has this segment as a diameter; for `ε = 0` it
is the vertical line `x = a`, `y = 0`.  A special conformal map carries the complement of the circle
into the complement of the line, and a map that keeps the angle about the line and squashes the
distance from it and the height monotonically carries the latter onto the interior of `A × I`.  So
a smooth family of links in the complement of these sets, with both parameters allowed to move,
gives an annular isotopy of the images.

## Main definitions and results

* `FloerLinks.GrigsbyNi.Braiding.obstacle`, `pushMap`, `pullMap`: sets, map, inverse.
* `FloerLinks.GrigsbyNi.Braiding.exists_push`: the image of a link.
* `FloerLinks.GrigsbyNi.Braiding.annularIsotopic_of_pushFamily`: the isotopy of a family.
-/

open Knot Real Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding


/-- The circle with diameter from `(a, 0, 1/2)` to `(a + 1/ε, 0, 1/2)` in the plane `y = 0`; for
`ε = 0` the vertical line through `(a, 0, 0)`. -/
def obstacle (a ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 0 - a = ε * ((p 0 - a) ^ 2 + (p 2 - 1 / 2) ^ 2)}

/-- The denominator of the special conformal map about `(a, 0, 1/2)`. -/
def bendDenom (a ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - 2 * ε * (p 0 - a) + ε ^ 2 * ((p 0 - a) ^ 2 + p 1 ^ 2 + (p 2 - 1 / 2) ^ 2)

/-- The special conformal map that straightens the circle `obstacle a ε`. -/
def bend (a ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a + (p 0 - a - ε * ((p 0 - a) ^ 2 + p 1 ^ 2 + (p 2 - 1 / 2) ^ 2)) / bendDenom a ε p,
    p 1 / bendDenom a ε p, 1 / 2 + (p 2 - 1 / 2) / bendDenom a ε p]

/-- The complement of the line `x = a`, `y = 0` squashed onto the interior of `A × I`, keeping the
angle about the line. -/
def squash (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := √((p 0 - a) ^ 2 + p 1 ^ 2)
  !₂[(p 0 - a) * ((1 + 2 * ρ) / ((1 + ρ) * ρ)), p 1 * ((1 + 2 * ρ) / ((1 + ρ) * ρ)),
    1 / 2 + arctan (p 2) / π]

/-- The inverse of `squash` on the interior of `A × I`. -/
def unsquash (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let r := √(q 0 ^ 2 + q 1 ^ 2)
  !₂[a + q 0 * ((r - 1) / ((2 - r) * r)), q 1 * ((r - 1) / ((2 - r) * r)),
    tan (π * (q 2 - 1 / 2))]

/-- The complement of `obstacle a ε` carried into the interior of `A × I`. -/
def pushMap (a ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  squash a (bend a ε p)

/-- The left inverse of `pushMap a ε`. -/
def pullMap (a ε : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  bend a (-ε) (unsquash a q)

/-- Off the obstacle the denominator is positive. -/
theorem bendDenom_pos {a ε : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ obstacle a ε) :
    0 < bendDenom a ε p := by
  have e : bendDenom a ε p =
      (1 - ε * (p 0 - a)) ^ 2 + (ε * p 1) ^ 2 + (ε * (p 2 - 1 / 2)) ^ 2 := by
    rw [bendDenom]; ring
  by_contra hle
  rw [e] at hle
  have h1 : 1 - ε * (p 0 - a) = 0 := by
    nlinarith [sq_nonneg (1 - ε * (p 0 - a)), sq_nonneg (ε * p 1),
      sq_nonneg (ε * (p 2 - 1 / 2))]
  have h2 : ε * p 1 = 0 := by
    nlinarith [sq_nonneg (ε * p 1), sq_nonneg (ε * (p 2 - 1 / 2))]
  have h3 : ε * (p 2 - 1 / 2) = 0 := by
    nlinarith [sq_nonneg (ε * p 1), sq_nonneg (ε * (p 2 - 1 / 2))]
  have hε : ε ≠ 0 := fun h0 => by simp [h0] at h1
  refine h ⟨(mul_eq_zero.1 h2).resolve_left hε, ?_⟩
  rw [(mul_eq_zero.1 h3).resolve_left hε]
  have hx : ε * (p 0 - a) = 1 := by linarith
  linear_combination -(p 0 - a) * hx

/-- The straightened points are off the line. -/
theorem bend_off_line {a ε : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ obstacle a ε) :
    0 < (bend a ε p 0 - a) ^ 2 + bend a ε p 1 ^ 2 := by
  by_contra hle
  have hD := (bendDenom_pos h).ne'
  have h0 : bend a ε p 0 - a = 0 := by
    nlinarith [sq_nonneg (bend a ε p 0 - a), sq_nonneg (bend a ε p 1)]
  have h1 : bend a ε p 1 = 0 := by
    nlinarith [sq_nonneg (bend a ε p 0 - a), sq_nonneg (bend a ε p 1)]
  simp only [bend, Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_left,
    div_eq_zero_iff, hD, or_false] at h0 h1
  refine h ⟨h1, ?_⟩
  simp only [h1] at h0
  linear_combination h0

/-- The map about a line carries the complement of the line into `A × I`. -/
theorem squash_mem {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : 0 < (p 0 - a) ^ 2 + p 1 ^ 2) :
    squash a p ∈ thickenedAnnulus := by
  set ρ := √((p 0 - a) ^ 2 + p 1 ^ 2) with hρ
  have hρ0 : 0 < ρ := sqrt_pos.2 h
  have hρ2 : ρ ^ 2 = (p 0 - a) ^ 2 + p 1 ^ 2 := sq_sqrt h.le
  have hr : ((p 0 - a) * ((1 + 2 * ρ) / ((1 + ρ) * ρ))) ^ 2 +
      (p 1 * ((1 + 2 * ρ) / ((1 + ρ) * ρ))) ^ 2 = ((1 + 2 * ρ) / (1 + ρ)) ^ 2 := by
    rw [mul_pow, mul_pow, ← add_mul, ← hρ2]
    field_simp
  have hlo : 1 < (1 + 2 * ρ) / (1 + ρ) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hhi : (1 + 2 * ρ) / (1 + ρ) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have h1 := arctan_lt_pi_div_two (p 2)
  have h2 := neg_pi_div_two_lt_arctan (p 2)
  have hπ := pi_pos
  simp only [thickenedAnnulus, mem_ofPred_eq, squash, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← hρ, hr]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
  · have : -(1 / 2) < arctan (p 2) / π := by rw [lt_div_iff₀ hπ]; linarith
    linarith
  · have : arctan (p 2) / π < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
    linarith

/-- The image of a point off the obstacle lies in the interior of `A × I`. -/
theorem pushMap_mem {a ε : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ obstacle a ε) :
    pushMap a ε p ∈ thickenedAnnulus := squash_mem (bend_off_line h)

/-- The map about a line is inverted by `unsquash`. -/
theorem unsquash_squash {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : 0 < (p 0 - a) ^ 2 + p 1 ^ 2) : unsquash a (squash a p) = p := by
  set ρ := √((p 0 - a) ^ 2 + p 1 ^ 2) with hρ
  have hρ0 : 0 < ρ := sqrt_pos.2 h
  have hρ2 : ρ ^ 2 = (p 0 - a) ^ 2 + p 1 ^ 2 := sq_sqrt h.le
  have hr : √(((p 0 - a) * ((1 + 2 * ρ) / ((1 + ρ) * ρ))) ^ 2 +
      (p 1 * ((1 + 2 * ρ) / ((1 + ρ) * ρ))) ^ 2) = (1 + 2 * ρ) / (1 + ρ) := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, mul_pow, ← add_mul, ← hρ2]
    field_simp
  have ht : π * (1 / 2 + arctan (p 2) / π - 1 / 2) = arctan (p 2) := by
    field_simp [pi_ne_zero]
    ring
  have hk : ((1 + 2 * ρ) / ((1 + ρ) * ρ)) * (((1 + 2 * ρ) / (1 + ρ) - 1) /
      ((2 - (1 + 2 * ρ) / (1 + ρ)) * ((1 + 2 * ρ) / (1 + ρ)))) = 1 := by
    rw [show 2 - (1 + 2 * ρ) / (1 + ρ) = 1 / (1 + ρ) by field_simp; ring,
      show (1 + 2 * ρ) / (1 + ρ) - 1 = ρ / (1 + ρ) by field_simp; ring]
    field_simp
  ext i
  fin_cases i <;> simp only [unsquash, squash, ← hρ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hr, ht, tan_arctan, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
  · rw [mul_assoc, hk]; ring
  · rw [mul_assoc, hk, mul_one]

/-- The algebra behind the reciprocal denominator. -/
theorem bend_denom_identity {ε x y z D : ℝ} (hD : D ≠ 0)
    (h : D = 1 - 2 * ε * x + ε ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)) :
    1 - 2 * -ε * ((x - ε * (x ^ 2 + y ^ 2 + z ^ 2)) / D) +
      (-ε) ^ 2 * (((x - ε * (x ^ 2 + y ^ 2 + z ^ 2)) / D) ^ 2 + (y / D) ^ 2 + (z / D) ^ 2) =
      D⁻¹ := by
  field_simp
  rw [h]
  ring

/-- The opposite map has the reciprocal denominator at the image. -/
theorem bendDenom_neg_bend {a ε : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ obstacle a ε) :
    bendDenom a (-ε) (bend a ε p) = (bendDenom a ε p)⁻¹ := by
  conv_lhs => simp only [bendDenom, bend, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, add_sub_cancel_left]
  exact bend_denom_identity (bendDenom_pos h).ne' rfl

/-- The special conformal map is inverted by the opposite one. -/
theorem bend_neg_bend {a ε : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ obstacle a ε) :
    bend a (-ε) (bend a ε p) = p := by
  set x := p 0 - a with hx
  set y := p 1 with hy
  set z := p 2 - 1 / 2 with hz
  set D := bendDenom a ε p with hDdef
  have hD : D ≠ 0 := (bendDenom_pos h).ne'
  have hB : bendDenom a (-ε) (bend a ε p) = D⁻¹ := bendDenom_neg_bend h
  have key : D = 1 - 2 * ε * x + ε ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := rfl
  have h0 : bend a ε p 0 - a = (x - ε * (x ^ 2 + y ^ 2 + z ^ 2)) / D := by
    simp [bend, hx, hy, hz, hDdef]
  have h1 : bend a ε p 1 = y / D := by simp [bend, hy, hDdef]
  have h2 : bend a ε p 2 - 1 / 2 = z / D := by simp [bend, hz, hDdef]
  have e0 : ((x - ε * (x ^ 2 + y ^ 2 + z ^ 2)) / D - -ε *
      (((x - ε * (x ^ 2 + y ^ 2 + z ^ 2)) / D) ^ 2 + (y / D) ^ 2 + (z / D) ^ 2)) / D⁻¹ = x := by
    field_simp
    rw [key]
    ring
  have e12 : ∀ v : ℝ, v / D / D⁻¹ = v := fun v => by field_simp
  have hval : bend a (-ε) (bend a ε p) = !₂[a + (bend a ε p 0 - a - -ε * ((bend a ε p 0 - a) ^ 2 +
      bend a ε p 1 ^ 2 + (bend a ε p 2 - 1 / 2) ^ 2)) / bendDenom a (-ε) (bend a ε p),
    bend a ε p 1 / bendDenom a (-ε) (bend a ε p),
    1 / 2 + (bend a ε p 2 - 1 / 2) / bendDenom a (-ε) (bend a ε p)] := rfl
  rw [hval, hB, h0, h1, h2, e0, e12, e12]
  ext i
  fin_cases i <;> simp [x, y, z]

/-- `pullMap` is a left inverse of `pushMap` off the obstacle. -/
theorem pullMap_pushMap {a ε : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ obstacle a ε) :
    pullMap a ε (pushMap a ε p) = p := by
  rw [pullMap, pushMap, unsquash_squash (bend_off_line h), bend_neg_bend h]

/-- The image is smooth in the parameters and the point. -/
theorem contDiffAt_pushMap {w : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3)}
    (h : w.2 ∉ obstacle w.1.1 w.1.2) :
    ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => pushMap v.1.1 v.1.2 v.2) w := by
  have ha : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => v.1.1 :=
    contDiff_fst.comp contDiff_fst
  have he : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => v.1.2 :=
    contDiff_snd.comp contDiff_fst
  have hp : ∀ i, ContDiff ℝ ∞ fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => v.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hden : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      bendDenom v.1.1 v.1.2 v.2 := by
    unfold bendDenom
    exact (contDiff_const.sub ((contDiff_const.mul he).mul ((hp 0).sub ha))).add
      ((he.pow 2).mul (((((hp 0).sub ha).pow 2).add ((hp 1).pow 2)).add
        (((hp 2).sub contDiff_const).pow 2)))
  have hD := (bendDenom_pos h).ne'
  have hb : ContDiffAt ℝ ∞
      (fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => bend v.1.1 v.1.2 v.2) w := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i <;> simp only [bend, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    · exact ha.contDiffAt.add (((((hp 0).sub ha).sub (he.mul (((((hp 0).sub ha).pow 2).add
        ((hp 1).pow 2)).add (((hp 2).sub contDiff_const).pow 2))))).contDiffAt.div
          hden.contDiffAt hD)
    · exact (hp 1).contDiffAt.div hden.contDiffAt hD
    · exact contDiffAt_const.add
        (((hp 2).sub contDiff_const).contDiffAt.div hden.contDiffAt hD)
  have hq := contDiffAt_euclidean.1 hb
  have hoff := bend_off_line h
  have hρ : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      √((bend v.1.1 v.1.2 v.2 0 - v.1.1) ^ 2 + bend v.1.1 v.1.2 v.2 1 ^ 2)) w :=
    ((((hq 0).sub ha.contDiffAt).pow 2).add ((hq 1).pow 2)).sqrt hoff.ne'
  have hρ0 := sqrt_pos.2 hoff
  have hg : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      (1 + 2 * √((bend v.1.1 v.1.2 v.2 0 - v.1.1) ^ 2 + bend v.1.1 v.1.2 v.2 1 ^ 2)) /
        ((1 + √((bend v.1.1 v.1.2 v.2 0 - v.1.1) ^ 2 + bend v.1.1 v.1.2 v.2 1 ^ 2)) *
          √((bend v.1.1 v.1.2 v.2 0 - v.1.1) ^ 2 + bend v.1.1 v.1.2 v.2 1 ^ 2))) w :=
    (contDiffAt_const.add (contDiffAt_const.mul hρ)).div ((contDiffAt_const.add hρ).mul hρ)
      (by positivity)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i <;> simp only [pushMap, squash, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
  · exact ((hq 0).sub ha.contDiffAt).mul hg
  · exact (hq 1).mul hg
  · exact contDiffAt_const.add ((contDiff_arctan.contDiffAt.comp w (hq 2)).div_const _)

/-- A quotient of differentiable real functions is differentiable. -/
theorem differentiableAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : g x ≠ 0) : DifferentiableAt ℝ (fun v => f v / g v) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

/-- The left inverse is differentiable at the images. -/
theorem differentiableAt_pullMap {a ε : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∉ obstacle a ε) : DifferentiableAt ℝ (pullMap a ε) (pushMap a ε p) := by
  obtain ⟨⟨hlo, hhi⟩, hz0, hz1⟩ := pushMap_mem h
  set q := pushMap a ε p with hqdef
  have hq : ∀ i, DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) => v i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  set r := √(q 0 ^ 2 + q 1 ^ 2) with hr
  have hr2 : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 := sq_sqrt (by positivity)
  have hrlo : 0 < r := sqrt_pos.2 (by linarith)
  have hrhi : r < 2 := by nlinarith
  have hR : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) => √(v 0 ^ 2 + v 1 ^ 2)) q :=
    DifferentiableAt.sqrt (f := fun v : EuclideanSpace ℝ (Fin 3) => v 0 ^ 2 + v 1 ^ 2)
      (((hq 0).pow 2).add ((hq 1).pow 2)) (show (0 : ℝ) < q 0 ^ 2 + q 1 ^ 2 by linarith).ne'
  have hk : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (√(v 0 ^ 2 + v 1 ^ 2) - 1) / ((2 - √(v 0 ^ 2 + v 1 ^ 2)) * √(v 0 ^ 2 + v 1 ^ 2))) q :=
    differentiableAt_div_real (hR.sub_const 1) ((hR.const_sub 2).mul hR)
      (mul_ne_zero (sub_ne_zero.2 hrhi.ne') hrlo.ne')
  have hu : DifferentiableAt ℝ (unsquash a) q := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i <;> simp only [unsquash, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    · exact ((hq 0).mul hk).const_add a
    · exact (hq 1).mul hk
    · refine DifferentiableAt.comp (g := tan) q (differentiableAt_tan.2 (cos_pos_of_mem_Ioo
        ⟨?_, ?_⟩).ne') (((hq 2).sub_const _).const_mul π) <;> nlinarith [pi_pos]
  have hx : unsquash a q = bend a ε p := unsquash_squash (bend_off_line h)
  have hden : bendDenom a (-ε) (unsquash a q) ≠ 0 := by
    rw [hx, bendDenom_neg_bend h]
    exact inv_ne_zero (bendDenom_pos h).ne'
  have hb : DifferentiableAt ℝ (bend a (-ε)) (unsquash a q) := by
    have hc : ∀ i, DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) => v i) (unsquash a q) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have hS := ((((hc 0).sub_const a).pow 2).add ((hc 1).pow 2)).add
      (((hc 2).sub_const (1 / 2)).pow 2)
    have hd : DifferentiableAt ℝ (bendDenom a (-ε)) (unsquash a q) := by
      unfold bendDenom
      exact (((hc 0).sub_const a).const_mul (2 * -ε)).const_sub 1 |>.add (hS.const_mul _)
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i <;> simp only [bend, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    · exact (differentiableAt_div_real (((hc 0).sub_const a).sub (hS.const_mul _)) hd
        hden).const_add a
    · exact differentiableAt_div_real (hc 1) hd hden
    · exact (differentiableAt_div_real ((hc 2).sub_const _) hd hden).const_add _
  exact hb.comp q hu

/-- For `ε = 0` the obstacle is the vertical line. -/
theorem notMem_obstacle_zero {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∉ obstacle a 0 ↔ 0 < (p 0 - a) ^ 2 + p 1 ^ 2 := by
  constructor
  · intro h
    by_contra hle
    exact h ⟨by nlinarith [sq_nonneg (p 0 - a), sq_nonneg (p 1)],
      by nlinarith [sq_nonneg (p 0 - a), sq_nonneg (p 1)]⟩
  · rintro h ⟨h1, h0⟩
    rw [zero_mul] at h0
    simp [h0, h1] at h

/-- For `ε = 0` the map only squashes about the line. -/
theorem pushMap_zero (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : pushMap a 0 p = squash a p := by
  have h : bend a 0 p = p := by
    ext i
    fin_cases i <;> simp [bend, bendDenom]
  rw [pushMap, h]

/-- About a line, the two horizontal coordinates are multiplied by one positive number. -/
theorem exists_pushMap_zero_eq {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ obstacle a 0) :
    ∃ k : ℝ, 0 < k ∧ pushMap a 0 p 0 = k * (p 0 - a) ∧ pushMap a 0 p 1 = k * p 1 := by
  have hρ := sqrt_pos.2 (notMem_obstacle_zero.1 h)
  refine ⟨(1 + 2 * √((p 0 - a) ^ 2 + p 1 ^ 2)) / ((1 + √((p 0 - a) ^ 2 + p 1 ^ 2)) *
    √((p 0 - a) ^ 2 + p 1 ^ 2)), by positivity, ?_, ?_⟩ <;>
  · simp [pushMap_zero, squash]
    ring

/-- The image of an immersed curve off the obstacle is immersed. -/
theorem deriv_pushMap_comp_ne_zero {a ε t : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (h : ∀ s, γ s ∉ obstacle a ε) (hne : deriv γ t ≠ 0) :
    deriv (fun s => pushMap a ε (γ s)) t ≠ 0 := by
  intro h0
  apply hne
  have hc : DifferentiableAt ℝ (fun s => pushMap a ε (γ s)) t :=
    (ContDiffAt.comp (g := fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => pushMap v.1.1 v.1.2 v.2)
      (f := fun s => ((a, ε), γ s)) t (contDiffAt_pushMap (h t))
      (contDiffAt_const.prodMk hγ.contDiffAt)).differentiableAt (by simp)
  have heq : (fun s => pullMap a ε (pushMap a ε (γ s))) = γ :=
    funext fun s => pullMap_pushMap (h s)
  have hd := (differentiableAt_pullMap (h t)).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  rw [h0, map_zero] at hd
  rw [← heq]
  exact hd.deriv

variable {l : ℕ}

/-- A link off the obstacle has an image in `A × I`. -/
theorem exists_push {a ε : ℝ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l)
    (h : ∀ i t, L i t ∉ obstacle a ε) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ i t, K i t = pushMap a ε (L i t)) ∧ K.IsAnnular :=
  ⟨Link.ofContDiff (fun i t => pushMap a ε (L i t))
      (fun i => contDiff_iff_contDiffAt.2 fun t =>
        ContDiffAt.comp (g := fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
            pushMap v.1.1 v.1.2 v.2) (f := fun s => ((a, ε), L i s)) t
          (contDiffAt_pushMap (h i t)) (contDiffAt_const.prodMk (L.contDiff i).contDiffAt))
      (fun i t => congrArg (pushMap a ε) (L.periodic i t))
      (fun i t => deriv_pushMap_comp_ne_zero (L.contDiff i) (h i) (L.deriv_ne_zero i t))
      (fun i j s t hst => L.injective (by
        simpa [pullMap_pushMap, h] using congrArg (pullMap a ε) hst)),
    fun _ _ => rfl, fun i t => pushMap_mem (h i t)⟩

/-- **The images of a family off the moving obstacle are annularly isotopic.** -/
theorem annularIsotopic_of_pushFamily {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (Γ : ℝ → Fin l → ℝ → EuclideanSpace ℝ (Fin 3))
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * π))
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π))
    {a ε : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hε : ContDiff ℝ ∞ ε)
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, Γ u i t ∉ obstacle (a u) (ε u))
    (h0 : ∀ i t, K i t = pushMap (a 0) (ε 0) (Γ 0 i t))
    (h1 : ∀ i t, K' i t = pushMap (a 1) (ε 1) (Γ 1 i t)) : K.AnnularIsotopic K' := by
  have hφ : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hG : ∀ u i, ContDiff ℝ ∞ (Γ u i) := fun u i =>
    (hΓ i).comp (contDiff_const.prodMk contDiff_id)
  have hv : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((a (smoothTransition p.1),
      ε (smoothTransition p.1)), Γ (smoothTransition p.1) i p.2) := fun i =>
    ((ha.comp hs).prodMk (hε.comp hs)).prodMk ((hΓ i).comp (hs.prodMk contDiff_snd))
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      pushMap (a (smoothTransition p.1)) (ε (smoothTransition p.1))
        (Γ (smoothTransition p.1) i p.2) := fun i => contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.comp (g := fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => pushMap v.1.1 v.1.2 v.2)
      (f := fun p : ℝ × ℝ => ((a (smoothTransition p.1), ε (smoothTransition p.1)),
        Γ (smoothTransition p.1) i p.2)) p (contDiffAt_pushMap (havoid _ (hφ _) i p.2))
      (hv i).contDiffAt
  have hslice : ∀ u i, ContDiff ℝ ∞ fun t => pushMap (a (smoothTransition u))
      (ε (smoothTransition u)) (Γ (smoothTransition u) i t) := fun u i =>
    ContDiff.comp (g := fun p : ℝ × ℝ => pushMap (a (smoothTransition p.1))
      (ε (smoothTransition p.1)) (Γ (smoothTransition p.1) i p.2)) (f := fun t => (u, t))
      (hjoint i) (contDiff_const.prodMk contDiff_id)
  refine ⟨Equiv.refl _, fun u => Link.ofContDiff
      (fun i t => pushMap (a (smoothTransition u)) (ε (smoothTransition u))
        (Γ (smoothTransition u) i t))
      (hslice u)
      (fun i t => congrArg (pushMap _ _) (hper _ (hφ u) i t))
      (fun i t => deriv_pushMap_comp_ne_zero (hG _ i) (havoid _ (hφ u) i) (hderiv _ (hφ u) i t))
      (fun i j s t hst => hinj _ (hφ u) i j s t (by
        simpa [pullMap_pushMap, havoid _ (hφ u)] using congrArg (pullMap (a (smoothTransition u))
          (ε (smoothTransition u))) hst)),
    fun i => Link.contMDiff_prod_iff_contDiff.2 (hjoint i), ?_, ?_,
    fun u i t => pushMap_mem (havoid _ (hφ u) i t)⟩
  · ext i t
    simp [Link.reindex, Link.sublink, h0]
  · ext i t
    simp [h1]

end FloerLinks.GrigsbyNi.Braiding

end
