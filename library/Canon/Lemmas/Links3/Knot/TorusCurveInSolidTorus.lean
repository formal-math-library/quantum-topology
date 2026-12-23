/-
Torus curves in the solid torus, with tubes around them.
-/
import Canon.Lemmas.Knot.SolidTorusPattern

/-!
# Torus curves in the solid torus

For integers `p` and `q` the closed curve `z ↦ (z ^ q, z ^ p / 2)` of the solid torus `S¹ × D²`
runs `q` times along the solid torus and turns `p` times around its core.  For coprime `p` and `q`
it is simple, and it has a tube.

## Main results

* `Published3.SolidTorus.torusCurve p q`: the curve.
* `Published3.SolidTorus.injective_torusCurve`: for coprime `p` and `q` the curve is simple.
* `Published3.SolidTorus.exists_isTube_range_torusCurve`: for coprime `p` and `q` the curve is tame.
-/

open Topology Set Metric

noncomputable section

namespace Published3.SolidTorus

/-- The closed curve `z ↦ (z ^ q, z ^ p / 2)` of the solid torus. -/
def torusCurve (p q : ℤ) (z : Circle) : Circle × closedBall (0 : ℂ) 1 :=
  (z ^ q, ⟨(z : ℂ) ^ p / 2, by
    rw [mem_closedBall_zero_iff, norm_div, norm_zpow, Circle.norm_coe, one_zpow]
    norm_num⟩)

/-- The curve `torusCurve p q` is continuous. -/
theorem continuous_torusCurve (p q : ℤ) : Continuous (torusCurve p q) := by
  have h : Continuous fun z : Circle => ((z ^ p : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_zpow p)
  simp only [Circle.coe_zpow] at h
  exact (continuous_zpow q).prodMk (Continuous.subtype_mk (h.div_const 2) _)

/-- Two points of the circle with the same powers of coprime exponents `p` and `q` are equal. -/
theorem eq_of_zpow_eq_zpow {p q : ℤ} (h : IsCoprime p q) {z z' : Circle} (hp : z ^ p = z' ^ p)
    (hq : z ^ q = z' ^ q) : z = z' := by
  obtain ⟨a, b, hab⟩ := h
  have key : ∀ w : Circle, w = (w ^ p) ^ a * (w ^ q) ^ b := fun w => by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p, mul_comm q, hab, zpow_one]
  rw [key z, key z', hp, hq]

/-- For coprime `p` and `q` the curve `torusCurve p q` is simple. -/
theorem injective_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    Function.Injective (torusCurve p q) := by
  intro z z' hz
  have h2 : (z : ℂ) ^ p / 2 = (z' : ℂ) ^ p / 2 :=
    congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) hz
  refine eq_of_zpow_eq_zpow h (Circle.ext ?_) (congrArg Prod.fst hz)
  rw [Circle.coe_zpow, Circle.coe_zpow]
  linear_combination 2 * h2

/-- A tube around `torusCurve p q`: the point `(z, x + i y)` of the solid torus goes to the point
with the angles of `z ^ q e^{i u x}` and `z ^ p e^{i v x}` on the torus of radius `(2 + y) / 4`. -/
def torusCurveTube (p q u v : ℤ) (x : Circle × closedBall (0 : ℂ) 1) :
    Circle × closedBall (0 : ℂ) 1 :=
  (x.1 ^ q * Circle.exp (x.2 : ℂ).re ^ u,
    ⟨((x.1 ^ p * Circle.exp (x.2 : ℂ).re ^ v : Circle) : ℂ) * (((2 + (x.2 : ℂ).im) / 4 : ℝ) : ℂ), by
      have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 x.2.2))
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith⟩)

/-- The tube `torusCurveTube p q u v` is continuous. -/
theorem continuous_torusCurveTube (p q u v : ℤ) : Continuous (torusCurveTube p q u v) := by
  have h2 : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have he : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => Circle.exp (x.2 : ℂ).re :=
    Circle.exp.continuous.comp (Complex.continuous_re.comp h2)
  have hk : ∀ m n : ℤ, Continuous fun x : Circle × closedBall (0 : ℂ) 1 =>
      x.1 ^ m * Circle.exp (x.2 : ℂ).re ^ n := fun m n =>
    ((continuous_zpow m).comp continuous_fst).mul ((continuous_zpow n).comp he)
  have him : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ).im :=
    Complex.continuous_im.comp h2
  exact (hk q u).prodMk (Continuous.subtype_mk
    ((continuous_subtype_val.comp (hk p v)).mul (by fun_prop)) _)

/-- The tube `torusCurveTube p q u v` is injective when the determinant `q v - p u` is one. -/
theorem injective_torusCurveTube {p q u v : ℤ} (h : q * v - p * u = 1) :
    Function.Injective (torusCurveTube p q u v) := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ hz
  have h1 : z ^ q * Circle.exp (w : ℂ).re ^ u = z' ^ q * Circle.exp (w' : ℂ).re ^ u :=
    congrArg Prod.fst hz
  have h2 : ((z ^ p * Circle.exp (w : ℂ).re ^ v : Circle) : ℂ) * (((2 + (w : ℂ).im) / 4 : ℝ) : ℂ) =
      ((z' ^ p * Circle.exp (w' : ℂ).re ^ v : Circle) : ℂ) * (((2 + (w' : ℂ).im) / 4 : ℝ) : ℂ) :=
    congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) hz
  have rw1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 w.2))
  have rw2 := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 w'.2))
  have iw1 := abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 w.2))
  have iw2 := abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 w'.2))
  have hnorm := congrArg norm h2
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)] at hnorm
  have him : (w : ℂ).im = (w' : ℂ).im := by linarith
  have hne : (((2 + (w' : ℂ).im) / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    linarith
  rw [him] at h2
  have h3 : z ^ p * Circle.exp (w : ℂ).re ^ v = z' ^ p * Circle.exp (w' : ℂ).re ^ v :=
    Circle.ext (mul_right_cancel₀ hne h2)
  -- the transverse coordinate is recovered from the two angles
  have key : ∀ a e : Circle, (a ^ q * e ^ u) ^ (-p) * (a ^ p * e ^ v) ^ q = e := fun a e => by
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
      ← zpow_add, ← zpow_add]
    have e1 : q * -p + p * q = 0 := by ring
    have e2 : u * -p + v * q = 1 := by linarith
    rw [e1, e2, zpow_zero, one_mul, zpow_one]
  have h4 : Circle.exp (w : ℂ).re = Circle.exp (w' : ℂ).re := by
    rw [← key z (Circle.exp (w : ℂ).re), ← key z' (Circle.exp (w' : ℂ).re), h1, h3]
  have hre : (w : ℂ).re = (w' : ℂ).re := by
    have hinj := Circle.exp_injOn_Ico (a := -1) (b := 2) (by linarith [Real.two_le_pi])
    exact hinj ⟨rw1.1, by linarith [rw1.2]⟩ ⟨rw2.1, by linarith [rw2.2]⟩ h4
  rw [h4] at h1 h3
  have hz : z = z' := eq_of_zpow_eq_zpow (p := p) (q := q) ⟨-u, v, by linarith⟩
    (mul_right_cancel h3) (mul_right_cancel h1)
  rw [hz, Subtype.ext (Complex.ext hre him)]

/-- The tube `torusCurveTube p q u v` maps the core circle onto the curve `torusCurve p q`. -/
theorem torusCurveTube_image_core (p q u v : ℤ) :
    torusCurveTube p q u v '' {x | (x.2 : ℂ) = 0} = range (torusCurve p q) := by
  have key : ∀ z : Circle, torusCurveTube p q u v (z, ⟨0, mem_closedBall_self zero_le_one⟩) =
      torusCurve p q z := by
    intro z
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [torusCurveTube, torusCurve]
    · simp [torusCurveTube, torusCurve]
      ring
  ext y
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hw
    rw [hw', key]
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, key z⟩

/-- For coprime `p` and `q` the curve `torusCurve p q` is tame in the solid torus: it has a tube. -/
theorem exists_isTube_range_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    ∃ ν, Knot.IsTube (range (torusCurve p q)) ν := by
  obtain ⟨a, b, hab⟩ := h
  exact Knot.exists_isTube_of_isEmbedding_solidTorus
    ((continuous_torusCurveTube p q (-a) b).isClosedEmbedding
      (injective_torusCurveTube (by linarith))).isEmbedding (torusCurveTube_image_core p q (-a) b)

end Published3.SolidTorus
