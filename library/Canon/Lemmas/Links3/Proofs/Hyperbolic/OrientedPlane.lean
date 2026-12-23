import Canon.Lemmas.Hyperbolic.Reflection.Volume
import Canon.Published3.Hyperbolic.OrientedPlane

/-!
# Oriented planes of hyperbolic 3-space

`Hyperbolic.Wall` is an oriented plane given by the same coefficients as the official
`Published3.Hyperbolic.OrientedPlane`.  The reflections agree, and the linear function of a wall is
twice the hyperbolic sine of the signed distance to it.

## Main definitions and results

* `planeEquiv`: the walls are the oriented planes.
* `value_eq`, `reflMatrix_eq`, `refl_eq`, `reflect_eq`: the functions and reflections of a wall.
-/

namespace Published3.Links.OrientedPlane

open Published3.Hyperbolic

/-- **Oriented planes.**  The walls are the oriented planes with the same coefficients. -/
def planeEquiv : _root_.Hyperbolic.Wall ≃ OrientedPlane where
  toFun u := ⟨u.a, u.b, u.d, u.normal⟩
  invFun u := ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (u v : _root_.Hyperbolic.Wall)

/-- The linear function of a wall is twice the hyperbolic sine of the signed distance to it. -/
theorem value_eq (p : _root_.Hyperbolic.UpperHalfSpace) :
    u.value p = 2 * (planeEquiv u).side p := by
  have h : (p.t : ℂ)⁻¹ = ((p.t⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
  have hp := p.t_pos.ne'
  simp only [_root_.Hyperbolic.Wall.value, OrientedPlane.side, _root_.Hyperbolic.Wall.coordN,
    _root_.Hyperbolic.Wall.coordW, _root_.Hyperbolic.Wall.coordD, planeEquiv, Equiv.coe_fn_mk,
    div_eq_mul_inv p.z, h, ← mul_assoc, Complex.re_mul_ofReal]
  field_simp

/-- The matrices of the reflections are equal. -/
theorem reflMatrix_eq : u.reflMatrix = (planeEquiv u).reflectionMatrix :=
  rfl

/-- The reflections are equal. -/
theorem refl_eq : u.refl = (planeEquiv u).reflection :=
  rfl

/-- The mirror images of an oriented plane are equal. -/
theorem reflect_eq : planeEquiv (u.reflect v) = (planeEquiv u).reflect (planeEquiv v) :=
  rfl

end Published3.Links.OrientedPlane
