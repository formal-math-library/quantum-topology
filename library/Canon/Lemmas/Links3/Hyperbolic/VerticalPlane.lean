import Canon.Lemmas.Hyperbolic.Reflection.Wall
import Canon.Published3.Hyperbolic.OrientedPlane

/-!
# Reflections in vertical planes of hyperbolic 3-space

In the upper half-space the reflection in a vertical plane is a Euclidean reflection: it fixes the
height and reflects the complex coordinate in a line.

## Main results

* `Published3.Hyperbolic.OrientedPlane.reflection_vertical`: the coordinates of the mirror image.
-/

namespace Published3.Hyperbolic.OrientedPlane

open Complex ComplexConjugate

/-- The mirror image of the point `(z, t)` in the vertical plane over `2 Re (conj b * z) + d = 0` is
the point `(-b² (conj z) - b d, t)`. -/
theorem reflection_vertical {v : OrientedPlane} (hv : v.a = 0) (p : Hyperbolic.UpperHalfSpace) :
    (v.reflection p).z = -v.b ^ 2 * conj p.z - v.b * v.d ∧ (v.reflection p).t = p.t := by
  have hp := p.t_pos.ne'
  have hn := v.normSq_sub_mul
  change ((⟨v.a, v.b, v.d, v.normSq_sub_mul⟩ : Hyperbolic.Wall).refl p).z = _ ∧
    ((⟨v.a, v.b, v.d, v.normSq_sub_mul⟩ : Hyperbolic.Wall).refl p).t = _
  rw [Hyperbolic.Wall.refl_z, Hyperbolic.Wall.refl_t]
  simp only [Hyperbolic.Wall.value, Hyperbolic.Wall.coordN, Hyperbolic.Wall.coordW,
    Hyperbolic.Wall.coordD, hv, zero_mul, add_zero, div_one, zero_add, ofReal_one, and_true,
    normSq_apply, sub_zero] at hn ⊢
  apply Complex.ext <;>
    simp only [pow_two, mul_re, mul_im, sub_re, sub_im, neg_re, neg_im, conj_re, conj_im,
      ofReal_re, ofReal_im, div_ofReal_re, div_ofReal_im] <;> field_simp
  · linear_combination -p.z.re * hn
  · linear_combination -p.z.im * hn

end Published3.Hyperbolic.OrientedPlane
