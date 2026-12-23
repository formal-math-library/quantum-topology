import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleModel
import Canon.Published2.Morse.StandardFlow

/-!
# The flow at a saddle of index two

The proofs write the points of `ℝ⁴` as pairs of complex numbers.  Their linear flow at a saddle of
index two contracts the first number and stretches the second.  In real coordinates it is the
official standard flow of index `2`.

## Main results

* `Published2.Links.Morse.coordinates_saddleFlow`.
-/

noncomputable section

namespace Published2.Links.Morse

/-- The real coordinates of a pair of complex numbers. -/
def coordinates : (ℂ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.1.re, p.1.im, p.2.re, p.2.im]
  invFun v := (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- **The flow at a saddle of index two** is, in real coordinates, the standard flow of index `2`,
at all times and all points. -/
theorem coordinates_saddleFlow (t : ℝ) (p : ℂ × ℂ) :
    coordinates (Canon.saddleFlow t p) = Published2.Morse.standardFlow 2 t (coordinates p) := by
  ext i
  fin_cases i
  · exact Complex.smul_re (Real.exp (-t)) p.1
  · exact Complex.smul_im (Real.exp (-t)) p.1
  · exact Complex.smul_re (Real.exp t) p.2
  · exact Complex.smul_im (Real.exp t) p.2

end Published2.Links.Morse
