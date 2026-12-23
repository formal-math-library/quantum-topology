import Canon.Lemmas.Knot.PlaneDisc
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# The round circle of the explicit tube

The explicit tube `S¹ × ℂ → ℝ³` of the proofs has as its core the set `Canon.UnknotTube.knot`, the
unit circle of the horizontal plane.  This set is the image of the official unknot `Knot.unknot`.
-/

namespace Published2.Links.UnknotTube

/-- The round circle about which the proofs build their explicit tube is the image of the official
unknot. -/
theorem knot_eq_carrier_unknot : Canon.UnknotTube.knot = Knot.unknot.carrier := by
  ext p
  have h : ‖p‖ = 1 ↔ ‖p‖ ^ 2 = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).symm
  rw [Knot.mem_carrier_unknot_iff, and_comm (b := p 2 = 0)]
  refine and_congr_right fun h2 => ?_
  rw [h, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h2]
  simp

/-- The core `S¹ × {0}` of the explicit tube of the proofs is carried onto the image of the official
unknot, and the core point over `exp (i t)` is the point of the unknot with parameter `t`. -/
theorem tube_exp_zero (t : ℝ) :
    Canon.UnknotTube.tube (Circle.exp t, 0) = Knot.unknot 0 t := by
  change Canon.UnknotTube.tube (Circle.exp t, 0) = Knot.unknotCurve t
  ext i
  fin_cases i <;>
    simp [Canon.UnknotTube.tube, Canon.UnknotTube.tubeMap, Canon.UnknotTube.den,
      Canon.UnknotTube.point, Knot.unknotCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

end Published2.Links.UnknotTube
