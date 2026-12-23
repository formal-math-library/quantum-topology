import Canon.FurtherTheory.StolzTeichner.Twist

/-!
# Homogeneous functions in bilinear maps

A homogeneous function can be moved out of a bilinear map of families up to a sign.

## Main results

* `FurtherTheory.ModuleSheaf.Bilinear.app_smul_smul`
-/

open TopologicalSpace

noncomputable section

universe u

namespace FurtherTheory.ModuleSheaf.Bilinear

variable {S : CSManifold.{u}} {V V' W : ModuleSheaf S} (b : Bilinear V V' W) {U : Opens S.space}
  {x : V.sections U} {p q : ℕ}

/-- Homogeneous functions can be moved out of a bilinear map up to the sign of the degrees. -/
theorem app_smul_right_of_hasDegree {a : S.functions U}
    (hx : V.HasDegree x p) (ha : (S.functions U).parity a = (-1 : ℤ) ^ q • a) (y : V'.sections U) :
    b.app U x (a • y) = (-1 : ℤ) ^ (p * q) • a • b.app U x y := by
  rcases q.even_or_odd with hq | hq
  · rw [hq.neg_one_pow, one_smul] at ha
    rw [(hq.mul_left p).neg_one_pow, one_smul, b.app_smul_right_even U a x y ha]
  · rw [hq.neg_one_pow, neg_one_smul] at ha
    rw [b.app_smul_right_odd U a x y ha, hx, mul_comm p, pow_mul, hq.neg_one_pow, map_zsmul,
      LinearMap.smul_apply]
    exact smul_comm _ _ _

theorem app_smul_smul (a : S.functions U) {c : S.functions U}
    (hx : V.HasDegree x p) (hc : (S.functions U).parity c = (-1 : ℤ) ^ q • c) (y : V'.sections U) :
    b.app U (a • x) (c • y) = (-1 : ℤ) ^ (p * q) • (a * c) • b.app U x y := by
  rw [b.app_smul_left, b.app_smul_right_of_hasDegree hx hc, smul_comm a, smul_smul]

end FurtherTheory.ModuleSheaf.Bilinear

end
