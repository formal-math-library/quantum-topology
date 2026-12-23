/-
The class of a framed knot in the framed skein of space when its framing is turned.
-/
import Canon.Lemmas.Homfly.PlaneValue.Equiv
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.OfFramedLink
import Canon.Lemmas.Homfly.Writhe.TwistFormula

/-!
# Turns of the framing in the framed skein of space

* `SkeinCount.mk_ofFramedLink_twist`: `k` positive turns are the factor `v ^ (-k)`.
-/

namespace SkeinCount

noncomputable section

open Homfly

/-- For invertible `z`, `k` positive turns of the framing of a knot multiply its class in the framed
skein of space by `v ^ (-k)`. -/
theorem mk_ofFramedLink_twist {R : Type*} [CommRing R] (v : Rˣ) {z : R} (hz : IsUnit z)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (k : ℤ) :
    ClosedSkein.mk 1 v z (ofFramedLink (K.twist fun _ => k)) =
      ((v⁻¹ ^ k : Rˣ) : R) • ClosedSkein.mk 1 v z (ofFramedLink K) := by
  obtain ⟨H, hH, -⟩ := exists_planeEquiv_of_linearMap 1 v hz hz.val_inv_mul (planeValue 1 v hz)
    (planeValue_mk 1 v hz)
  apply H.injective
  rw [map_smul, hH, hH, planeInvariant, planeInvariant]
  have hw : (ofFramedLink (K.twist fun _ => k)).1.writhe = (ofFramedLink K).1.writhe + k := by
    have e := (Writhe.writhe_turn (ofFramedLink K).2.isFramed
      (A := fun _ t => k * (2 * Real.pi * t))
      (fun _ => contDiff_const.mul (contDiff_const.mul contDiff_id)) (k := fun _ => k)
      fun _ t => by ring).trans (congrArg _ (Fin.sum_univ_one fun _ => k))
    refine Eq.trans (congrArg (Writhe.writhe _) (funext fun i => funext fun t => ?_)) e
    have hd : deriv (fun t => K.toFun i (2 * Real.pi * t)) t =
        (2 * Real.pi) • deriv (K.toFun i) (2 * Real.pi * t) := by rw [deriv_comp_mul_left]
    show Knot.normalRot (deriv (K.toFun i) (2 * Real.pi * t)) (Knot.normalPart
      (deriv (K.toFun i) (2 * Real.pi * t)) (K.framing i (2 * Real.pi * t)))
        (k * (2 * Real.pi * t)) =
      Knot.normalRot (deriv (fun t => K.toFun i (2 * Real.pi * t)) t) (Knot.normalPart
        (deriv (fun t => K.toFun i (2 * Real.pi * t)) t) (K.framing i (2 * Real.pi * t))) _
    rw [hd, Writhe.normalPart_smul Real.two_pi_pos.ne', Knot.normalRot, Knot.normalRot,
      Writhe.normalQuarter_smul Real.two_pi_pos]
  have hl : linkValue v hz (ofFramedLink (K.twist fun _ => k)).2.link =
      linkValue v hz (ofFramedLink K).2.link := rfl
  rw [hw, hl, one_mul, zpow_add, Units.val_mul, smul_eq_mul]
  ring

end

end SkeinCount
