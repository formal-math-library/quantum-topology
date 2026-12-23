/-
The core circle of the annulus as the closure of the braid on one strand.
-/
import Canon.Homfly.AnnulusClosure
import Canon.Lemmas.Homfly.Annulus.CoreCircle

/-!
# The core circle of the annulus is the closure of one strand

The circle of radius `3 / 2` at height `0` with the vertical field is a framed link over the
annulus `1 ≤ ‖w‖ ≤ 2`.  It is isotopic there to the closed braid of the only braid on one strand.

## Main results

* `Published2.Links.Homfly.mk_coreCircle_eq_closureClass`: the isotopy classes are the same.
* `Published2.Links.Homfly.mk_coreCircle_eq_braidClosure`: so are the elements of the skein of
  the annulus, over every ring and for all parameters.
-/

noncomputable section

namespace Published2.Links.Homfly

open Set Braid Braid.ClosedBraid _root_.Homfly

/-- The strand of the empty word runs at the squashed radius `3 / 2` and at height `0`. -/
theorem squashPos_strandPos_nil (k : Fin 1) (θ : ℝ) :
    AnnulusLoop.squashPos (fun k θ => (strandPos ([] : List (Fin (1 - 1) × Bool)) k θ).1)
      (fun k θ => (strandPos [] k θ).2) k θ = (3 / 2, 0) := by
  fin_cases k
  simp [AnnulusLoop.squashPos, AnnulusLoop.squash, strandPos, pagePos, strand]
  norm_num

/-- **The core circle of the annulus is isotopic to the closure of the braid on one strand**, as a
framed link over the annulus. -/
theorem mk_coreCircle_eq_closureClass :
    Quot.mk _ Annulus.coreCircle = Annulus.closureClass (1 : BraidGroup 1) := by
  have h1 : (1 : BraidGroup 1) = BraidGroup.mk 1 (FreeGroup.mk []) := (map_one _).symm
  rw [Annulus.closureClass_eq_braidClass, h1, AnnulusLoop.braidClass_mk]
  refine AnnulusLoop.mk_eq_loopClass (isConfLoop_strandPos _) ?_
  simp only [AnnulusLoop.loopPoints, squashPos_strandPos_nil, iUnion_const]
  rw [← AnnulusLoop.framedPointsOn_comp_mul (fun θ => cyl (3 / 2, 0) θ) (fun _ => vertical)
    Real.two_pi_pos]
  ext q
  simp [FramedCurves.points, Annulus.coreCircle]

/-- **In the skein of the annulus the core circle is the closure of the braid on one strand**, over
every commutative ring and for all parameters. -/
theorem mk_coreCircle_eq_braidClosure {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    ClosedSkein.mk x v z Annulus.coreCircle = Annulus.braidClosure x v z (1 : BraidGroup 1) := by
  rw [Annulus.braidClosure, ← mk_coreCircle_eq_closureClass]
  rfl

end Published2.Links.Homfly
