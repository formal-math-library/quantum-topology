/-
The core circle of the annulus is no multiple of the empty diagram.
-/
import Canon.Lemmas.Homfly.Annulus.CoreCircle
import Canon.Lemmas.Homfly.Annulus.LinkingFunctional
import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.PlaneValue.Functional

/-!
# The core of the annulus is not a trivial circle

In the skein of the annulus over `ℚ` with `x = 1`, `v = 2` and `z = 3 / 2` the core circle is no
multiple of the empty diagram: a circle linked around the annulus sees it.

* `Homfly.Annulus.braidClosure_one_strand`: one strand closes to the core circle.
* `Homfly.Annulus.mk_coreCircle_ne_smul_empty`: the statement.
-/

noncomputable section

namespace Homfly.Annulus

open Set Braid
open scoped Manifold

/-- One strand closes to the core circle with the vertical field. -/
theorem braidClosure_one_strand {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    braidClosure x v z (1 : BraidGroup 1) = ClosedSkein.mk x v z coreCircle := by
  have h1 : (1 : BraidGroup 1) = BraidGroup.mk 1 (FreeGroup.mk []) := (map_one _).symm
  rw [h1]
  refine ((mk_eq_braidClosure x v z ?_)).symm
  refine Eq.trans (AnnulusLoop.mk_eq_loopClass (ClosedBraid.isConfLoop_strandPos _) ?_)
    (AnnulusLoop.braidClass_mk _ ([] : List (Fin (1 - 1) × Bool))).symm
  have hl : AnnulusLoop.loopPoints
      (fun (k : Fin 1) θ => (ClosedBraid.strandPos ([] : List (Fin (1 - 1) × Bool)) k θ).1)
      (fun k θ => (ClosedBraid.strandPos [] k θ).2) =
      framedPointsOn (fun θ => ClosedBraid.cyl (3 / 2, 0) θ) (fun _ => vertical) univ := by
    have hp : ∀ (k : Fin 1) θ, AnnulusLoop.squashPos
        (fun (k : Fin 1) θ => (ClosedBraid.strandPos ([] : List (Fin (1 - 1) × Bool)) k θ).1)
        (fun k θ => (ClosedBraid.strandPos [] k θ).2) k θ = (3 / 2, 0) := fun k θ => by
      fin_cases k
      simp [AnnulusLoop.squashPos, AnnulusLoop.squash, ClosedBraid.strandPos, ClosedBraid.pagePos,
        strand]
      norm_num
    simp only [AnnulusLoop.loopPoints, hp]
    exact iUnion_const _
  rw [hl]
  have : coreCircle.1.points = framedPointsOn
      (fun t => ClosedBraid.cyl (3 / 2, 0) (2 * Real.pi * t)) (fun _ => vertical) univ := by
    ext q
    simp [FramedCurves.points, coreCircle]
  exact this.trans (AnnulusLoop.framedPointsOn_comp_mul
    (fun θ => ClosedBraid.cyl (3 / 2, 0) θ) (fun _ => vertical) Real.two_pi_pos)

/-- **The core circle is no multiple of the empty diagram** in the skein of the annulus over `ℚ`
with `x = 1`, `v = 2` and `z = 3 / 2`. -/
theorem mk_coreCircle_ne_smul_empty (c : ℚ) :
    ClosedSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ) coreCircle ≠
      c • ClosedSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ)
        (ClosedLink.empty region) := by
  set v : ℚˣ := Units.mk0 2 two_ne_zero
  have hz : IsUnit (3 / 2 : ℚ) := isUnit_iff_ne_zero.2 (by norm_num)
  obtain ⟨g, hg0, hg⟩ := exists_linkingFunctional (R := ℚ) (K := ℚ) (x := 1) (v := v)
    hz (RingHom.id ℚ) (x' := 1) (v' := v) (s' := v) rfl rfl (by norm_num [v]) (by norm_num [v])
    (planeValue 1 v hz) (planeValue_mk 1 v hz)
  intro h
  have hδ : circleValue v v = -1 := by norm_num [circleValue, v]
  have e0 := congrArg (g 0) h
  have e1 := congrArg (g 1) h
  rw [← braidClosure_one_strand, map_smulₛₗ, hg, hg0, map_one, one_mul, linkingBraid,
    map_one, skeinTrace_apply, map_one, HeckeAlgebraB.Induced.family_one, mul_one, hδ] at e0
  rw [← braidClosure_one_strand, map_smulₛₗ, hg, hg0, map_one, one_mul, hδ] at e1
  simp at e0
  have k := skeinTrace_mul_linkingBraid (1 : ℚˣ) v v 0 1 1
  rw [map_one, one_mul, map_one, one_mul, pow_one, pow_one,
    HeckeAlgebraB.Induced.meridian_zero, one_mul, pow_one, map_smul, HeckeAlgebraB.Induced.trGen_one, e1] at k
  simp [hδ, heckeParam, v] at k
  norm_num [← e0] at k

end Homfly.Annulus
