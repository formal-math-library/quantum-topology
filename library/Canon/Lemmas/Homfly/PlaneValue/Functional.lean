/-
The linear form on the skein of a region of the plane that takes a framed link to its value.
-/
import Canon.Lemmas.Homfly.PlaneValue.SkeinTriple
import Canon.Lemmas.Homfly.PlaneValue.Circle
import Canon.Lemmas.Homfly.PlaneValue.TwistRelation
import Canon.Lemmas.Homfly.Writhe.Crossing

/-!
# The value as a linear form on the skein

The value of a framed link satisfies the relations of the skein of a region of the plane: the
writhe turns the HOMFLY relation of the links into the crossing relation and makes a twist the
scalar `x v⁻¹`, and a trivial circle keeps it, so the value descends to the skein.

## Main definitions

* `Homfly.planeValue x v hz`: the linear form.

## Main results

* `Homfly.planeValue_mk`, `Homfly.planeValue_empty`: its values.
-/

noncomputable section

namespace Homfly

open Set Skein
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z) {F : Set ℂ}

/-- The value satisfies the crossing relation of the skein. -/
theorem planeInvariant_skein {φ : R3 → R3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {Tp Tm T₀ : ClosedLink F}
    (hp : ShowsPicture φ positiveCrossing Tp) (hm : ShowsPicture φ negativeCrossing Tm)
    (h₀ : ShowsPicture φ orientedSmoothing T₀) (ham : AgreeOff φ Tp Tm)
    (ha₀ : AgreeOff φ Tp T₀) :
    (↑x⁻¹ : R) * planeInvariant x v hz Tp - (x : R) * planeInvariant x v hz Tm =
      z * planeInvariant x v hz T₀ := by
  have wp := writhe_sub_of_positiveCrossing hφ Tp.2 T₀.2 hp h₀ ha₀
  have wm := writhe_sub_of_negativeCrossing hφ Tm.2 T₀.2 hm h₀
    (ham.symm.trans ha₀)
  have hℓ := linkValue_skein v hz hφ hp hm h₀ ham ha₀
  have ep : Tp.1.writhe = T₀.1.writhe + 1 := by omega
  have em : Tm.1.writhe = T₀.1.writhe + -1 := by omega
  simp only [planeInvariant, ep, em, zpow_add, zpow_neg, zpow_one, mul_inv, inv_inv, Units.val_mul]
  linear_combination (((x * v⁻¹) ^ T₀.1.writhe : Rˣ) : R) * hℓ +
    ((((x * v⁻¹) ^ T₀.1.writhe : Rˣ) : R) * (↑v⁻¹ : R) * linkValue v hz Tp.2.link -
      (((x * v⁻¹) ^ T₀.1.writhe : Rˣ) : R) * (v : R) * linkValue v hz Tm.2.link) * x.inv_mul

/-- The value of a positive twist is `x v⁻¹` times that of the straight strand. -/
theorem planeInvariant_twistedStrand {φ : R3 → R3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {T T' : ClosedLink F}
    (h : ShowsPicture φ (twistedStrand 1) T) (h' : ShowsPicture φ (twistedStrand 0) T')
    (ha : AgreeOff φ T T') :
    planeInvariant x v hz T = (x : R) * (↑v⁻¹ : R) * planeInvariant x v hz T' := by
  have hw := writhe_sub_of_twistedStrand hφ T.2 T'.2 h h' ha
  have e : T.1.writhe = T'.1.writhe + 1 := by omega
  rw [planeInvariant, planeInvariant, e, zpow_add, zpow_one,
    linkValue_eq_of_twistedStrand v hz hφ h h' ha]
  push_cast
  ring

/-- The value on isotopy classes of framed links. -/
private def classValue : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) → R :=
  Quot.lift (planeInvariant x v hz) fun _ _ h => planeInvariant_eq_of_isotopic x v hz h

/-- **The value in the plane is a linear form on the skein.** -/
def planeValue : ClosedSkein F x v z →ₗ[R] R :=
  Submodule.liftQ _ (Finsupp.linearCombination R (classValue x v hz)) (Submodule.span_le.2 (by
    rintro w ((⟨φ, Tp, Tm, Tz, hφ, hp, hm, h₀, ham, ha₀, rfl⟩ |
      ⟨φ, T, T', hφ, h, h', ha, rfl⟩) | ⟨φ, T, T', hφ, h, h', ha, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        smul_eq_mul, classValue]
    · rw [planeInvariant_skein x v hz hφ.1 hp hm h₀ ham ha₀, sub_self]
    · rw [planeInvariant_twistedStrand x v hz hφ.1 h h' ha, one_mul, sub_self]
    · rw [planeInvariant_trivialCircle x v hz hφ.1 h h' ha, sub_self]))

/-- The linear form takes the class of a framed link to its value. -/
theorem planeValue_mk (L : ClosedLink F) :
    planeValue x v hz (ClosedSkein.mk x v z L) = planeInvariant x v hz L := by
  show Finsupp.linearCombination R (classValue x v hz) (Finsupp.single (Quot.mk _ L) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- The empty link has the value `1`. -/
theorem planeValue_empty :
    planeValue x v hz (ClosedSkein.mk x v z (ClosedLink.empty F)) = 1 := by
  rw [planeValue_mk, planeInvariant_empty]

end Homfly
