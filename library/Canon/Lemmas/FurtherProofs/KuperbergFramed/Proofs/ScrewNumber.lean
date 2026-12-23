/-
The number of a screw.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.RotorNumber
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Screw

/-!
# The number of a screw

The number of a change of frame by a screw is four times the signed count of the points where its
angle is a right one and its direction is the first coordinate vector.

## Main results

* `FurtherProofs.KuperbergFramed.hasLocalNumber_screw`: the number.
-/

open Set Filter Module Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {a : VecThree → ℝ} {u : VecThree → VecThree} {K U : Set VecThree}

/-- The points where the angle is a right one and the direction the first coordinate vector. -/
def screwSet (a : VecThree → ℝ) (u : VecThree → VecThree) : Set VecThree :=
  {x | Real.cos (a x) = 0 ∧ u x = EuclideanSpace.single 0 1}

/-- The signed count of these points. -/
def screwCount (a : VecThree → ℝ) (u : VecThree → VecThree) : ℤ :=
  ∑ᶠ x ∈ screwSet a u, (SignType.sign (fderiv ℝ (screwMap a u) x).det : ℤ)

/-- **The number of a screw.** -/
theorem hasLocalNumber_screw (ha : Continuous a) (hu : Continuous u) (hu1 : ∀ x, ‖u x‖ = 1)
    (hK : IsCompact K) (h1 : ∀ x ∉ K, screw (a x) (u x) = 1) (hU : IsOpen U)
    (haU : ContDiffOn ℝ ∞ a U) (huU : ContDiffOn ℝ ∞ u U) (hsU : screwSet a u ⊆ U)
    (hreg : ∀ x ∈ screwSet a u, (fderiv ℝ (screwMap a u) x).det ≠ 0) :
    HasLocalNumber (fun x => rotor (screw (a x) (u x))) (4 * screwCount a u) := by
  have hset : negativeSet (fun x => screw (a x) (u x)) = screwSet a u :=
    ext fun x => screw_negative_iff (hu1 x) (a x)
  have hdet : ∀ x ∈ screwSet a u, (fderiv ℝ (fun z => vec (screw (a z) (u z))) x).det =
      -2 * (fderiv ℝ (screwMap a u) x).det := fun x hx => by
    have hxU := hU.mem_nhds (hsU hx)
    exact det_fderiv_screw ((haU.contDiffAt hxU).differentiableAt (by simp))
      ((huU.contDiffAt hxU).differentiableAt (by simp)) hx.1 hx.2
  have h0 : ∀ x, screw (a x) (u x) ≠ 0 := fun x hx => by
    have h := normSq_screw (hu1 x) (a x)
    rw [hx, map_zero] at h
    exact zero_ne_one h
  have h := hasLocalNumber_rotor_of_continuous (continuous_screw ha hu) h0 hK h1 hU
    (contDiffOn_screw haU huU) (hset.trans_subset hsU)
    fun x hx => by
      rw [hset] at hx
      rw [hdet x hx]
      exact mul_ne_zero (by norm_num) (hreg x hx)
  have h2 : negativeCount (fun x => screw (a x) (u x)) = -screwCount a u := by
    rw [negativeCount, hset, screwCount, ← finsum_neg_distrib]
    refine finsum_congr fun x => ?_
    rw [← finsum_neg_distrib]
    refine finsum_congr fun hx => ?_
    rw [hdet x hx, sign_mul, sign_neg (show (-2 : ℝ) < 0 by norm_num)]
    simp
  rw [h2] at h
  convert h using 1
  push_cast
  ring

end FurtherProofs.KuperbergFramed

end
