/-
The stable and the unstable ones among the sixteen critical classes on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Orbits

/-!
# The types of the sixteen critical classes

## Main results

* `TorusCube.mem_stableClasses_iff`, `TorusCube.mem_unstableClasses_iff`: the type of a class is the
  sign of its rate.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s r : ℝ} {p : ℍ[ℝ]}

/-- The rate of an eigenspinor over a constant form. -/
theorem rate_cubePoint (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p) :
    rate isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (cubePoint m r p) =
      s + ν ⬝ᵥ m + β := by
  rw [rate_cube (c := cubePoint m r p) contMDiff_const]
  show turnedRate (fun _ => p) + (ν ⬝ᵥ (∫ _, m ∂haar 3) + β) * ∫ _, ‖p‖ ^ 2 ∂haar 3 = _
  rw [turnedRate_const, hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
  simp [add_assoc]

variable {a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}
  (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p) (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p))
include hp hs ha

/-- All representatives of a class have its rate. -/
theorem rate_eq_of_isRepresentedBy (h0 : HasRates ν β) {c : BlownUp (FlatTorus 3)}
    (hc : a.IsRepresentedBy _ _ _ c) :
    rate isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) c = s + ν ⬝ᵥ m + β := by
  obtain ⟨m', s', p', -, hp', hs', rfl⟩ := (isCriticalPoint_cube_iff h0).1 hc.choose
  obtain ⟨rfl, z, -, rfl⟩ := exists_phase_of_isRepresentedBy hp ha hc
  exact rate_cubePoint hp' (by rw [unitI_mul_mul_phase, hs, smul_mul_assoc])

/-- **The stable classes** are those of positive rate. -/
theorem mem_stableClasses_iff (h0 : HasRates ν β) :
    a ∈ stableClasses isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) ↔
      0 < s + ν ⬝ᵥ m + β := by
  refine ⟨fun ⟨c, hc, _, h⟩ => rate_eq_of_isRepresentedBy hp hs ha h0 hc ▸ h, fun h =>
    ⟨_, ha, rfl, (rate_cubePoint hp hs).symm ▸ h⟩⟩

/-- **The unstable classes** are those of negative rate. -/
theorem mem_unstableClasses_iff (h0 : HasRates ν β) :
    a ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) ↔
      s + ν ⬝ᵥ m + β < 0 := by
  refine ⟨fun ⟨c, hc, _, h⟩ => rate_eq_of_isRepresentedBy hp hs ha h0 hc ▸ h, fun h =>
    ⟨_, ha, rfl, (rate_cubePoint hp hs).symm ▸ h⟩⟩

end FurtherTheory.TorusCube
