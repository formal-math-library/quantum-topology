/-
The signed counts of the trajectories cut out by a section on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.EdgeCounts
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.OrientedTurns

/-!
# The counts of the turns

A section of the line bundle of the basepoint cuts out one trajectory between the eigenspaces over
each vertex of the cube.  So the signed count of a turn is a sign, and the matrix of the signed
counts commutes with the differential.

## Main results

* `TorusCube.isUnit_integralCutReducible`: **the count of a turn** is a sign.
* `TorusCube.finsum_integralCutReducible_comm`: the matrix **commutes with the differential**.
* `TorusCube.integralCut_eq`: for some parameters all trajectories that are cut out are reducible.
-/

open scoped Manifold Quaternion
open Function MonopoleFloer Manifold Manifold.FlatTorus SeibergWitten
open FurtherProofs.MonopoleKnot

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s t : ℝ} {x y : ℍ[ℝ]}
  (d : OrientationData isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β))
  {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}
  (σ : {σ : BlownUp (FlatTorus 3) → ℂ //
    IsGenericSection isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) 0 σ})

/-- Without trajectories that are cut out the count is zero. -/
theorem integralCutReducible_eq_zero (h : cutReducibleTrajectories isLocalFrameOn_torus
    (torusFrame 0) (cubePerturbation ν β) σ a b = ∅) : integralCutReducible d σ a b = 0 := by
  simp [integralCutReducible, signedCount, h]

/-- **All trajectories that are cut out are reducible** if the rate does not grow with the form. -/
theorem integralCut_eq (hν : ν ≤ 0) (h0 : HasRates ν β)
    (hab : ¬(a ∈ unstableClasses _ _ _ ∧ b ∈ stableClasses _ _ _)) :
    integralCut d σ a b = integralCutReducible d σ a b := by
  rw [integralCut]
  split_ifs with h
  · rfl
  · simp only [integralCutReducible, h, hab, if_false, cutTrajectories_eq hν h0]

variable (hσ : σ.1 = valueSection (x - y)) (ex : unitI * x * unitI = x)
  (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h0 : HasRates ν β)

include hσ ex ey hx hy h0

/-- The count of a turn is the sign of the trajectory with the factor of the map `U`. -/
private theorem integralCutReducible_eq (es : 1 + ν ⬝ᵥ m + β = s) (et : -1 + ν ⬝ᵥ m + β = t)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 x))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m 0 y)) {ε : ℤ}
    (h : IsCountOf d.representative d.framing (cutReducibleTrajectories isLocalFrameOn_torus
      (torusFrame 0) (cubePerturbation ν β) (valueSection (x - y)) a b)
        (OrientsTurn ν β (valueSection (x - y)) s t) a b ε) :
    integralCutReducible d σ a b = turnFactor (d.framing a) s t * ε := by
  have h1 := (mem_stableClasses_iff hx (ex.trans (one_smul ℝ x).symm) ha h0).and
    (mem_unstableClasses_iff hy (ey.trans (neg_one_smul ℝ y).symm) hb h0)
  have h1' := (mem_unstableClasses_iff hx (ex.trans (one_smul ℝ x).symm) ha h0).and
    (mem_stableClasses_iff hy (ey.trans (neg_one_smul ℝ y).symm) hb h0)
  rw [es, et] at h1 h1'
  rw [← hσ] at h
  have h2 := signedCount_eq_of_isCountOf d h
  rw [← h2]
  by_cases h3 : 0 < s ∧ t < 0
  · simp only [integralCutReducible, turnFactor, if_pos h3, if_pos (h1.2 h3)]
    congr 3
    exact funext₂ fun γ b => (congrArg _ (if_pos h3)).symm
  · simp only [integralCutReducible, turnFactor, if_neg h3, if_neg (h1.not.2 h3),
      if_neg (h1'.not.2 fun h => by linarith [h.1, h.2]), one_mul]
    congr 2
    exact funext₂ fun γ b => (congrArg _ (if_neg h3)).symm

/-- **The count of a turn** is a sign. -/
theorem isUnit_integralCutReducible (hm : ∀ j, m j ^ 2 = 1)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 x))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m 0 y)) :
    IsUnit (integralCutReducible d σ a b) := by
  obtain ⟨ε, h⟩ := (isOriented d).exists_isCountOf_turn h0 ex ey hx hy hm rfl rfl ha hb
  rw [integralCutReducible_eq d σ hσ ex ey hx hy h0 rfl rfl ha hb h, turnFactor]
  refine .mul ?_ h.exists_parity.1
  split_ifs
  exacts [(isUnit_one.neg.pow _).neg, isUnit_one]

/-- **The matrix of the counts commutes with the differential.** -/
theorem finsum_integralCutReducible_comm
    (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) :
    ∑ᶠ c, integralRigidReducible d a c * integralCutReducible d σ c b =
      ∑ᶠ c, integralCutReducible d σ a c * integralRigidReducible d c b := by
  refine finsum_mul_comm h0 (fun _ _ => integralRigidReducible_eq_zero d) ex ey hx hy
    (fun _ _ h => integralCutReducible_eq_zero d σ (by rwa [hσ]))
    (fun {m k a b c c'} hm ha hc hc' hb => ?_) a b
  obtain ⟨σ₁, σ₂, σ₃, σ₄, ⟨h1, h2, h3, h4⟩, h⟩ :=
    (isOriented d).exists_isCountOf_comm h0 ex ey hx hy hm rfl rfl rfl rfl ha hc hc' hb
  have hn := update_sq_eq_one hm k (show (-1 : ℝ) ^ 2 = 1 by norm_num)
  have h' := update_sq_eq_one hm k (one_pow 2)
  rw [integralRigidReducible_eq d h0 hn h' hx (ex.trans (one_smul ℝ x).symm) rfl rfl ha hc h1,
    integralCutReducible_eq d σ hσ ex ey hx hy h0 rfl rfl hc hb h2,
    integralCutReducible_eq d σ hσ ex ey hx hy h0 rfl rfl ha hc' h3,
    integralRigidReducible_eq d h0 hn h' hy (ey.trans (neg_one_smul ℝ y).symm) rfl rfl hc' hb h4, h]

end FurtherTheory.TorusCube
