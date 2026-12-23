/-
The signed counts of the rigid reducible trajectories on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Orientations

/-!
# The counts along the edges of the cube

The flow on the flat three-torus has one rigid reducible trajectory along each edge of the cube of
critical classes.  So the signed count of an edge is a sign, and the matrix of the signed counts has
square zero, whatever the types of the classes.

## Main results

* `TorusCube.isUnit_integralRigidReducible`: **the count of an edge** is a sign.
* `TorusCube.integralRigidReducible_square`: **the two ways round a square** cancel.
* `TorusCube.finsum_integralRigidReducible_mul`: **the square of the matrix** is zero.
-/

open scoped Manifold Quaternion
open Function MonopoleFloer Manifold Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m m' : Fin 3 → ℝ} {β s x y : ℝ} {k : Fin 3} {p : ℍ[ℝ]} {ε : ℤ}
  (d : OrientationData isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β))
  {a b c : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- The count from `a` to `b` is the sign of the trajectories with the factor of the
differential. -/
theorem integralRigidReducible_eq (h0 : HasRates ν β) (hm : ∀ j, m j ^ 2 = 1)
    (hm' : ∀ j, m' j ^ 2 = 1) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
    (ex : s + ν ⬝ᵥ m + β = x) (ey : s + ν ⬝ᵥ m' + β = y)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m' 0 p))
    (h : IsRigidCount d.representative d.framing (OrientsEdge ν β x y) a b ε) :
    integralRigidReducible d a b = edgeFactor (d.framing a) x y * ε := by
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs
  have hx : x ≠ 0 := ex ▸ h0 _ _ hm hs2
  have hy : y ≠ 0 := ey ▸ h0 _ _ hm' hs2
  have a1 := mem_stableClasses_iff hp hs ha h0
  have a2 := mem_unstableClasses_iff hp hs ha h0
  have b1 := mem_stableClasses_iff hp hs hb h0
  have b2 := mem_unstableClasses_iff hp hs hb h0
  rw [ex] at a1 a2
  rw [ey] at b1 b2
  have h := signedCount_eq_of_isCountOf d h
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;>
    simp only [integralRigidReducible, edgeFactor, edgeSign, a1, a2, b1, b2, hx, hy,
      hx.not_gt, hy.not_gt, and_self, and_true, and_false, if_true, if_false]
  · rw [← h, neg_one_mul]
    congr 3
    exact funext₂ fun γ b => ((if_neg fun h => hx.not_gt h.1).trans
      (if_neg fun h => hy.not_gt h.2)).symm
  · rw [← h, one_mul]
    congr 2
    exact funext₂ fun γ b => ((if_neg fun h => hx.not_gt h.1).trans (if_pos ⟨hx, hy⟩)).symm
  · rw [← h]
    congr 3
    exact funext₂ fun γ b => (if_pos ⟨hx, hy⟩).symm
  · rw [← h, one_mul]
    congr 2
    exact funext₂ fun γ b => ((if_neg fun h => hy.not_gt h.2).trans
      (if_neg fun h => hx.not_gt h.1)).symm

/-- Without rigid reducible trajectories the count is zero. -/
theorem integralRigidReducible_eq_zero (h : rigidReducibleTrajectories isLocalFrameOn_torus
    (torusFrame 0) (cubePerturbation ν β) a b = ∅) : integralRigidReducible d a b = 0 := by
  simp [integralRigidReducible, signedCount, h]

/-- **The count of an edge** of the cube is a sign. -/
theorem isUnit_integralRigidReducible (h0 : HasRates ν β) (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 p)) :
    IsUnit (integralRigidReducible d a b) := by
  obtain ⟨ε, h⟩ := (isOriented d).exists_isRigidCount h0 hm hp hs rfl rfl ha hb
  rw [integralRigidReducible_eq d h0 (update_sq_eq_one hm k (by norm_num))
    (update_sq_eq_one hm k (by norm_num)) hp hs rfl rfl ha hb h, edgeFactor, edgeSign]
  refine .mul ?_ h.exists_parity.1
  split_ifs
  exacts [isUnit_one.neg.pow _, isUnit_one.neg, isUnit_one]

/-- **The two ways round a square** of the cube cancel, whatever the types of its corners. -/
theorem integralRigidReducible_square {l : Fin 3}
    {c' : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}
    (h0 : HasRates ν β) (hkl : k ≠ l) (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (update (update m l (-1)) k (-1)) 0 p))
    (hc : c.IsRepresentedBy _ _ _ (cubePoint (update (update m l (-1)) k 1) 0 p))
    (hc' : c'.IsRepresentedBy _ _ _ (cubePoint (update (update m l 1) k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (update (update m l 1) k 1) 0 p)) :
    integralRigidReducible d a c * integralRigidReducible d c b +
      integralRigidReducible d a c' * integralRigidReducible d c' b = 0 := by
  obtain ⟨σ₁, σ₂, σ₃, σ₄, ⟨h1, h2, h3, h4⟩, h⟩ :=
    (isOriented d).exists_isRigidCount_face h0 hkl hm hp hs rfl rfl rfl rfl ha hc hc' hb
  have u {x y : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (j) : update (update m l x) k y j ^ 2 = 1 :=
    update_sq_eq_one (update_sq_eq_one hm l hx) k hy j
  have hn : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have h' := one_pow (M := ℝ) 2
  rwa [integralRigidReducible_eq d h0 (u hn hn) (u hn h') hp hs rfl rfl ha hc h1,
    integralRigidReducible_eq d h0 (u hn h') (u h' h') hp hs rfl rfl hc hb h2,
    integralRigidReducible_eq d h0 (u hn hn) (u h' hn) hp hs rfl rfl ha hc' h3,
    integralRigidReducible_eq d h0 (u h' hn) (u h' h') hp hs rfl rfl hc' hb h4]

/-- **The square of the matrix of the counts is zero**, whatever the types of the classes. -/
theorem finsum_integralRigidReducible_mul (h0 : HasRates ν β)
    (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) :
    ∑ᶠ c, integralRigidReducible d a c * integralRigidReducible d c b = 0 :=
  finsum_mul_eq_zero h0 (fun _ _ => integralRigidReducible_eq_zero d)
    (integralRigidReducible_square d h0) a b

end FurtherTheory.TorusCube
