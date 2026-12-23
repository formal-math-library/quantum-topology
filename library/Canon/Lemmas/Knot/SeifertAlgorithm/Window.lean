/-
The windows of a Seifert picture as diffeomorphisms of `ℝ³`.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Picture
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Diagram.PlaneIsotopyLink

/-!
# The windows of a Seifert picture

The window of a crossing, extended to `ℝ³` by the identity on heights, is an affine
diffeomorphism of `ℝ³`.

## Main statements

* `Knot.SeifertAlgorithm.SeifertPicture.exists_diffeomorph_win3`: the diffeomorphism.
* `Knot.SeifertAlgorithm.SeifertPicture.win_injective`: windows are injective.
-/

open Set
open scoped ContDiff Manifold

namespace Knot.SeifertAlgorithm

/-- The point at a smoothly varying height over a smoothly moving point of the plane moves
smoothly. -/
theorem contDiff_lift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E2}
    {g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => lift (f x) (g x) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_euclidean.1 hf 0
  · exact contDiff_euclidean.1 hf 1
  · exact hg

namespace SeifertPicture

variable {ι κ : Type*} (S : SeifertPicture ι κ)

/-- The inverse of the window of the crossing `c`: the coordinates of a point of the plane in
the window. -/
def winSymm (c : κ) (p : E2) : E2 := (S.frame c).symm (p - S.center c)

/-- The window of a crossing carries the coordinates of a point to that point. -/
theorem win_winSymm (c : κ) (p : E2) : S.win c (S.winSymm c p) = p := by
  unfold win winSymm
  rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

/-- The coordinates of the image of a point under the window of a crossing. -/
theorem winSymm_win (c : κ) (p : E2) : S.winSymm c (S.win c p) = p := by
  unfold win winSymm
  rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]

/-- A point lies in the image of a set under the window of a crossing if and only if its
coordinates in the window lie in that set. -/
theorem mem_image_win_iff (c : κ) (T : Set E2) (p : E2) :
    p ∈ S.win c '' T ↔ S.winSymm c p ∈ T := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [winSymm_win]
  · exact fun h => ⟨_, h, S.win_winSymm c p⟩

/-- The coordinates of a point in the window of a crossing depend smoothly on the point. -/
theorem contDiff_winSymm (c : κ) : ContDiff ℝ ∞ (S.winSymm c) :=
  (S.frame c).symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The window of a crossing is injective. -/
theorem win_injective (c : κ) : Function.Injective (S.win c) := fun _ _ h =>
  (S.frame c).injective (add_left_cancel h)

/-- The height of a point is not changed by a window. -/
theorem win3_apply_two (c : κ) (q : E3) : S.win3 c q 2 = q 2 := rfl

/-- The projection of the image of a point under a window. -/
theorem vertProj_win3 (c : κ) (q : E3) :
    Diagram.vertProj (S.win3 c q) = S.win c (Diagram.vertProj q) := by
  ext i
  fin_cases i <;> rfl

/-- The window of a crossing, extended to `ℝ³`, carries the point at height `z` over `p` to the
point at height `z` over the image of `p`. -/
theorem win3_lift (c : κ) (p : E2) (z : ℝ) : S.win3 c (lift p z) = lift (S.win c p) z := by
  unfold win3
  rw [vertProj_lift]
  rfl

/-- The window of a crossing, extended to `ℝ³` by the identity on heights, is a
diffeomorphism. -/
theorem exists_diffeomorph_win3 (c : κ) :
    ∃ ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3, ∀ q, ψ q = S.win3 c q := by
  refine ⟨{
    toFun := S.win3 c
    invFun := fun q => lift (S.winSymm c (Diagram.vertProj q)) (q 2)
    left_inv := fun q => by
      show lift (S.winSymm c (Diagram.vertProj (lift (S.win c (Diagram.vertProj q)) (q 2))))
        (q 2) = q
      rw [vertProj_lift, winSymm_win, lift_vertProj]
    right_inv := fun q => by
      show lift (S.win c (Diagram.vertProj (lift (S.winSymm c (Diagram.vertProj q)) (q 2))))
        (q 2) = q
      rw [vertProj_lift, win_winSymm, lift_vertProj]
    contMDiff_toFun := by
      rw [contMDiff_iff_contDiff]
      exact contDiff_lift
        (contDiff_const.add ((S.frame c).contDiff.comp Diagram.contDiff_vertProj))
        (contDiff_euclidean.1 contDiff_id 2)
    contMDiff_invFun := by
      rw [contMDiff_iff_contDiff]
      exact contDiff_lift ((S.contDiff_winSymm c).comp Diagram.contDiff_vertProj)
        (contDiff_euclidean.1 contDiff_id 2) }, fun q => rfl⟩

/-- A point lies in the image of a set under the extended window of a crossing if and only if
the point at the same height over its coordinates in the window lies in that set. -/
theorem mem_image_win3_iff (c : κ) (T : Set E3) (q : E3) :
    q ∈ S.win3 c '' T ↔ lift (S.winSymm c (Diagram.vertProj q)) (q 2) ∈ T := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [vertProj_win3, winSymm_win, win3_apply_two, lift_vertProj]
  · refine fun h => ⟨_, h, ?_⟩
    rw [win3_lift, win_winSymm, lift_vertProj]

end SeifertPicture

end Knot.SeifertAlgorithm
