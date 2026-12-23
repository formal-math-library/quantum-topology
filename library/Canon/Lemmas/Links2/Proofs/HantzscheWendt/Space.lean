import Canon.Lemmas.Manifold.HantzscheWendt
import Canon.Published2.HantzscheWendt.Orientation

/-!
# The Hantzsche–Wendt manifold

The proofs have a version of the Hantzsche–Wendt manifold of their own: another formula for the
action of `ℤ/2 × ℤ/2` on the torus, and charts that are local sections of the projection from `ℝ³`.
The actions, the screw motions of `ℝ³` and their linear parts are the official ones, and so are, up
to a diffeomorphism, the manifold, the projection from `ℝ³` and the orientation.

## Main results

* `Published2.Links.HantzscheWendt.kleinAction_eq`: the actions on the torus.
* `Published2.Links.HantzscheWendt.screw_eq`: the screw motions.
* `Published2.Links.HantzscheWendt.isDeckLinear_iff`: their linear parts.
* `Published2.Links.HantzscheWendt.spaceDiffeomorph`,
  `Published2.Links.HantzscheWendt.spaceDiffeomorph_proj`: the manifolds and the projections.
* `Published2.Links.HantzscheWendt.preserves_spaceDiffeomorph`: the orientations.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HantzscheWendt

open Published2.HantzscheWendt

/-- The motions of the circle in the two formulas for the action. -/
theorem circleMotion_eq (s r : ZMod 2) (x : UnitAddCircle) :
    FlatTorus.circleMotion s r x = (-1 : ℤˣ) ^ s • x + ZMod.toAddCircle r := by
  have h : ZMod.toAddCircle (1 : ZMod 2) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, ZMod.val_one]
    norm_num
  have h2 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  rcases h2 s with rfl | rfl <;> rcases h2 r with rfl | rfl <;> simp [FlatTorus.circleMotion, h]

/-- **The actions on the torus agree**: `ℤ/2 × ℤ/2` acts on the three-torus in the proofs as it does
officially. -/
theorem kleinAction_eq : FlatTorus.kleinAction = torusAction :=
  AddAction.ext (funext₂ fun g q => funext fun i => by
    fin_cases i <;> exact circleMotion_eq _ _ _)

/-- The element of `ℤ/2 × ℤ/2` that belongs to the screw motion `screw i`. -/
def element : Fin 3 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 1)]

/-- An element of `ℤ/2 × ℤ/2` is zero or belongs to a screw motion. -/
theorem eq_zero_or_exists_element (g : ZMod 2 × ZMod 2) : g = 0 ∨ ∃ i, g = element i := by
  revert g
  decide

/-- The linear parts of the screw motions are the half-turns about the coordinate axes. -/
theorem rot_element (i : Fin 3) : Manifold.HantzscheWendt.rot (element i) =
    (ℝ ∙ EuclideanSpace.single i (1 : ℝ)).reflection := by
  have h1 : (1 : ZMod 2) + 1 = 0 := rfl
  ext x j
  rw [Manifold.HantzscheWendt.rot_apply, halfTurn_apply]
  fin_cases i <;> fin_cases j <;> simp [element, FlatTorus.kleinSign, h1]

/-- **The screw motions agree**: those of the proofs are the identity, for zero, and the three
official ones. -/
theorem screw_eq : Manifold.HantzscheWendt.screw 0 = id ∧
    ∀ i, Manifold.HantzscheWendt.screw (element i) = screw i := by
  have h1 : (1 : ZMod 2) + 1 = 0 := rfl
  refine ⟨funext fun x => ?_, fun i => funext fun x => ?_⟩
  · ext j
    rw [Manifold.HantzscheWendt.screw_apply]
    fin_cases j <;> simp [FlatTorus.kleinSign, FlatTorus.kleinShift]
  · ext j
    rw [Manifold.HantzscheWendt.screw_apply, screw_apply]
    fin_cases i <;> fin_cases j <;>
      simp [element, FlatTorus.kleinSign, FlatTorus.kleinShift, h1]

/-- **The holonomy groups agree**: the linear parts of the symmetries of the projection in the
proofs are the elements of the official holonomy group. -/
theorem isDeckLinear_iff {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} :
    Manifold.HantzscheWendt.IsDeckLinear L ↔ ∃ A ∈ holonomy, L = A.toContinuousLinearEquiv := by
  have h0 : Manifold.HantzscheWendt.rot 0 = 1 := by
    ext x j
    rw [Manifold.HantzscheWendt.rot_apply]
    fin_cases j <;> simp [FlatTorus.kleinSign]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨_, ?_, rfl⟩
    obtain rfl | ⟨i, rfl⟩ := eq_zero_or_exists_element g
    · exact h0 ▸ one_mem _
    · exact rot_element i ▸ ⟨screw i, Subgroup.subset_closure (.inl ⟨i, rfl⟩), rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    obtain ⟨n, rfl | ⟨i, rfl⟩⟩ := exists_eq_constVAdd hA
    · exact ⟨0, by rw [h0]; rfl⟩
    · exact ⟨element i, by rw [rot_element]; rfl⟩

/-- **The manifolds agree**: the Hantzsche–Wendt manifold of the proofs is diffeomorphic to the
official one. -/
def spaceDiffeomorph : Manifold.HantzscheWendt ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space where
  toEquiv := Quotient.congrRight fun a b => by rw [kleinAction_eq]
  contMDiff_toFun := ((Manifold.HantzscheWendt.isLocalDiffeomorph_proj ∞).contMDiff_comp_iff
    Manifold.HantzscheWendt.proj_surjective).1 (isLocalDiffeomorph_proj ∞).contMDiff
  contMDiff_invFun := ((isLocalDiffeomorph_proj ∞).contMDiff_comp_iff proj_surjective).1
    (Manifold.HantzscheWendt.isLocalDiffeomorph_proj ∞).contMDiff

/-- **The projections from `ℝ³` agree** under the diffeomorphism of the manifolds. -/
theorem spaceDiffeomorph_proj (x : EuclideanSpace ℝ (Fin 3)) :
    spaceDiffeomorph (Manifold.HantzscheWendt.proj x) = proj x :=
  rfl

/-- **The orientations agree**: the diffeomorphism of the manifolds preserves them. -/
theorem preserves_spaceDiffeomorph :
    Manifold.HantzscheWendt.orientation.Preserves orientation spaceDiffeomorph := by
  intro Q
  obtain ⟨x, rfl⟩ := Manifold.HantzscheWendt.proj_surjective Q
  obtain ⟨g, hg⟩ := Manifold.HantzscheWendt.isDeckLinear_mfderiv_proj x
  have h : (Orientation.euclidean 3).PreservesAt Manifold.HantzscheWendt.orientation
      Manifold.HantzscheWendt.proj x :=
    Orientation.preservesAt_of_det_mfderiv_pos rfl rfl hg
      (one_pos.trans_eq (Manifold.HantzscheWendt.det_rot g).symm)
  exact h.of_comp_right (existsUnique_orientation.choose_spec.1 x)
    (spaceDiffeomorph.mdifferentiable (by simp) _)
    ((Manifold.HantzscheWendt.isLocalDiffeomorph_proj 1).mdifferentiable one_ne_zero x)

end Published2.Links.HantzscheWendt
