/-
Twisting a circle tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Classify

/-!
# The twist of a circle tube

A circle tube composed with the turn is again a circle tube, and twisting twice gives the tube
back up to an isotopy which fixes the core, the turn being conjugate to its inverse.

## Main results

* `HandleCalculus.Wall.IsCircleTube.twist`: the twisted tube.
* `HandleCalculus.Wall.IsCircleTube.exists_isotopy_twist_twist`: twisting twice.
-/

open Set Function Filter Topology Metric Matrix Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

attribute [local instance] finrank_real_complex_fact'

/-- The turn through no angle is the identity. -/
theorem axialTwist_one : axialTwist 1 = ContinuousLinearMap.id ℝ _ := by
  rw [axialTwist, Circle.coe_one, planeRotation_one, map_one]
  rfl

/-- The turns over two points compose to the turn over the product. -/
theorem axialTwist_axialTwist (z w : Circle) (x : EuclideanSpace ℝ (Fin 3)) :
    axialTwist z (axialTwist w x) = axialTwist (z * w) x := by
  simp only [axialTwist, Circle.coe_mul, ← planeRotation_mul (by decide : (0 : Fin 3) ≠ 1)]
  rw [map_mul]
  rfl

/-- The model of a twist. -/
def twistModel (p : CircleModel) : CircleModel :=
  (axialTwist p.2 p.1, p.2)

/-- The model of a twist is smooth. -/
theorem contMDiff_twistModel :
    ContMDiff ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ twistModel :=
  ((contMDiff_axialTwist.comp contMDiff_snd).clm_apply contMDiff_fst).prodMk contMDiff_snd

/-- The twist of the model is a diffeomorphism. -/
def twistDiffeo : Diffeomorph ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) CircleModel CircleModel ∞ where
  toFun := twistModel
  invFun p := (axialTwist p.2⁻¹ p.1, p.2)
  left_inv p := Prod.ext (by
    show axialTwist p.2⁻¹ (axialTwist p.2 p.1) = p.1
    rw [axialTwist_axialTwist, inv_mul_cancel, axialTwist_one]
    rfl) rfl
  right_inv p := Prod.ext (by
    show axialTwist p.2 (axialTwist p.2⁻¹ p.1) = p.1
    rw [axialTwist_axialTwist, mul_inv_cancel, axialTwist_one]
    rfl) rfl
  contMDiff_toFun := contMDiff_twistModel
  contMDiff_invFun :=
    ((contMDiff_axialTwist.comp contMDiff_snd.inv).clm_apply contMDiff_fst).prodMk contMDiff_snd

/-- The twist of the model preserves the orientation. -/
theorem preserves_twistModel :
    ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) twistModel := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  refine Manifold.Orientation.preserves_of_connected
    (x₀ := ((0 : EuclideanSpace ℝ (Fin 3)), (1 : Circle))) twistDiffeo.isLocalDiffeomorph ?_
  have hd : ∀ v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1),
      mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) twistModel
          (((0 : EuclideanSpace ℝ (Fin 3)), (1 : Circle)) : CircleModel) v =
        mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) id
          (((0 : EuclideanSpace ℝ (Fin 3)), (1 : Circle)) : CircleModel) v := fun v => by
    refine (mfderiv_prod_eq_add_apply
      (contMDiff_twistModel.mdifferentiableAt (by simp))).trans
      (Eq.trans ?_ (mfderiv_prod_eq_add_apply mdifferentiableAt_id).symm)
    have h1 : (fun a : EuclideanSpace ℝ (Fin 3) => twistModel (a, 1)) =
        fun a => id ((a, 1) : CircleModel) :=
      funext fun a => Prod.ext (by simp [twistModel, axialTwist_one]) rfl
    have h2 : (fun θ : Circle => twistModel (0, θ)) =
        fun θ => id (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel) :=
      funext fun θ => Prod.ext (by simp [twistModel]) rfl
    rw [h1, h2]
    rfl
  obtain ⟨B, hB, hBo⟩ := ((Manifold.Orientation.euclidean 3).prod
    Surface.circleOrientation).preservesAt_id (((0 : EuclideanSpace ℝ (Fin 3)), (1 : Circle)))
  refine ⟨B, fun v => (hB v).trans (hd v).symm, hBo.trans ?_⟩
  rw [show twistModel ((0 : EuclideanSpace ℝ (Fin 3)), (1 : Circle)) =
    ((0 : EuclideanSpace ℝ (Fin 3)), (1 : Circle)) from Prod.ext (by simp [twistModel]) rfl]
  rfl

variable {Z : ClosedFour} {T : CircleModel → Z.carrier}

/-- **The twisted tube** is a circle tube. -/
theorem IsCircleTube.twist (hT : IsCircleTube Z T) : IsCircleTube Z (linearTube T axialTwist) :=
  ⟨fun p => IsLocalDiffeomorphAt.comp (g := T) (f := twistDiffeo) _ _
      (twistDiffeo.isLocalDiffeomorph p) (hT.isLocalDiffeomorph _),
    hT.injective.comp twistDiffeo.injective, fun p =>
      Manifold.Orientation.PreservesAt.comp (f := twistModel) (hT.preserves _)
        (preserves_twistModel p) (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        (contMDiff_twistModel.mdifferentiableAt (by simp))⟩

/-- The twist keeps the core. -/
theorem circleCore_twist (T : CircleModel → Z.carrier) :
    circleCore (linearTube T axialTwist) = circleCore T :=
  image_congr fun p (hp : p.1 = 0) => congrArg T (Prod.ext (by simp [hp]) rfl)

/-- The square of the turn is contractible among the loops of matrices of positive determinant:
it is conjugate along a path to the product with its inverse. -/
theorem homotopic_rotationLoop_sq :
    (rotationLoop (0 : Fin 3) 1 (by decide) * rotationLoop (0 : Fin 3) 1 (by decide)).Homotopic
      (ContinuousMap.const Circle (1 : ↥(DetPos (Fin 3)))) := by
  have : PathConnectedSpace ↥(DetPos (Fin 3)) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  set g : Matrix (Fin 3) (Fin 3) ℝ := planeRotation 1 2 (-1) with hg
  have hgmem : g ∈ DetPos (Fin 3) := by
    have h := det_planeRotation_pos (show (1 : Fin 3) ≠ 2 by decide)
      (⟨-1, by simp [Submonoid.unitSphere]⟩ : Circle)
    exact h
  have hconj : ∀ z : Circle, g * planeRotation 0 1 (z : ℂ) =
      planeRotation 0 1 ((z⁻¹ : Circle) : ℂ) * g := fun z => by
    ext a b
    rw [Circle.coe_inv_eq_conj]
    fin_cases a <;> fin_cases b <;>
      simp [hg, Matrix.mul_apply, Fin.sum_univ_three, planeRotation_apply]
  obtain ⟨η⟩ := PathConnectedSpace.joined (1 : ↥(DetPos (Fin 3))) ⟨g, hgmem⟩
  have hi : Continuous fun A : ↥(DetPos (Fin 3)) => A.1⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((continuous_subtype_val.matrix_det).inv₀ fun A => ne_of_gt A.2).smul
      continuous_subtype_val.matrix_adjugate
  have hinv : ∀ A : ↥(DetPos (Fin 3)), A.1⁻¹ ∈ DetPos (Fin 3) := fun A => by
    show 0 < (A.1⁻¹).det
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 A.2
  let R := rotationLoop (0 : Fin 3) 1 (by decide)
  let inv : C(↥(DetPos (Fin 3)), ↥(DetPos (Fin 3))) :=
    ⟨fun A => ⟨A.1⁻¹, hinv A⟩, hi.subtype_mk hinv⟩
  refine ⟨⟨⟨fun x => η x.1 * R x.2 * inv (η x.1) * R x.2, by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩
  · refine Subtype.ext ?_
    show (η 0).1 * _ * (η 0).1⁻¹ * _ = _
    rw [η.source, DetPos.coe_one, inv_one, Matrix.mul_one, Matrix.one_mul]
    rfl
  · refine Subtype.ext ?_
    show (η 1).1 * planeRotation 0 1 (z : ℂ) * (η 1).1⁻¹ * planeRotation 0 1 (z : ℂ) = 1
    rw [η.target]
    show g * planeRotation 0 1 (z : ℂ) * g⁻¹ * _ = 1
    rw [hconj, Matrix.mul_assoc _ g, Matrix.mul_nonsing_inv _ (ne_of_gt hgmem).isUnit,
      Matrix.mul_one, planeRotation_mul (by decide), ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one, planeRotation_one]

/-- **Twisting twice** gives the tube back near the core, up to an ambient isotopy which fixes the
core. -/
theorem IsCircleTube.exists_isotopy_twist_twist (hT : IsCircleTube Z T) {U : Set Z.carrier}
    (hU : IsOpen U) (hTU : circleCore T ⊆ U) :
    ∃ (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsAmbientIsotopy Z U Φ ∧
      (∀ t θ, Φ t (T (0, θ)) = T (0, θ)) ∧ 0 < ε ∧
      ∀ p : CircleModel, ‖p.1‖ ≤ ε →
        Φ 1 (linearTube (linearTube T axialTwist) axialTwist p) = T p := by
  let L := rotationLoop (0 : Fin 3) 1 (by decide)
  have hid : IsAmbientIsotopy Z U fun _ => Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞ :=
    ⟨contMDiff_snd, fun _ => rfl, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
  obtain ⟨Φ, δ, hΦ, hfix, hδ, hend⟩ := hT.exists_isotopy_of_homotopic
    (T' := linearTube (linearTube T axialTwist) axialTwist) hU hTU hid (fun _ _ => rfl) one_pos
    (g₀ := fun θ => (axialTwist θ).comp (axialTwist θ))
    (g₁ := fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    (contMDiff_axialTwist.clm_comp contMDiff_axialTwist) contMDiff_const
    (L₀ := L * L) (L₁ := ContinuousMap.const Circle 1)
    (fun θ => by
      show _ = toEuclideanCLM (𝕜 := ℝ) ((L θ).1 * (L θ).1)
      rw [map_mul]
      rfl)
    (fun θ => by
      rw [ContinuousMap.const_apply, DetPos.coe_one, map_one]
      rfl) homotopic_rotationLoop_sq fun p _ => rfl
  exact ⟨Φ, δ, hΦ, hfix, hδ, fun p hp => (hend p hp).trans rfl⟩

end HandleCalculus.Wall
