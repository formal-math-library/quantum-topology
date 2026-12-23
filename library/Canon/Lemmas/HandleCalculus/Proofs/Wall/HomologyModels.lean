/-
The intersection forms of the projective plane with its two orientations.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyForms
import Canon.Lemmas.Bordism.GluckCriterion.ClosedModels
import Canon.Lemmas.Kirby.ProjectivePlaneCycles

/-!
# The forms of the projective planes

The projective plane is simply connected with second homology `ℤ`; so with one orientation its
form is one square and with the other the negative of a square.

## Main results

* `HandleCalculus.Wall.hasDiagForm_projectivePlane`.
* `HandleCalculus.Wall.FormsIsometric.projectivePlaneSums`,
  `HandleCalculus.Wall.HasDiagForm.projectivePlaneSums`: sums with planes.
-/

open Set Function Topology Manifold AlgebraicTopology SingularHomology
open Kirby (ProjectivePlane)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- The plane less a point is homotopy equivalent to the two-sphere. -/
private def punctureEquiv :
    ContinuousMap.HomotopyEquiv ↥({ProjectivePlane.chartInv 2 0}ᶜ : Set ProjectivePlane) S2 where
  toFun := ProjectivePlane.sphereProj
  invFun := ProjectivePlane.infinityLine
  left_inv := ProjectivePlane.homotopic_infinityLine_sphereProj
  right_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id S2)).cast
    ProjectivePlane.sphereProj_infinityLine.symm rfl⟩

/-- The projective plane is simply connected. -/
theorem simplyConnectedSpace_projectivePlane : SimplyConnectedSpace ProjectivePlane := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hi := ProjectivePlane.isOpenEmbedding_chartInv 2
  have h₁ : IsSimplyConnected ({ProjectivePlane.chartInv 2 0}ᶜ : Set ProjectivePlane) :=
    punctureEquiv.simplyConnectedSpace
  have h₂ : IsSimplyConnected (range (ProjectivePlane.chartInv 2)) := by
    rw [← image_univ, hi.isEmbedding.isSimplyConnected_image]
    have : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin 4))) :=
      convex_univ.contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  refine SimplyConnectedSpace.of_isOpen_union isOpen_compl_singleton hi.isOpen_range
    (eq_univ_of_forall fun x =>
      (em (x = ProjectivePlane.chartInv 2 0)).symm.imp id fun e => ⟨0, e.symm⟩)
    h₁ h₂ ?_
  have e : ({ProjectivePlane.chartInv 2 0}ᶜ : Set ProjectivePlane) ∩
      range (ProjectivePlane.chartInv 2) = ProjectivePlane.chartInv 2 '' (univ \ {0}) := by
    rw [image_sdiff hi.injective, image_univ, image_singleton, inter_comm]
    rfl
  rw [e]
  exact (convex_univ.isSimplyConnected_diff_singleton
    (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (mem_univ _)).isPathConnected.image
    hi.continuous

/-- The model of the plane is simply connected. -/
theorem simplyConnectedSpace_projectivePlaneModel (o : Manifold.Orientation (𝓡 4) ProjectivePlane) :
    SimplyConnectedSpace (BordismB.projectivePlaneModel o).carrier :=
  have := simplyConnectedSpace_projectivePlane
  (BordismB.projectivePlaneModelDiffeo o).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The second homology of the model of the plane is `ℤ`. -/
theorem nonempty_homology_projectivePlaneModel (o : Manifold.Orientation (𝓡 4) ProjectivePlane) :
    Nonempty (H₂ (BordismB.projectivePlaneModel o).carrier ≃ₗ[ℤ] ℤ) := by
  obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv (M := Zc) (d := 2) two_ne_zero
  exact ⟨(((singularHomologyLinearEquivOfHomeomorph Zc 2
    (BordismB.projectivePlaneModelDiffeo o).toHomeomorph).trans
      (LinearEquiv.ofBijective (push₂ (inclCompl (ProjectivePlane.chartInv 2 0)))
        (bijective_push₂_compl (ProjectivePlane.isOpenEmbedding_chartInv 2))).symm).trans
      (singularHomologyLinearEquivOfHomotopyEquiv Zc 2 punctureEquiv)).trans
        (f.trans ULift.moduleEquiv)⟩

/-- **The forms of the projective planes**: with one orientation a square, with the other the
negative of a square. -/
theorem hasDiagForm_projectivePlane :
    ∃ o : Manifold.Orientation (𝓡 4) ProjectivePlane,
      (o = ProjectivePlane.orientation ∨ o = -ProjectivePlane.orientation) ∧
      HasDiagForm (BordismB.projectivePlaneModel o) 1 0 ∧
      HasDiagForm (BordismB.projectivePlaneModel (-o)) 0 1 := by
  have hone : ∀ o, HasDiagForm (BordismB.projectivePlaneModel o) 1 0 ∨
      HasDiagForm (BordismB.projectivePlaneModel o) 0 1 := by
    intro o
    have := simplyConnectedSpace_projectivePlaneModel o
    obtain ⟨ε⟩ := nonempty_homology_projectivePlaneModel o
    obtain ⟨Q, hQ, -⟩ := existsUnique_form (BordismB.projectivePlaneModel o).orientation
    have hb := form_bijective (Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      ULift.moduleEquiv) hQ
    set g := ε.symm 1
    have hx : ∀ x, x = ε x • g := fun x => ε.injective (by simp [g])
    obtain ⟨a, ha⟩ := hb.2 ε.toLinearMap
    have hQx : ∀ x y, Q x y = ε x * ε y * Q g g := fun x y => by
      have h₁ : Q x y = ε x * Q g y := by
        conv_lhs => rw [hx x]
        exact (congrArg (fun l : H₂ (BordismB.projectivePlaneModel o).carrier →ₗ[ℤ] ℤ => l y)
          (map_zsmul Q (ε x) g)).trans (smul_eq_mul _ _)
      have h₂ : Q g y = ε y * Q g g := by
        conv_lhs => rw [hx y]
        exact (map_zsmul (Q g) (ε y) g).trans (smul_eq_mul _ _)
      rw [h₁, h₂, mul_assoc]
    have hu : ε a * Q g g = 1 := by
      have h := (hQx a g).symm.trans (LinearMap.congr_fun ha g)
      simpa [g] using h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hu with ⟨-, h⟩ | ⟨-, h⟩
    · refine Or.inl ⟨Q, ((ε.toAddEquiv.trans (AddEquiv.piUnique fun _ : Fin 1 => ℤ).symm).trans
        AddEquiv.prodUnique.symm).toIntLinearEquiv, hQ, fun x y => ?_⟩
      rw [hQx, h]
      simp [dotProduct]
    · refine Or.inr ⟨Q, ((ε.toAddEquiv.trans (AddEquiv.piUnique fun _ : Fin 1 => ℤ).symm).trans
        AddEquiv.uniqueProd.symm).toIntLinearEquiv, hQ, fun x y => ?_⟩
      rw [hQx, h]
      simp [dotProduct]
  have hswap : ∀ {o : Manifold.Orientation (𝓡 4) ProjectivePlane} {p q : ℕ},
      HasDiagForm (BordismB.projectivePlaneModel o) p q →
        HasDiagForm (BordismB.projectivePlaneModel (-o)) q p := fun {o p q} h => by
    refine h.reverse ((BordismB.projectivePlaneModelDiffeo o).trans
      (BordismB.projectivePlaneModelDiffeo (-o)).symm) fun x => ?_
    have h₂ := (BordismB.preserves_projectivePlaneModelDiffeo (-o)).diffeomorph_symm
    have h₃ := Manifold.Orientation.preserves_neg_neg_iff.2 h₂
    rw [show -(-o) = o from Manifold.Orientation.neg_neg o] at h₃
    exact ((BordismB.preserves_projectivePlaneModelDiffeo o).diffeomorph_trans h₃) x
  rcases hone ProjectivePlane.orientation with h | h
  · exact ⟨_, Or.inl rfl, h, hswap h⟩
  · refine ⟨_, Or.inr rfl, hswap h, ?_⟩
    rw [Manifold.Orientation.neg_neg]
    exact h

variable {o : Manifold.Orientation (𝓡 4) ProjectivePlane} {p q r s : ℕ}

/-- A summand diffeomorphic to the plane has the form of the model. -/
theorem formsIsometric_of_projectivePlane {S : ClosedFour}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane) (hψ : S.orientation.Preserves o ψ) :
    FormsIsometric (BordismB.projectivePlaneModel o) S :=
  have := simplyConnectedSpace_projectivePlaneModel o
  FormsIsometric.of_diffeomorph ((BordismB.projectivePlaneModelDiffeo o).trans ψ.symm)
    ((BordismB.preserves_projectivePlaneModelDiffeo o).diffeomorph_trans hψ.diffeomorph_symm)

/-- The same numbers of planes keep forms isometric. -/
theorem FormsIsometric.projectivePlaneSums : ∀ {n : ℕ} {W W' V V' : ClosedFour},
    FormsIsometric W W' → BordismB.IsProjectivePlaneSums o n W V →
      BordismB.IsProjectivePlaneSums o n W' V' → [SimplyConnectedSpace W.carrier] →
      [SimplyConnectedSpace W'.carrier] → FormsIsometric V V'
  | 0, _, _, _, _, h, hV, hV', _, _ =>
    ((FormsIsometric.of_equiv hV).symm.trans h).trans (FormsIsometric.of_equiv hV')
  | _ + 1, _, _, _, _, h, ⟨_, hU, _, ψ, hψ, hs⟩, ⟨_, hU', _, ψ', hψ', hs'⟩, _, _ =>
    (FormsIsometric.projectivePlaneSums h hU hU').sum hs hs'
      ((formsIsometric_of_projectivePlane ψ hψ).symm.trans
        (formsIsometric_of_projectivePlane ψ' hψ'))

/-- Planes with a diagonal form add their squares. -/
theorem HasDiagForm.projectivePlaneSums
    (hP : HasDiagForm (BordismB.projectivePlaneModel o) r s) : ∀ {n : ℕ} {W V : ClosedFour},
    HasDiagForm W p q → BordismB.IsProjectivePlaneSums o n W V →
      [SimplyConnectedSpace W.carrier] → HasDiagForm V (p + n * r) (q + n * s)
  | 0, _, _, h, hV, _ => by simpa using h.congr (FormsIsometric.of_equiv hV)
  | _ + 1, _, _, h, ⟨_, hU, _, ψ, hψ, hs⟩, _ => by
    have := (HasDiagForm.projectivePlaneSums hP h hU).sum hs
      (hP.congr (formsIsometric_of_projectivePlane ψ hψ))
    simpa [add_mul, add_assoc] using this

end HandleCalculus.Wall
