/-
The rotation group is path connected, and so its singular simplicial group has an edge from the
unit to every vertex.
-/
import Canon.HigherCat.SingularGroup
import Canon.Lemmas.CobordismGeneral.GeneralLinear.OrthogonalRetraction
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Topology.RotationGroup

/-!
# The rotation group is connected

A rotation is joined to the unit among the matrices of positive determinant; the Gram–Schmidt
retraction carries such a path to a path of orthogonal matrices, along which the determinant,
being continuous with values `1` and `-1`, is constant.

* `FusionFieldTheory.joined_one_rotationGroup`: every rotation is joined to the unit.
* `FusionFieldTheory.exists_edge_from_one_rotationGroup`: the singular simplicial group of the
  rotation group has an edge from the unit to every vertex.
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat Matrix CobordismGeneral HigherBord

namespace FusionFieldTheory

/-- Every rotation is joined to the unit rotation by a path of rotations. -/
theorem joined_one_rotationGroup (n : ℕ) (g : rotationGroup n) : Joined 1 g := by
  have hdet : ∀ x : orthogonalGroup (Fin n) ℝ, x ∈ rotationGroup n ↔ x.1.det = 1 := fun x =>
    Iff.rfl
  have hg : g.1.1 ∈ DetPos (Fin n) := by
    change 0 < g.1.1.det
    rw [(hdet g.1).1 g.2]
    exact one_pos
  obtain ⟨γ, hγ⟩ := (joinedIn_detPos_one hg).symm
  let u : unitInterval → GL (Fin n) ℝ := fun t =>
    nonsingInvUnit (γ t) (isUnit_iff_ne_zero.2 (ne_of_gt (hγ t)))
  have hu : Continuous u := continuous_generalLinearGroup γ.continuous
  let r : unitInterval → orthogonalGroup (Fin n) ℝ := fun t => orthogonalRetraction n (u t)
  have hr : Continuous r := (orthogonalRetraction n).continuous.comp hu
  have hu₀ : u 0 = orthogonalToGLHom n (1 : orthogonalGroup (Fin n) ℝ) :=
    Units.ext γ.source
  have hu₁ : u 1 = orthogonalToGLHom n g.1 := Units.ext γ.target
  have hr₀ : r 0 = 1 := by
    change orthogonalRetraction n (u 0) = 1
    rw [hu₀, orthogonalRetraction_orthogonalToGLHom]
  have hr₁ : r 1 = g.1 := by
    change orthogonalRetraction n (u 1) = g.1
    rw [hu₁, orthogonalRetraction_orthogonalToGLHom]
  have hmem : ∀ t, r t ∈ rotationGroup n := fun t => by
    have hsq : ∀ s, (r s).1.det * (r s).1.det = 1 := fun s => by
      have h := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).1 (r s).2)
      rwa [det_mul, det_transpose, det_one] at h
    rcases mul_self_eq_one_iff.1 (hsq t) with h | h
    · exact (hdet _).2 h
    · exfalso
      have h₀ : (r 0).1.det = 1 := by rw [hr₀]; exact det_one
      have hc : Continuous fun s => (r s).1.det :=
        Continuous.matrix_det (continuous_subtype_val.comp hr)
      obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc
        (show (0 : ℝ) ∈ Set.Icc (r t).1.det (r 0).1.det by rw [h, h₀]; norm_num)
      have hs' := hsq s
      rw [show (r s).1.det = 0 from hs] at hs'
      norm_num at hs'
  exact ⟨{ toFun := fun t => ⟨r t, hmem t⟩
           continuous_toFun := hr.subtype_mk _
           source' := Subtype.ext hr₀
           target' := Subtype.ext hr₁ }⟩

/-- The singular simplicial group of the rotation group has an edge from the unit to every
vertex. -/
theorem exists_edge_from_one_rotationGroup (n : ℕ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup n)) _⦋0⦌) :
    ∃ e : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup n)) _⦋1⦌,
      SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup n)) 1 e =
          oneApp _ _ ∧
        SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup n)) 0 e =
          g := by
  obtain ⟨σ, h₀, h₁⟩ := (extSing.exists_edge_iff_joined 1
    (extSing.vertexEquiv _ g)).2 (joined_one_rotationGroup n _)
  refine ⟨σ, ?_, ?_⟩
  · rw [extSing_δ_one_edge, h₀]
    rfl
  · rw [extSing_δ_zero_edge, h₁]
    exact (extSing.vertexEquiv _).symm_apply_apply g

end FusionFieldTheory
