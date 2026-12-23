import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.WittenVolume.LieDictionary
import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Velocity
import Canon.SU2Rep.LieAlgebra

/-!
# Velocities of families of representations in `SU(2)`

`Canon.CharacterVariety.IsSUTwoMatrix` says that a matrix lies in the Lie algebra `SU2Rep.su2`.

`Canon.CharacterVariety.velocityAt` is the derivative of a family of representations in the matrix
group `SU(2)`, moved back to the identity by multiplication from the right. `Goldman.velocity` is
the same construction for a curve of representations in an abstract Lie group. For a Lie group
isomorphic to `SU(2)` the differential of the isomorphism carries the second to the first.

## Main results

* `isSUTwoMatrix_iff`: the matrices of the Lie algebra `su(2)`.
* `lieAlgebraEquiv`: the isomorphism of Lie algebras given by an isomorphism of a Lie group with
  `SU(2)`.
* `velocityAt_eq_velocity`: the two velocities agree.
-/

open Matrix LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Published3.Links.SpecialUnitary

/-- The traceless skew-Hermitian matrices of the two versions are the same. -/
theorem isSUTwoMatrix_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Canon.CharacterVariety.IsSUTwoMatrix X ↔ X ∈ SU2Rep.su2 :=
  Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The elements of a group isomorphic to `SU(2)`, as matrices. -/
def matrixHom (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ) : G →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)).comp
    (ψ : G →* specialUnitaryGroup (Fin 2) ℂ)

/-- The matrix of a group element depends continuously on it. -/
private theorem continuous_matrixHom (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ) :
    Continuous (matrixHom ψ) :=
  continuous_subtype_val.comp ψ.continuous

/-- Distinct group elements have distinct matrices. -/
private theorem matrixHom_injective (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ) :
    Function.Injective (matrixHom ψ) :=
  Subtype.val_injective.comp ψ.injective

/-- A group isomorphic to `SU(2)` is compact and Hausdorff. -/
private theorem compactSpace_and_t2Space (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ) :
    CompactSpace G ∧ T2Space G :=
  have : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) :=
    isCompact_iff_compactSpace.1 Gauge.isCompact_specialUnitaryGroup
  ⟨ψ.symm.toHomeomorph.compactSpace, ψ.symm.toHomeomorph.t2Space⟩

variable [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The differential at the identity of an isomorphism of a Lie group with `SU(2)` is injective and
has the range `su(2)`. -/
private theorem repDeriv_matrixHom (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ) :
    Function.Injective (repDeriv (E := E) (matrixHom ψ)) ∧
      Set.range (repDeriv (E := E) (matrixHom ψ)) = SU2Rep.su2 := by
  obtain ⟨_, _⟩ := compactSpace_and_t2Space ψ
  have hc := continuous_matrixHom ψ
  have hi := matrixHom_injective ψ
  have hr : MonoidHom.mrange (matrixHom ψ) = specialUnitaryGroup (Fin 2) ℂ := by
    ext X
    refine ⟨?_, fun hX => ⟨ψ.symm ⟨X, hX⟩, congrArg Subtype.val (ψ.apply_symm_apply ⟨X, hX⟩)⟩⟩
    rintro ⟨g, rfl⟩
    exact (ψ g).2
  refine ⟨repDeriv_injective hc hi, (range_repDeriv hc hi).trans ?_⟩
  rw [hr, Gauge.lieAlgebra_specialUnitaryGroup_two]

/-- An isomorphism of a Lie group `G` with `SU(2)` identifies the Lie algebra of `G` with `su(2)`,
by its differential at the identity. -/
def lieAlgebraEquiv (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ) :
    GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ[ℝ] SU2Rep.su2 :=
  LinearEquiv.ofBijective
    ((repDeriv (E := E) (matrixHom ψ)).toLinearMap.codRestrict SU2Rep.su2 fun X =>
      (repDeriv_matrixHom ψ).2.le (Set.mem_range_self X))
    ⟨fun _ _ h => (repDeriv_matrixHom ψ).1 (congrArg Subtype.val h), fun X =>
      let ⟨Y, hY⟩ := (repDeriv_matrixHom (E := E) ψ).2.ge X.2
      ⟨Y, Subtype.ext hY⟩⟩

variable {π : Type*} [Group π] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Let `φ` be a family of representations in `SU(2)`, smooth at the parameter `v`, and let `G` be a
Lie group isomorphic to `SU(2)`. The velocity of `φ` at `v` in the direction `e` is the velocity of
the curve `t ↦ φ (v + t e)`, read in `G`. -/
theorem velocityAt_eq_velocity (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ)
    {φ : V → π →* specialUnitaryGroup (Fin 2) ℂ} {v : V} {x : π}
    (hφ : ContDiffAt ℝ ∞ (fun s => (φ s x : Matrix (Fin 2) (Fin 2) ℂ)) v) (e : V) :
    Canon.CharacterVariety.velocityAt φ v e x =
      lieAlgebraEquiv ψ (Goldman.velocity 𝓘(ℝ, E)
        (fun t : ℝ => (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (φ (v + t • e))) x) := by
  obtain ⟨_, _⟩ := compactSpace_and_t2Space ψ
  let y : V → G := fun s => ψ.symm (φ s x)
  have hy (s : V) : matrixHom ψ (y s) = φ s x := congrArg Subtype.val (ψ.apply_symm_apply _)
  have hy' : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ y v := by
    refine WittenVolume.contMDiffAt_of_contDiffAt_repComp (continuous_matrixHom ψ)
      (matrixHom_injective ψ) ?_
    simpa only [hy] using hφ
  have hd := hasFDerivAt_rep_comp_right (continuous_matrixHom ψ) hy'
  simp only [hy] at hd
  have hline : HasFDerivAt (fun t : ℝ => v + t • e) (ContinuousLinearMap.toSpanSingleton ℝ e) 0 :=
    ((ContinuousLinearMap.toSpanSingleton ℝ e).hasFDerivAt).const_add v
  have hv : v + (0 : ℝ) • e = v := by rw [zero_smul, add_zero]
  have hy0 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ y (v + (0 : ℝ) • e) := by rwa [hv]
  have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => y (v + t • e)) 0 :=
    ContMDiffAt.comp (g := y) (f := fun t : ℝ => v + t • e) 0 hy0
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => v + t • e).contMDiff.contMDiffAt
  have hlog := DFunLike.congr_fun (rightLogDeriv_comp 𝓘(ℝ, E) (f := fun t : ℝ => v + t • e) (q := 0)
    hy0 hline.differentiableAt) 1
  rw [hline.fderiv, hv] at hlog
  have hu : (φ v x : Matrix (Fin 2) (Fin 2) ℂ) * star (φ v x : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (φ v x).2).1
  have hvel : Goldman.velocity 𝓘(ℝ, E)
      (fun t : ℝ => (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (φ (v + t • e))) x =
        rightLogDeriv 𝓘(ℝ, E) y v ((1 : ℝ) • e) :=
    (Goldman.velocity_eq_rightLogDeriv x hcurve).trans hlog
  rw [hvel, one_smul, Canon.CharacterVariety.velocityAt]
  refine (congrArg (· * _) (DFunLike.congr_fun hd.fderiv e)).trans ?_
  exact (mul_assoc _ _ _).trans ((congrArg _ hu).trans (mul_one _))

end Published3.Links.SpecialUnitary
