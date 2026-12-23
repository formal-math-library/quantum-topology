/-
Maps to a compact Lie group, read in a faithful representation.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Canon.Lemmas.Goldman.LieGroup.LieAlgebraLink
import Canon.Lemmas.Lie.RepresentationImmersion
import Canon.Lemmas.Manifold.FamilyIsotopy

/-!
# Maps to a compact Lie group, read in a faithful representation

## Main results

* `LieGroup.mfderiv_rep_comp`: the differential of a map to the group, read in a representation.
* `LieGroup.repDeriv_adjoint`: the adjoint action is conjugation.
* `LieGroup.contMDiffAt_of_rep_comp`: a map is smooth where it is smooth in a faithful
  representation.
-/

open Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] {f : N → G} {x : N}

/-- The differential of a representation at the unit. -/
theorem hasMFDerivAt_repDeriv_one (hφ : Continuous φ) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, A) φ 1 (repDeriv (E := E) φ : E →L[ℝ] A) :=
  ⟨hφ.continuousAt, (hasFDerivAt_rep_param hφ).hasFDerivWithinAt⟩

/-- The differential of a map to the group, read in a representation. -/
theorem mfderiv_rep_comp (hφ : Continuous φ) (hf : MDifferentiableAt J 𝓘(ℝ, E) f x)
    (v : TangentSpace J x) :
    mfderiv J 𝓘(ℝ, A) (fun y => φ (f y)) x v =
      φ (f x) * repDeriv (E := E) φ (mfderiv J 𝓘(ℝ, E) (fun y => (f x)⁻¹ * f y) x v) := by
  have hc : MDifferentiableAt J 𝓘(ℝ, E) (fun y => (f x)⁻¹ * f y) x :=
    ((contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := (f x)⁻¹)).mdifferentiableAt (by simp)).comp x
      hf
  have h1 := mfderiv_comp_apply_of_eq (g := φ) (f := fun y => (f x)⁻¹ * f y) x
    ((contMDiff_rep (E := E) hφ).mdifferentiableAt (by simp)) hc (inv_mul_cancel (f x)) v
  rw [(hasMFDerivAt_repDeriv_one (E := E) hφ).mfderiv] at h1
  have h2 := mfderiv_comp_apply_of_eq (g := ContinuousLinearMap.mul ℝ A (φ (f x)))
    (f := φ ∘ fun y => (f x)⁻¹ * f y) x (ContinuousLinearMap.mdifferentiableAt _)
    (((contMDiff_rep (E := E) hφ).mdifferentiableAt (by simp)).comp x hc) rfl v
  rw [ContinuousLinearMap.mfderiv_eq, h1] at h2
  have e : (fun y => φ (f y)) =
      ContinuousLinearMap.mul ℝ A (φ (f x)) ∘ φ ∘ fun y => (f x)⁻¹ * f y := by
    funext y
    simp [← map_mul]
  rw [e]
  exact h2

/-- The adjoint action is conjugation. -/
theorem repDeriv_adjoint (hφ : Continuous φ) (g : G) (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    repDeriv (E := E) φ (adjoint 𝓘(ℝ, E) G g X) = φ g * repDeriv (E := E) φ X * φ g⁻¹ :=
  (congrArg (fun L : E →L[ℝ] E => repDeriv (E := E) φ (L X))
    (ChartCalculus.mfderiv_conj_eq_chartAd 𝓘(ℝ, E) g)).trans
    (repDeriv_chartAd (E := E) hφ g X)

/-- A map to the group is smooth where it is smooth in a faithful representation. -/
theorem contMDiffAt_of_rep_comp (hφ : Continuous φ) (hinj : Injective φ)
    (hf : ContMDiffAt J 𝓘(ℝ, A) ∞ (fun y => φ (f y)) x) : ContMDiffAt J 𝓘(ℝ, E) ∞ f x := by
  have hc : ContinuousAt f x :=
    (hφ.isClosedEmbedding hinj).isInducing.continuousAt_iff.2 hf.continuousAt
  let χ := extChartAt 𝓘(ℝ, E) (f x)
  have hχ : ContDiffOn ℝ ∞ (φ ∘ χ.symm) χ.target :=
    ((contMDiff_rep hφ).comp_contMDiffOn (contMDiffOn_extChartAt_symm (f x))).contDiffOn
  have hχx : χ.symm (χ (f x)) = f x := extChartAt_to_inv (f x)
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (f x)
  have hd : Injective (fderiv ℝ (φ ∘ χ.symm) (χ (f x))) := by
    have h1 := injective_mfderiv_rep (E := E) hφ hinj (f x)
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) φ (f x) = fderiv ℝ (φ ∘ χ.symm) (χ (f x)) := by
      have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, A) φ (f x) :=
        (contMDiff_rep hφ).mdifferentiableAt (by simp)
      rw [h3.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      rfl
    rw [← h2]
    exact h1
  obtain ⟨h, V, hV, hxV, hh, hhg⟩ := Manifold.exists_contDiffOn_leftInverse_near ho
    (mem_extChartAt_target (f x)) hχ hd
  rw [comp_apply, hχx] at hxV
  have h3 : h (φ (f x)) = χ (f x) := by
    have := hhg.self_of_nhds
    rwa [comp_apply, hχx] at this
  have h4 : f =ᶠ[𝓝 x] χ.symm ∘ h ∘ fun y => φ (f y) := by
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f x)),
      hc.eventually ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) (f x)).eventually hhg)] with y hy hy'
    rw [comp_apply, show χ.symm (extChartAt 𝓘(ℝ, E) (f x) (f y)) = f y from χ.left_inv hy] at hy'
    show f y = χ.symm (h (φ (f y)))
    rw [hy']
    exact (χ.left_inv hy).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h4
  have h5 : ContMDiffAt J 𝓘(ℝ, E) ∞ (h ∘ fun y => φ (f y)) x :=
    (hh.contDiffAt (hV.mem_nhds hxV)).contMDiffAt.comp x hf
  refine ContMDiffAt.comp x ?_ h5
  rw [comp_apply, h3]
  exact (contMDiffOn_extChartAt_symm (f x)).contMDiffAt (ho.mem_nhds (mem_extChartAt_target _))

end LieGroup
