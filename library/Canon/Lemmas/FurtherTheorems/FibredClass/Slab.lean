/-
The height of a thickened sphere.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Exact
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.PointsInward
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The height of a thickened sphere

The differential of the height of `[0, 1] × S²` has no zeros, and its restriction to the boundary
vanishes.

## Main result

* `FurtherTheorems.FibredClass.exists_differential_slab`: this differential.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FibredClass

/-- The thickened sphere `[0, 1] × S²`, over the half-space. -/
abbrev Slab : Type :=
  Manifold.ProdOverHalfSpace 2 (Icc (0 : ℝ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

instance : ConnectedSpace Slab :=
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp) 0 zero_le_one)
  inferInstance

/-- The thickened sphere as a product. -/
def slabEquiv : (Icc (0 : ℝ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), 𝓡∂ 3⟯ Slab :=
  Manifold.ProdOverHalfSpace.diffeomorph 2 _ ∞

/-- The height of the thickened sphere. -/
def height (x : Slab) : ℝ := (slabEquiv.symm x).1

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ height :=
  contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp slabEquiv.symm.contMDiff)

/-- The height has no critical point. -/
theorem exists_mvfderiv_height (x : Slab) :
    ∃ v : TangentSpace (𝓡∂ 3) x, mvfderiv (𝓡∂ 3) height x v = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, slabEquiv p = x := ⟨slabEquiv.symm x, by simp⟩
  have h1 := ((contMDiff_height (slabEquiv p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((slabEquiv.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((contMDiff_subtypeVal_Icc (n := ∞) p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) p)
  have h3 : height ∘ slabEquiv = Subtype.val ∘ Prod.fst := funext fun p => by simp [height]
  rw [h3] at h1
  let u : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p := ((1 : TangentSpace (𝓡∂ 1) p.1), 0)
  exact ⟨mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) slabEquiv p u,
    (congrArg (fun L => L u) (hasMFDerivAt_unique h1 h2)).trans (mfderiv_subtypeVal_Icc_one p.1)⟩

/-- On the boundary the height is zero or one. -/
theorem height_of_mem_boundary {x : Slab} (hx : x ∈ (𝓡∂ 3).boundary Slab) :
    height x = 0 ∨ height x = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, slabEquiv p = x := ⟨slabEquiv.symm x, by simp⟩
  rw [← mem_preimage, Diffeomorph.preimage_boundary (by simp),
    ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc] at hx
  rw [height, Diffeomorph.symm_apply_apply]
  exact hx.1.imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- The differential of the height of a thickened sphere has no zeros, and vanishes on the vectors
tangent to the boundary. -/
theorem exists_differential_slab :
    ∃ η : (x : Slab) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ x v, η x ![v] = mvfderiv (𝓡∂ 3) height x v) ∧ (∀ x, η x ≠ 0) ∧
      ∀ x ∈ (𝓡∂ 3).boundary Slab, ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 3) x, η x ![w] = 0 := by
  have hd := fun x => Manifold.extDeriv_constOfIsEmpty_apply _ x
    ((contMDiff_height x).mdifferentiableAt (by simp))
  refine ⟨_, hd, fun x hx => ?_, fun x hx w hw => ?_⟩
  · obtain ⟨v, hv⟩ := exists_mvfderiv_height x
    exact zero_ne_one ((congrArg (fun L => L ![v]) hx).symm.trans ((hd x v).trans hv))
  · refine (hd x w).trans ?_
    suffices h : Manifold.boundaryTangentSpace (𝓡∂ 3) x ≤
        LinearMap.ker (mvfderiv (𝓡∂ 3) height x).toLinearMap from h hw
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ε, hε, c, hc, -, rfl, rfl⟩
    have hcd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 3) c 0 :=
      ((hc 0 ⟨by linarith, hε⟩).contMDiffAt (Ioo_mem_nhds (by linarith) hε)).mdifferentiableAt
        (by simp)
    have h1 := ((contMDiff_height (c 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      hcd.hasMFDerivAt
    have h01 : ∀ y, height y ∈ Icc (0 : ℝ) 1 := fun y => (slabEquiv.symm y).1.2
    have h2 : IsLocalExtr (height ∘ c) 0 := by
      rcases height_of_mem_boundary hx with h | h
      · exact Or.inl (Filter.Eventually.of_forall fun t => h.trans_le (h01 (c t)).1)
      · exact Or.inr (Filter.Eventually.of_forall fun t => (h01 (c t)).2.trans_eq h.symm)
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (h2.hasFDerivAt_eq_zero (hasMFDerivAt_iff_hasFDerivAt.1 h1))

end FurtherTheorems.FibredClass
