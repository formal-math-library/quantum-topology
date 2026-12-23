/-
Isomorphisms of G-graphs and the orientation of the boundary.
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Forget
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphIso
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation

/-!
# Isomorphisms of `G`-graphs and the orientation of the boundary

An isomorphism of `G`-graphs restricts to an orientation preserving map of the incoming surfaces.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.Iso.isPreserving_of_incl₀`
-/

open Set HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type*} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

/-- An isomorphism preserves the orientation of the incoming surfaces. -/
theorem GGraph.Iso.isPreserving_of_incl₀ (f : P.Iso Q)
    (g : P.space.base₀.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ Q.space.base₀.M)
    (hg : ∀ m, Q.space.incl₀ (g m) = f.toDiffeomorph (P.space.incl₀ m)) :
    P.space.base₀.orientation.IsPreserving Q.space.base₀.orientation g := by
  intro m
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) P.space.incl₀ m
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) Q.space.incl₀ (g m)
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f.toDiffeomorph (P.space.incl₀ m)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) g m
  have hA := (P.space.contMDiff₀ m).mdifferentiableAt (n := ∞) (by simp)
  have hB := (Q.space.contMDiff₀ (g m)).mdifferentiableAt (n := ∞) (by simp)
  have h : D.comp A = B.comp L := by
    have h₁ := mfderiv_comp m (f.toDiffeomorph.mdifferentiable (by simp) _) hA
    rw [show f.toDiffeomorph ∘ P.space.incl₀ = Q.space.incl₀ ∘ g from funext fun m => (hg m).symm,
      mfderiv_comp m hB (g.mdifferentiable (by simp) m)] at h₁
    exact h₁.symm
  have hb : Q.space.incl₀ (g m) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W :=
    Q.space.range_union ▸ .inl ⟨_, rfl⟩
  have hB₀ : ∀ v, B v 0 = 0 := Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary hB hb
  have h₀ : ∀ v, D (A v) 0 = 0 := fun v => by
    rw [show D (A v) = B (L v) from DFunLike.congr_fun h v]
    exact hB₀ _
  have e := boundaryOrientationDet_comp_left D h₀
  rw [h, boundaryOrientationDet_comp_right hB₀] at e
  have h₁ := P.space.orientation₀ m
  have h₂ := Q.space.orientation₀ (g m)
  have h₃ := f.isPreserving (P.space.incl₀ m)
  rw [← hg] at h₃
  change 0 < _ * LinearMap.det L.toLinearMap
  change _ * boundaryOrientationDet A < 0 at h₁
  change _ * boundaryOrientationDet B < 0 at h₂
  change 0 < _ * LinearMap.det D.toLinearMap at h₃
  have h₄ : 0 < D (EuclideanSpace.single 0 1) 0 :=
    mfderiv_single_zero_pos f.toDiffeomorph (hg m ▸ hb) (fun h => by simp [h] at h₁) h₀
  have h₅ : boundaryOrientationDet B ≠ 0 := fun h => by simp [h] at h₂
  have h₆ := ManifoldOrientation.coe_sign_mul_self (P.space.orientation.sign (P.space.incl₀ m))
  have h₇ := ManifoldOrientation.coe_sign_mul_self (Q.space.orientation.sign (Q.space.incl₀ (g m)))
  have h₈ := mul_pos_of_neg_of_neg h₁ h₂
  have h₉ := mul_pos h₃ h₈
  push_cast at h₉ ⊢
  refine (mul_pos_iff_of_pos_left (mul_pos h₄ (sq_pos_iff.2 h₅))).1 (lt_of_lt_of_eq h₉ ?_)
  set σ : ℝ := ((P.space.orientation.sign (P.space.incl₀ m) : ℤ) : ℝ)
  set σ' : ℝ := ((Q.space.orientation.sign (Q.space.incl₀ (g m)) : ℤ) : ℝ)
  set s : ℝ := ((P.space.base₀.orientation.sign m : ℤ) : ℝ)
  set s' : ℝ := ((Q.space.base₀.orientation.sign (g m) : ℤ) : ℝ)
  set p := boundaryOrientationDet A
  set q := boundaryOrientationDet B
  set d := LinearMap.det D.toLinearMap
  linear_combination (-s * s' * q) * e + (s * s' * d * p * q) * (σ' * σ' * h₆ + h₇)

end FurtherTheory.GraphHQFT
