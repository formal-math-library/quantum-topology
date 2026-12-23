/-
The thickened standard surface of genus `g` inside three-space.
-/
import Canon.Lemmas.Manifold.GradientPush
import Canon.Lemmas.Surface.StandardSmooth

/-!
# The thickened standard surface in three-space

Tests of the operator space of a closed surface of genus `g` need a smooth injective
orientation-preserving map of its thickening into `ℝ³`.  For the standard surface
`Surface.standard g`, the zero set of the polynomial `G = Surface.StandardModel.defect g`, such
a map is the gradient push `(x, t) ↦ x + δ arctan t • ∇ G x` for a small `δ > 0`: it moves each
point of the surface along the normal line through it, by a multiple of the gradient that stays
below `δ π / 2` in absolute value.

## Main definitions and statements

* `QuantumRep.standardThickening g δ`: the gradient push on the thickened standard surface.
* `QuantumRep.contMDiff_standardThickening`: it is smooth.
* `QuantumRep.mfderiv_standardThickening_apply`: its differential, in terms of the derivative of
  the gradient push of `ℝ³ × ℝ`.
-/

open Set Function Module
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FurtherProofs.RationalSurgery.QuantumRep

/-- The gradient push on the thickened standard surface of genus `g`: the point `(x, t)` goes to
`x + δ arctan t • ∇ G x`, where `G` is the polynomial cutting out the surface. -/
def standardThickening (g : ℕ) (δ : ℝ) (q : Surface.standard g × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Manifold.gradientPush (Surface.StandardModel.defect g) δ
    ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)

/-- The gradient push on the thickened standard surface is smooth. -/
theorem contMDiff_standardThickening (g : ℕ) (δ : ℝ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (standardThickening g δ) := by
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun q : Surface.standard g × ℝ => (q.1 : EuclideanSpace ℝ (Fin 3))) :=
    (Surface.contMDiff_standard_val g).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : Surface.standard g × ℝ => δ * Real.arctan q.2) :=
    (contDiff_const.mul Real.contDiff_arctan).contMDiff.comp contMDiff_snd
  have h3 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun q : Surface.standard g × ℝ =>
        ∇ (Surface.StandardModel.defect g) (q.1 : EuclideanSpace ℝ (Fin 3))) :=
    (Manifold.contDiff_gradient (Surface.contDiff_defect g) (m := ∞) le_rfl).contMDiff.comp h1
  exact h1.add (h2.smul h3)

/-- The differential of the gradient push on the thickened standard surface at `(x, t)` sends a
tangent vector `(v, τ)` to the value at `(dι v, τ)` of the derivative of the gradient push of
`ℝ³ × ℝ`, where `dι` is the differential of the inclusion of the surface. -/
theorem mfderiv_standardThickening_apply (g : ℕ) (δ : ℝ) (q : Surface.standard g × ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) q :
        EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (v, τ) =
      fderiv ℝ (Manifold.gradientPush (Surface.StandardModel.defect g) δ)
        ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)
        ((mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) q.1 :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v, τ) := by
  set F := Manifold.gradientPush (Surface.StandardModel.defect g) δ with hF
  have hFd : ContDiff ℝ ∞ F := Manifold.contDiff_gradientPush (Surface.contDiff_defect g) δ
  have hFdiff : DifferentiableAt ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) :=
    hFd.differentiable (by simp) _
  set dι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) q.1 with hdι
  -- the partial differential along the surface
  have hA : (mfderiv (𝓡 2) (𝓡 3) (fun z : Surface.standard g => standardThickening g δ (z, q.2))
      q.1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v =
        fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (dι v, 0) := by
    have e : (fun z : Surface.standard g => standardThickening g δ (z, q.2)) =
        (F ∘ fun y : EuclideanSpace ℝ (Fin 3) => (y, q.2)) ∘
          (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) := rfl
    have h1 : HasFDerivAt (F ∘ fun y : EuclideanSpace ℝ (Fin 3) => (y, q.2))
        ((fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
        (q.1 : EuclideanSpace ℝ (Fin 3)) :=
      HasFDerivAt.comp (q.1 : EuclideanSpace ℝ (Fin 3)) hFdiff.hasFDerivAt
        (hasFDerivAt_prodMk_left (q.1 : EuclideanSpace ℝ (Fin 3)) q.2)
    rw [e, mfderiv_comp q.1 h1.differentiableAt.mdifferentiableAt
      ((Surface.contMDiff_standard_val g).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      h1.fderiv]
    rfl
  -- the partial differential along the line
  have hB : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => standardThickening g δ (q.1, s)) q.2 :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) τ =
        fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (0, τ) := by
    have e : (fun s : ℝ => standardThickening g δ (q.1, s)) =
        F ∘ fun s : ℝ => ((q.1 : EuclideanSpace ℝ (Fin 3)), s) := rfl
    have h1 : HasFDerivAt (F ∘ fun s : ℝ => ((q.1 : EuclideanSpace ℝ (Fin 3)), s))
        ((fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) q.2 :=
      HasFDerivAt.comp q.2 hFdiff.hasFDerivAt
        (hasFDerivAt_prodMk_right (q.1 : EuclideanSpace ℝ (Fin 3)) q.2)
    rw [e, mfderiv_eq_fderiv, h1.fderiv]
    rfl
  have h0 := mfderiv_prod_eq_add_apply
    (v := ((v, τ) : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q))
    ((contMDiff_standardThickening g δ).mdifferentiableAt (by simp) (x := q))
  have h2 : fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (dι v, τ) =
      fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (dι v, 0) +
        fderiv ℝ F ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (0, τ) := by
    rw [← map_add]
    simp
  exact h0.trans ((congrArg₂ (· + ·) hA hB).trans h2.symm)

end FurtherProofs.RationalSurgery.QuantumRep
