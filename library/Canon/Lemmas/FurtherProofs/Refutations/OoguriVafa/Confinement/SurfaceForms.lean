/-
Two-forms on a Riemann surface with boundary, by their values on the coordinate frame.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.StatementNotions.CurveArea.PositiveIntegral

/-!
# Two-forms on a Riemann surface with boundary

In the coordinates of a chart the vectors `∂₁`, along the boundary, and `∂₀`, into the surface, are
a positive frame.  A two-form is determined by its value on this frame, and the integral is monotone
in this value.

## Main definitions

* `FurtherProofs.OoguriVafa.partialDeriv`: the derivative in the direction of a vector of the
  frame.
* `FurtherProofs.OoguriVafa.density`: the value of a two-form on the frame.

## Main results

* `FurtherProofs.OoguriVafa.formDensity_planeBasis`: the density of a two-form is its value on the
  frame.
* `FurtherProofs.OoguriVafa.integral_le_integral`: the integral is monotone.
* `FurtherProofs.OoguriVafa.integral_const_smul`: constants can be taken out of the integral.
* `FurtherProofs.OoguriVafa.integral_pos_of_nonneg`: the integral of a non-negative form is
  positive.
-/

open Manifold Module Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The derivative of `f` in the direction of the vector `∂ⱼ` of the frame. -/
def partialDeriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : S → V) (j : Fin 2)
    (p : S) : V :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f p (EuclideanSpace.single j (1 : ℝ))

/-- The value of a two-form on the frame `∂₁, ∂₀`. -/
def density (α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ) (p : S) : ℝ :=
  α p ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]

variable [BorderedRiemannSurface S] {α β : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The density of a two-form is its value on the frame. -/
theorem formDensity_planeBasis (hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2))) (p : S) :
    formDensity (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α hk planeBasis p = density α p := by
  have h1 : frameSign ((BorderedRiemannSurface.orientation S).toFun p)
      (fun i => (planeBasis i : TangentSpace (𝓡∂ 2) p)) = 1 :=
    frameSign_basis_of_eq (V := TangentSpace (𝓡∂ 2) p) (b := planeBasis) rfl
  refine (congrArg (· • _) h1).trans ((one_smul ℝ _).trans (congrArg (α p) (funext fun i => ?_)))
  have h2 : planeBasis (Fin.cast hk i) = EuclideanSpace.single (Equiv.swap 0 1 i) (1 : ℝ) := by
    simp [planeBasis]
  rw [h2]
  fin_cases i <;> rfl

/-- A two-form that is non-negative on the frame is non-negative on all positive bases. -/
theorem apply_nonneg_of_orientation_eq {p : S} (h : 0 ≤ density α p)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p))
    (hb : b.orientation = (BorderedRiemannSurface.orientation S).toFun p) :
    0 ≤ α p fun i => b (Fin.cast finrank_euclideanSpace_fin.symm i) := by
  set e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    planeBasis.reindex (finCongr finrank_euclideanSpace_fin) with he
  set b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Basis.reindex b (finCongr finrank_euclideanSpace_fin) with hb'
  have ho : e.orientation = b'.orientation := by
    rw [he, Basis.orientation_reindex]
    exact (congrArg (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) _) hb.symm).trans
      (Basis.orientation_reindex b _).symm
  have hdet := (e.orientation_eq_iff_det_pos b').1 ho
  set γ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ := (α p).toAlternatingMap
  have h1 : γ b' = γ e * e.det b' := DFunLike.congr_fun (γ.eq_smul_basis_det e) (⇑b')
  have h2 : γ e = density α p := by
    refine congrArg (α p) (funext fun i => ?_)
    fin_cases i <;> simp [he, planeBasis]
  exact (mul_nonneg (h2 ▸ h) hdet.le).trans_eq (h1.symm.trans
    (congrArg γ (funext fun i => Basis.reindex_apply b _ i)))

variable [CompactSpace S]

/-- Constants can be taken out of the integral. -/
theorem integral_const_smul (c : ℝ) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (fun p => c • α p) =
      c * integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α := by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  rw [integral, integral, dif_pos hk, dif_pos hk, ← smul_eq_mul]
  exact chartSum_smul (𝓡∂ 2) (BorderedRiemannSurface.orientation S) c α hk _ _ _ _

/-- The integral is monotone in the value on the frame. -/
theorem integral_le_integral (hα : ContinuousInCharts (𝓡∂ 2) α) (hβ : ContinuousInCharts (𝓡∂ 2) β)
    (h : ∀ p, density α p ≤ density β p) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α ≤
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) β := by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  have h1 := integral_add_of_continuousInCharts (𝓡∂ 2) (BorderedRiemannSurface.orientation S) hα
    (β := fun p => β p - α p) (fun c v => (hβ c v).sub (hα c v)) hk
  have h2 : (fun p => α p + (β p - α p)) = β := funext fun p => add_sub_cancel _ _
  have h3 : 0 ≤ integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) fun p => β p - α p :=
    integral_nonneg_of_nonneg _ (by simp) hk fun p b hb =>
      apply_nonneg_of_orientation_eq (α := fun p => β p - α p) (sub_nonneg.2 (h p)) b hb
  rw [h2] at h1
  linarith

/-- The integral of a form that is non-negative on the frame and positive at a point is positive. -/
theorem integral_pos_of_nonneg (hα : ContinuousInCharts (𝓡∂ 2) α) (h0 : ∀ p, 0 ≤ density α p)
    {p : S} (hp : 0 < density α p) :
    0 < integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α := by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  set b := finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have hd := formDensity_eq_abs (BorderedRiemannSurface.orientation S) (by simp) hk
    (fun p b hb => apply_nonneg_of_orientation_eq (h0 p) b hb) b
  refine StatementNotions.CurveArea.integral_pos _ hk hα (fun q => (hd q).symm ▸ abs_nonneg _)
    (p := p) fun h => hp.ne' ?_
  have h1 : α p (b.reindex (finCongr hk.symm)) = 0 :=
    (congrArg _ (funext fun i => Basis.reindex_apply b _ i)).trans
      (abs_eq_zero.1 ((hd p).symm.trans h))
  have h2 := (α p).toAlternatingMap.eq_smul_basis_det (b.reindex (finCongr hk.symm))
  exact (DFunLike.congr_fun h2 ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)])
    |>.trans ((congrArg (· * _) h1).trans (zero_mul _))

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
