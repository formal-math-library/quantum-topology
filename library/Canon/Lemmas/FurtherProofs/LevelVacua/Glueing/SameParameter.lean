/-
A section has one value at a curve and at its images under maps isotopic to the identity.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.IsotopyPath
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.MotionOperator
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Section

/-!
# Values at isotopic images

Along an isotopy the images of a curve move with all series zero, so a covariantly constant
section is constant along them.  So it has equal values at a curve and at its image under a
diffeomorphism isotopic to the identity, as at two curves plumbed with one parameter.

## Main results

* `LevelVacua.apply_eq_of_isImage_isotopic`.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData} {S : MarkedSurface} {l : S.points → D.Label} {m : ℕ}

/-- With all series zero the operator of the connection is zero. -/
theorem connectionOperator_series_zero (σ : PointIndex S m → LaurentSeries ℂ) :
    connectionOperator D l (0 : PointIndex S m → LaurentSeries ℂ) σ = 0 := by
  have h0 : ∀ w : D.Label, fieldOperator D w 0 = 0 := fun w => by
    rw [fieldOperator, mul_zero, map_zero, neg_zero]
  simp only [connectionOperator, motionOperator, Pi.zero_apply, h0, mul_zero,
    HahnSeries.coeff_zero, Finset.sum_const_zero, zero_smul, add_zero]
  refine Finset.sum_eq_zero fun i _ => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  let := Classical.decEq (PointIndex S m)
  exact (PiTensorProduct.tprod ℂ).map_coord_zero i (by rw [Function.update_self]; rfl)

/-- **A section has one value at isotopic images.**  When every curve has a normalised
connection, a section has at the image of a curve under a diffeomorphism isotopic to the identity
the value which it has at the curve. -/
theorem apply_eq_of_isImage_isotopic
    (hconn : ∀ c : PointedCurve S m, ∃ σ, IsNormalisedConnectionAt c σ)
    {φ : MarkedSurface.Morphism.MarkedDiffeo S S}
    (hφ : MarkedSurface.Morphism.Isotopic φ ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl S⟩)
    {c₁ c₂ : PointedCurve S m} (h : PointedCurve.IsImage φ c₁ c₂) (Φ : flatSections D l) :
    Φ.1 m c₁ = Φ.1 m c₂ := by
  obtain ⟨F, hF, hF0, hF1⟩ := hφ
  have hd : ∀ u (t : ℝ), HasDerivAt (fun τ => Φ.1 m (c₁.image (F τ)) u) 0 t := fun u t => by
    obtain ⟨V, hV⟩ := c₁.exists_isMotion_isotopy hF t
    obtain ⟨σ, hσ⟩ := hconn (c₁.image (F t))
    have := Φ.2.2.2 m _ (c₁.isSmoothPath_isotopy hF) t V 0 σ hV hσ u
    rwa [connectionOperator_series_zero, LinearMap.zero_apply, map_zero] at this
  have heq : Φ.1 m (c₁.image (F 0)) = Φ.1 m (c₁.image (F 1)) := LinearMap.ext fun u =>
    is_const_of_deriv_eq_zero (fun t => (hd u t).differentiableAt) (fun t => (hd u t).deriv) 0 1
  rw [hF0, hF1] at heq
  have h1 : Φ.1 m (c₁.image ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl S⟩) = Φ.1 m c₁ :=
    (isPropagation_sectionForm (PointedCurve.IsImage.isExtension_refl (c₁.isImage_image _)
      (PointedCurve.IsImage.refl c₁)) Φ).eq_of_refl
  have h2 : Φ.1 m (c₁.image φ) = Φ.1 m c₂ :=
    (isPropagation_sectionForm (PointedCurve.IsImage.isExtension_refl (c₁.isImage_image _) h)
      Φ).eq_of_refl
  rw [← h1, ← heq, h2]

end LevelVacua
