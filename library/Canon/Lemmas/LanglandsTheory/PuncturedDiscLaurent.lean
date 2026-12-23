import Canon.Lemmas.LanglandsTheory.PuncturedDiscSeries
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions

/-!
# The functions on the punctured disc of a point are the Laurent series

For one point of a smooth projective curve with values in a field `R`, the functions on the disc
punctured at it are `R⸨X⸩` and those on the disc with no puncture are `R⟦X⟧`.  In both the algebra
of the test scheme maps to the constants and restriction is the inclusion of power series.  So
the structure map to the functions on the punctured disc is no localisation.

## Main results

* `LanglandsTheory.exists_functions_laurentSeries`: both identifications, with restriction.
* `LanglandsTheory.not_isLocalization_baseHom`: no localisation of the test algebra.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped PowerSeries LaurentSeries

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : Type u} [Field R] [Algebra k R]
  (p : testScheme (CommAlgCat.of k R) ⟶ X)

/-- **The disc and the punctured disc of a point are the power series and the Laurent series**:
the algebra of the test scheme is that of the constants and restriction is the inclusion. -/
theorem exists_functions_laurentSeries :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj (pointDisc p) : Type u) ≃+* R⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj (pointPuncturedDisc p) : Type u) ≃+* R⸨X⸩),
      (∀ r, φ (PuncturedDiscData.baseHom (pointDisc p) r) = PowerSeries.C r) ∧
      (∀ r, ψ (PuncturedDiscData.baseHom (pointPuncturedDisc p) r) = HahnSeries.C r) ∧
      ∀ f : (pointDisc p) ⟶ (pointPuncturedDisc p), f.map = 𝟙 _ → ∀ s,
        ψ ((PuncturedDiscData.functionsFunctor.map f).hom s) =
          HahnSeries.ofPowerSeries ℤ R (φ s) := by
  obtain ⟨φ, ψ, hφ, hψ, hf⟩ := exists_functions_series p
  refine ⟨φ, ψ, fun r => ?_, fun r => ?_, hf⟩
  · rw [LanglandsSpectral.baseHom_eq (D := pointDisc p)
      (isDiscInclusion_discInclusion (pointDisc p).tuple)]
    exact hφ r
  · rw [LanglandsSpectral.baseHom_eq (D := pointPuncturedDisc p)
      (isDiscInclusion_discInclusion (pointPuncturedDisc p).tuple)]
    exact hψ r

/-- **The structure map to the functions on the punctured disc is no localisation** of the field
of values: the variable is no quotient of constants. -/
theorem not_isLocalization_baseHom (M : Submonoid R) :
    ¬ @IsLocalization _ _ M (PuncturedDiscData.functionsFunctor.obj (pointPuncturedDisc p) : Type u) _
      (PuncturedDiscData.baseHom (pointPuncturedDisc p)).toAlgebra := by
  intro hM
  obtain ⟨-, ψ, -, hψ, -⟩ := exists_functions_laurentSeries p
  let := (PuncturedDiscData.baseHom (pointPuncturedDisc p)).toAlgebra
  obtain ⟨⟨r, m⟩, hr⟩ := IsLocalization.surj M (ψ.symm (HahnSeries.single 1 1))
  have h := congrArg ψ hr
  rw [map_mul, ψ.apply_symm_apply] at h
  have h₁ := congrArg (fun z : R⸨X⸩ => z.coeff 1)
    ((congrArg (HahnSeries.single (1 : ℤ) (1 : R) * ·) (hψ m.1)).symm.trans (h.trans (hψ r)))
  simp [HahnSeries.C_apply] at h₁
  have h₀ : ψ (PuncturedDiscData.baseHom (pointPuncturedDisc p) m.1) = 0 := by rw [hψ, h₁, map_zero]
  have hu : IsUnit (ψ (PuncturedDiscData.baseHom (pointPuncturedDisc p) m.1)) :=
    (IsLocalization.map_units (PuncturedDiscData.functionsFunctor.obj (pointPuncturedDisc p) : Type u) m).map ψ
  exact not_isUnit_zero (h₀ ▸ hu)

end LanglandsTheory
