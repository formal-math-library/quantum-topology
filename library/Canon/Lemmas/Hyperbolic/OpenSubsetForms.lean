/-
Families of bilinear forms on an open subset of a normed space as sections.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Families of bilinear forms on an open subset of a vector space

An open subset `U` of a real normed space `F` is a manifold with one chart, the inclusion. So the
trivialisations of its tangent bundle are the identity of `F` on every tangent space, and a family
of bilinear forms on `F` that is of class `C^m` on `U` is a `C^m` section of the bundle of bilinear
forms on the tangent spaces of `U`.

## Main results

* `Hyperbolic.contMDiff_openSubsetForm`: such a family is a `C^m` section.
* `Hyperbolic.exists_section_eq_smul`: on an open subset of `ℝⁿ` the product of a smooth function
  and a bilinear form is a smooth section.
-/

open scoped Manifold ContDiff
open Bundle TopologicalSpace

namespace Hyperbolic

variable {F : Type*} [NormedAddCommGroup F]

/-- All charts of an open subset of a normed space are the inclusion, so each is defined at every
point. -/
theorem mem_chartAt_source_of_opens {U : Opens F} (x y : U) : y ∈ (chartAt F x).source :=
  (show chartAt F x = chartAt F y from rfl) ▸ mem_chart_source F y

variable [NormedSpace ℝ F]

/-- The trivialisations of the tangent bundle of an open subset of a normed space are the identity
on every tangent space. -/
theorem symmL_trivializationAt_of_opens {U : Opens F} (x y : U) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) (M := U)) x).symmL ℝ y =
      ContinuousLinearMap.id ℝ F := by
  ext v
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chartAt_source_of_opens x y)]
  exact (tangentBundleCore 𝓘(ℝ, F) U).coordChange_self _ _ (mem_chart_source F y) v

set_option backward.isDefEq.respectTransparency false in
/-- A family of bilinear forms on a normed space that is of class `C^m` on an open subset `U` is a
`C^m` section of the bundle of bilinear forms on the tangent spaces of `U`. -/
theorem contMDiff_openSubsetForm {m : WithTop ℕ∞} {U : Opens F} {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ m G U) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) m
      (fun p : U => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun p : U => TangentSpace 𝓘(ℝ, F) p →L[ℝ] TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) p
        (G p)) := by
  intro x
  rw [contMDiffAt_section]
  have h : (fun y : U => (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
      (fun p : U => TangentSpace 𝓘(ℝ, F) p →L[ℝ] TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) x
        ⟨y, G y⟩).2) = fun y : U => G y := by
    funext y
    ext v w
    rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      symmL_trivializationAt_of_opens]
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply]
    rw [Trivialization.coe_linearMapAt_of_mem]
    · change ((trivializationAt (F →L[ℝ] ℝ) (fun p : U => TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) x
        ⟨y, G y v⟩).2) w = _
      rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        symmL_trivializationAt_of_opens]
      simp
    · rw [hom_trivializationAt_baseSet]
      exact ⟨mem_chartAt_source_of_opens x y, Set.mem_univ _⟩
  rw [h]
  exact (contMDiffAt_iff_contDiffAt.2 (hG.contDiffAt (U.2.mem_nhds x.2))).comp x
    (contMDiff_subtype_val x)

/-- The product of a bilinear form on `ℝⁿ` with a function that is smooth on an open subset `U` is a
smooth section of the bundle of bilinear forms on the tangent spaces of `U`. -/
theorem exists_section_eq_smul {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : ContMDiffSection (𝓡 n)
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∞
        (fun p : U => TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ),
      ∀ p : U, g p = f p • B := by
  have : IsBoundedSMul ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  exact ⟨⟨_, contMDiff_openSubsetForm (hf.smul (contDiffOn_const (c := B)))⟩, fun _ => rfl⟩

/-- The coordinates of `ℝⁿ` are smooth functions. -/
theorem contDiff_coordinate {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

end Hyperbolic
