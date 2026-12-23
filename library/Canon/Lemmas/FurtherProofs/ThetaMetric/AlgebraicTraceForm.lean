/-
The trace form of a representation of a complexified group.
-/
import Canon.ClassicalLanglands.BasicLineBundle
import Canon.Lemmas.FurtherProofs.BundleQuotient.CoefficientDifferential
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting
import Canon.Lemmas.FurtherProofs.ThetaMetric.Marking

/-!
# Trace forms on the Lie algebra of the complexification

## Main results

* `BundleQuotient.traceForm_ofMatrix`: the trace form of a representation given by a matrix.
* `BundleQuotient.traceForm_eq`: the trace form of a representation of the complexification of a
  compact group is that of its restriction to the group.
-/

noncomputable section

open HopfAlgebra TensorProduct
open scoped Manifold ContDiff Matrix.Norms.L2Operator

universe u

namespace BundleQuotient

/-- The trace form of the representation given by a matrix of functions. -/
theorem traceForm_ofMatrix {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
    {c : Fin n → Fin n → H} (hc : @FDComod.IsComatrix k H _ _ _ n c) (ξ η : PointDerivation k H) :
    (FDComod.ofMatrix c hc).traceForm ξ η =
      ((Matrix.of fun i j ↦ PointDerivation.toForm k H ξ (c i j)) *
        Matrix.of fun i j ↦ PointDerivation.toForm k H η (c i j)).trace := by
  have h (ζ : PointDerivation k H) : PointDerivation.differential (FDComod.ofMatrix c hc) ζ =
      Matrix.toLin' (Matrix.of fun i j ↦ PointDerivation.toForm k H ζ (c i j)) := by
    refine (Pi.basisFun k (Fin n)).ext fun j ↦ ?_
    rw [PointDerivation.differential_apply, Pi.basisFun_apply, FDComod.ofMatrix_coact_single]
    ext i
    simp [Pi.single_apply, Matrix.mulVec_single]
  change LinearMap.trace k (Fin n → k) (PointDerivation.differential (FDComod.ofMatrix c hc) ξ ∘ₗ
    PointDerivation.differential (FDComod.ofMatrix c hc) η) = _
  rw [h, h, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {A : Type} [CommRing A] [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A}
  {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)}

/-- **The trace form on the Lie algebra of the complex group.** -/
theorem traceForm_eq (hδ : IsDifferential 𝓘(ℝ, E) ι δ)
    (hspan : Submodule.span ℂ (Set.range δ) = ⊤) (hb : ∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ))
    {V : BlockRepresentation ℂ A} {ρ : G →* Matrix.specialUnitaryGroup (Fin V.n) ℂ}
    (hρ : Continuous ρ) (hV : ∀ g i j, (ρ g).1 i j = (ι g).ofConv (V.c i j)) {m : ℕ}
    (h : ThetaMetric.IsTraceForm ρ B m) :
    (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • b := by
  refine LinearMap.ext_on_range hspan fun X ↦ LinearMap.ext_on_range hspan fun Y ↦ ?_
  rw [traceForm_ofMatrix]
  have hD (Z) : (Matrix.of fun i j ↦ PointDerivation.toForm ℂ A (δ Z) (V.c i j)) =
      LieGroup.repDeriv (E := E) ((Matrix.specialUnitaryGroup (Fin V.n) ℂ).subtype.comp ρ) Z :=
    Matrix.ext fun i j ↦ toForm_eq_repDeriv hδ (continuous_subtype_val.comp hρ) hV Z i j
  rw [hD, hD, LinearMap.smul_apply, LinearMap.smul_apply, hb]
  exact (h X Y).trans (by simp)

end BundleQuotient

end
