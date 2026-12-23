/-
Refined invariants at a root of the dimension as refined values.
-/
import Canon.ReshetikhinTuraev.Refined.RootNormalisation
import Canon.Lemmas.FurtherTheory.SpinRefinable.TwistOne
import Canon.Lemmas.ReshetikhinTuraev.NormalisedEvaluation

/-!
# Turaev's normalisation and the quotient by the unknots

Let the category be refinable for the grading with the given degrees.

* `FurtherTheory.RefinedRoot.isSpinRefinedInvariant_iff`: the invariant of a generalised spin
  structure is the refined value at a root of the dimension.
* `FurtherTheory.RefinedRoot.isCohomologyRefinedInvariant_iff`: the same for a class.

The hypothesis on the degrees is found by itself when it stands in the context.
-/

namespace FurtherTheory.RefinedRoot

universe w v u

open CategoryTheory MonoidalCategory TensorCat
open ReshetikhinTuraev
open scoped Manifold ContDiff

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {G : Type*} [CommGroup G] {c : G}
  (deg : SimpleClass C → G) (D z : k)

/-- If the two Gauss sums multiply to the non-zero square of `D`, the second is non-zero. -/
theorem gaussSum_neg_one_ne_zero (hD : D ≠ 0 ∧ D ^ 2 = premodularDim k θ)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ) :
    gaussSum k θ (-1) ≠ 0 :=
  right_ne_zero_of_mul (a := gaussSum k θ 1) (by rw [hΔ, ← hD.2]; exact pow_ne_zero 2 hD.1)

/-- For degrees for which the category is refinable with spin character `c`, and where the two
Gauss sums multiply to the dimension, the invariant of a generalised spin structure is its refined
value at a non-zero square root of the dimension. -/
theorem isSpinRefinedInvariant_iff [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ)
    (hγ : ∃ (_ : IsFusion k C) (γ : FusionGrading k G C),
      γ.deg = deg ∧ ReshetikhinTuraev.IsSpinRefinable k θ γ c := by
      exact ⟨inferInstance, _, rfl, by assumption⟩) :
    IsTuraevNormalisedSpinRefinement k θ deg D σ z ↔
      (D ≠ 0 ∧ D ^ 2 = premodularDim k θ) ∧ IsSpinRefinedValue k θ deg D σ z := by
  constructor
  · rintro ⟨-, hD, -, m, L, T, g, d, F, hT, hd, hF, rfl⟩
    exact ⟨hD, m, L, T, g, d, F, hT, hd, hF,
      (normalisedEvaluation_eq_gaussSum_zpow θ L D F hD.1 (hΔ.trans hD.2.symm)).symm⟩
  · rintro ⟨hD, m, L, T, g, d, F, hT, hd, hF, rfl⟩
    exact ⟨hγ, hD, gaussSum_neg_one_ne_zero θ D hD hΔ, m, L, T, g, d, F, hT, hd, hF,
      normalisedEvaluation_eq_gaussSum_zpow θ L D F hD.1 (hΔ.trans hD.2.symm)⟩

/-- For degrees for which the category is refinable with trivial spin character, and where the two
Gauss sums multiply to the dimension, the invariant of a class is its refined value at a non-zero
square root of the dimension. -/
theorem isCohomologyRefinedInvariant_iff {x₀ : M} (h : FundamentalGroup M x₀ →* G)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ)
    (hγ : ∃ (_ : IsFusion k C) (γ : FusionGrading k G C),
      γ.deg = deg ∧ ReshetikhinTuraev.IsSpinRefinable k θ γ 1 := by
      exact ⟨inferInstance, _, rfl, FurtherTheory.isSpinRefinable_one_of_twistScalar_eq_one
        (by assumption) (by assumption)⟩) :
    IsTuraevNormalisedCohomologyRefinement k θ deg D o h z ↔
      (D ≠ 0 ∧ D ^ 2 = premodularDim k θ) ∧ IsCohomologyRefinedValue k θ deg D o h z := by
  constructor
  · rintro ⟨-, hD, -, m, L, T, g, d, F, hT, hd, hF, rfl⟩
    exact ⟨hD, m, L, T, g, d, F, hT, hd, hF,
      (normalisedEvaluation_eq_gaussSum_zpow θ L D F hD.1 (hΔ.trans hD.2.symm)).symm⟩
  · rintro ⟨hD, m, L, T, g, d, F, hT, hd, hF, rfl⟩
    obtain ⟨hC, γ, hdeg, hγ⟩ := hγ
    exact ⟨⟨hC, γ, hdeg, isSpinRefinable_one_iff.1 hγ⟩, hD, gaussSum_neg_one_ne_zero θ D hD hΔ, m,
      L, T, g, d, F, hT, hd, hF,
      normalisedEvaluation_eq_gaussSum_zpow θ L D F hD.1 (hΔ.trans hD.2.symm)⟩

end FurtherTheory.RefinedRoot
