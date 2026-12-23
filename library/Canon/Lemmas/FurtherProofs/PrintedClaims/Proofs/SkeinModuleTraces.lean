/-
The Khovanov skein lasagna modules of the traces of -5₂ and P(3, -3, -8), as printed.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Main

/-!
# Khovanov skein lasagna modules of two knot traces

The text has one lasagna algebra, `gl₂` Khovanov–Rozansky homology `KhR₂`.  Here it is built, and
the `(-1)`-traces of `-5₂` and `P(3, -3, -8)` are told apart by its skein lasagna modules.

## Main definitions

* `FurtherProofs.khRTwo`: `gl₂` Khovanov–Rozansky homology as a lasagna algebra.

## Main results

* `FurtherProofs.isFoamKhRAlgebra_khRTwo`: it is made of the homology of `gl₂` foams.
* `FurtherProofs.skeinModule_traces_fiveTwo_pretzel_nonisomorphic`: the printed claim.
-/

open AlgebraicTopology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs

open Lasagna

/-- **`gl₂` Khovanov–Rozansky homology `KhR₂` as a lasagna algebra**: an algebra made of the
homology of `gl₂` foams.  It is a choice, which does not matter: the traces are told apart by each
such algebra. -/
def khRTwo (k : Type) [Field k] : Theory.{0} k 2 :=
  (KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl).choose

/-- The lasagna algebra `khRTwo` is made of the homology of `gl₂` foams. -/
theorem isFoamKhRAlgebra_khRTwo (k : Type) [Field k] : FoamCat.IsFoamKhRAlgebra (khRTwo k) :=
  (KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl).choose_spec

/-- **Khovanov skein lasagna modules tell apart the traces of `-5₂` and `P(3, -3, -8)`**, as
printed: with the module `S(X)` of `gl₂` Khovanov–Rozansky homology over the rational numbers.
The knots and their `(-1)`-traces exist; both traces have infinite cyclic second homology, and no
isomorphism `φ` of these groups comes with rational linear isomorphisms
`S(X₁; α)^{h,q} ≅ S(X₂; φ α)^{h,q}` for all `α` and all `(h, q)`. -/
theorem skeinModule_traces_fiveTwo_pretzel_nonisomorphic :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
        (o : Manifold.Orientation (𝓡∂ 4) X), Kirby.IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
        (o : Manifold.Orientation (𝓡∂ 4) X), Kirby.IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) ∞ X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [T2Space X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) ∞ X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        Kirby.IsKnotTrace K₁ (-1) X₁ o₁ → Kirby.IsKnotTrace K₂ (-1) X₂ o₂ →
          Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of X₁) ≃ₗ[ℤ] ℤ) ∧
          Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of X₂) ≃ₗ[ℤ] ℤ) ∧
          ¬ ∃ φ : (singularHomologyB ℤ 2).obj (TopCat.of X₁) ≃+
              (singularHomologyB ℤ 2).obj (TopCat.of X₂),
            ∀ α p, Nonempty
              ((SkeinModule.classPiece o₁ (khRTwo ℚ) α ⊓
                  SkeinModule.gradedPiece (khRTwo ℚ) o₁ _ p : Submodule ℚ _) ≃ₗ[ℚ]
                (SkeinModule.classPiece o₂ (khRTwo ℚ) (φ α) ⊓
                  SkeinModule.gradedPiece (khRTwo ℚ) o₂ _ p : Submodule ℚ _)) := by
  obtain ⟨-, h₁, h₂, h⟩ := Lasagna.skeinModule_traces_fiveTwo_pretzel_nonisomorphic_proved
  refine ⟨h₁, h₂, fun K₁ K₂ hK₁ hK₂ => ?_⟩
  obtain ⟨t₁, t₂, ht⟩ := h (khRTwo ℚ) (isFoamKhRAlgebra_khRTwo ℚ) K₁ K₂ hK₁ hK₂
  refine ⟨t₁, t₂, ?_⟩
  intro X₁ _ _ _ _ o₁ X₂ _ _ _ _ o₂ hX₁ hX₂
  obtain ⟨e₁, e₂, -, -, hn⟩ := ht X₁ o₁ X₂ o₂ hX₁ hX₂
  exact ⟨e₁, e₂, hn⟩

end FurtherProofs

end
