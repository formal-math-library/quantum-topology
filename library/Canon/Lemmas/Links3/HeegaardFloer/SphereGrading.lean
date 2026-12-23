import Canon.HeegaardFloer.RelativeGrading
import Canon.Published3.HeegaardFloer.SphereDiagram

/-!
# The relative grading of the diagram of genus zero

The diagram of genus zero of the three-sphere has one generator, and the only class of Whitney disks
is that of the constant disk. So every function is a relative grading, without indeterminacy.

## Main results

* `Published3.SphereDiagram.isRelativeGrading`
-/

open HeegaardFloer Set

namespace Published3.SphereDiagram

/-- Without circles, every class has the index and the multiplicity zero. -/
theorem sub_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (a b : Fin 0 → Set S) (z : S) {x y : SymmetricProductSpace S 0}
    (φ : WhitneyClass (torus a) (torus b) x y) {μ n : ℤ} (hμ : IsMaslovIndex a b φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b z φ n) : μ - 2 * n = 0 := by
  rw [(PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 hμ,
    (PointModel.hasClassMultiplicity_iff _ a b z φ n).1 hn]
  rfl

/-- **The relative grading** of the diagram of genus zero has no indeterminacy. -/
theorem isRelativeGrading (G : Set sphereDiagram.Generator) (M : sphereDiagram.Generator → ℤ) :
    sphereDiagram.IsRelativeGrading G M ∧ sphereDiagram.gradingIndeterminacy G = 0 := by
  have h (x y : sphereDiagram.Generator) : x = y :=
    Subtype.ext (Subsingleton.elim (α := SymmetricProductSpace (OnePoint ℂ) 0) _ _)
  refine ⟨fun x _ y _ φ μ n hμ hn => ?_, ?_⟩
  · rw [sub_eq_zero (range ∘ sphereDiagram.lower) (range ∘ sphereDiagram.upper)
      sphereDiagram.basepoint φ hμ hn, h x y, sub_self]
  · refine Int.natAbs_eq_zero.2 ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).1
      (Ideal.span_eq_bot.2 ?_))
    rintro _ ⟨_, _, φ, μ, n, hμ, hn, rfl⟩
    exact sub_eq_zero (range ∘ sphereDiagram.lower) (range ∘ sphereDiagram.upper)
      sphereDiagram.basepoint φ hμ hn

end Published3.SphereDiagram
