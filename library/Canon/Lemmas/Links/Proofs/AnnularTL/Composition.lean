import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Classification
import Canon.Published.AnnularTL.Composition

/-!
# Composition in the annular Temperley–Lieb category

`Published.AnnularTL.comp` composes linear combinations of annular tangles, which are the shaded
annular diagrams up to whole turns of the circles. `AnnularTL.HilbertRep.scaledComp` composes two
diagrams with a scalar each, which are pairs of a complex number and a diagram, and keeps whole turns
apart. The first is the bilinear extension of the second to the tangles of the diagrams.

## Main definition

* `Published.Links.AnnularComposition.toMorphism`: the multiple of a tangle that a diagram with a
  scalar shows.

## Main results

* `Published.Links.AnnularComposition.comp_toMorphism`: the composites of two diagrams with scalars
  agree.
* `Published.Links.AnnularComposition.eq_comp_iff`: this determines the composition of linear
  combinations.
* `Published.Links.AnnularComposition.toMorphism_eq_iff`: what the two versions tell apart.
-/

namespace Published.Links.AnnularComposition

open Published.AnnularTL (Tangle wholeTurns comp)
open _root_.AnnularTL
open _root_.AnnularTL.HilbertRep (ScaledDiagram scaledComp)

variable {x y z : ShadedObj}

/-- The morphism `c • T` of the annular Temperley–Lieb category, for a complex number `c` and the
tangle `T` of a shaded diagram. -/
noncomputable def toMorphism (f : ScaledDiagram x y) : Tangle x y →₀ ℂ :=
  Finsupp.single (.mk f.2) f.1

/-- **The composites of two diagrams with scalars agree**: the composite of `c • E` and `d • D` is
the same for `Published.AnnularTL.comp` and for `AnnularTL.HilbertRep.scaledComp`. -/
theorem comp_toMorphism (δ : ℝ) (g : ScaledDiagram y z) (f : ScaledDiagram x y) :
    comp (δ : ℂ) (toMorphism g) (toMorphism f) =
      toMorphism (scaledComp δ (fun E D => E.2.comp D.2) g f) := by
  rw [comp, toMorphism, toMorphism, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, smul_smul]
  exact Finsupp.smul_single _ _ _

/-- **The compositions of the annular Temperley–Lieb category agree**: `Published.AnnularTL.comp` is
the one bilinear map whose value on two diagrams with scalars is their composite
`AnnularTL.HilbertRep.scaledComp`. -/
theorem eq_comp_iff (δ : ℝ)
    (F : (Tangle y z →₀ ℂ) →ₗ[ℂ] (Tangle x y →₀ ℂ) →ₗ[ℂ] Tangle x z →₀ ℂ) :
    F = comp (δ : ℂ) ↔ ∀ g f, F (toMorphism g) (toMorphism f) =
      toMorphism (scaledComp δ (fun E D => E.2.comp D.2) g f) := by
  refine ⟨fun h g f => h ▸ comp_toMorphism δ g f, fun h =>
    Finsupp.lhom_ext fun E a => Finsupp.lhom_ext fun D b => ?_⟩
  obtain ⟨E, rfl⟩ := E.exists_mk
  obtain ⟨D, rfl⟩ := D.exists_mk
  exact (h (a, E) (b, D)).trans (comp_toMorphism δ (a, E) (b, D)).symm

/-- **The difference between the two versions**: two diagrams with scalars show the same morphism of
the annular Temperley–Lieb category exactly when the scalars are equal and the diagrams differ by
whole turns of the circles, or both scalars are zero. -/
theorem toMorphism_eq_iff (f g : ScaledDiagram x y) :
    toMorphism f = toMorphism g ↔
      f.1 = g.1 ∧ f.2.1.LooselyEquivalent g.2.1 ∨ f.1 = 0 ∧ g.1 = 0 := by
  rw [toMorphism, toMorphism, Finsupp.single_eq_single_iff, and_comm]
  exact or_congr_left (and_congr_right fun _ => Quotient.eq (r := wholeTurns x y))

end Published.Links.AnnularComposition
