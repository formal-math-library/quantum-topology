/-
The components of homotopy coherent natural transformations.
-/
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# Components of homotopy coherent natural transformations

The component of a coherent transformation at an object is compatible with precomposition,
postcomposition and reindexing on the nose.

## Main results

* `FusionFieldTheory.component_precomp`, `component_postcomp`, `component_reindex`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace FusionFieldTheory

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{u}}

/-- Components of a precomposed transformation. -/
theorem component_precomp (α : F' ⟶ F) (φ : coherentNat F G _⦋0⦌) (d : D) :
    coherentNat.component ((coherentNat.precomp α G).app _ φ) d =
      α.app d ≫ coherentNat.component φ d := by
  ext c x
  rfl

/-- Components of a postcomposed transformation. -/
theorem component_postcomp (β : G ⟶ G') (φ : coherentNat F G _⦋0⦌) (d : D) :
    coherentNat.component ((coherentNat.postcomp F β).app _ φ) d =
      coherentNat.component φ d ≫ β.app d := by
  ext c x
  rfl

/-- Components of a reindexed transformation. -/
theorem component_reindex {D' : Type} [SmallCategory D'] (Φ : D' ⥤ D)
    (φ : coherentNat F G _⦋0⦌) (d : D') :
    coherentNat.component ((coherentNat.reindex Φ F G).app _ φ) d =
      coherentNat.component φ (Φ.obj d) := by
  have h : ComposableArrows.mk₀ d ⋙ Φ = ComposableArrows.mk₀ (Φ.obj d) :=
    ComposableArrows.ext₀ rfl
  have e : φ.1 0 (ComposableArrows.mk₀ d ⋙ Φ) = φ.1 0 (ComposableArrows.mk₀ (Φ.obj d)) :=
    eq_of_heq ((fun σ τ (hστ : σ = τ) ↦ hστ ▸ HEq.refl (φ.1 0 σ) :
      ∀ σ τ : ComposableArrows D 0, σ = τ → HEq (φ.1 0 σ) (φ.1 0 τ)) _ _ h)
  exact congrArg (lift (𝟙 _) (lift (SSet.const _) (SSet.const _)) ≫ ·) e

end FusionFieldTheory
