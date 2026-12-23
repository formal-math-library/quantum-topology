/-
Point operators and the two forms of semisimplicity for surgery on circles.
-/
import Canon.Bordism.EulerTheory
import Canon.Bordism.SurgerySemisimple

/-!
# Surgery semisimple and connected-sum semisimple theories

A connected-sum semisimple theory is surgery semisimple, as bordisms to `S³` give elements of
`Z(S³)`.  Conversely the two agree as soon as these elements span `Z(S³)`; in an Euler
characteristic theory a single one does.

## Main results

* `HandleCalculus.isSurgerySemisimple_iff_isConnectedSumSemisimple`
* `HandleCalculus.span_bordisms_eulerTQFT`: the hypothesis holds in the invertible theories.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold TQFT)

noncomputable section

universe u

namespace HandleCalculus

variable {k : Type u} [CommRing k] {Z : TQFT 3 (ModuleCat.{u} k)}

/-- If the bordisms to `S³` span `Z(S³)`, surgery semisimplicity is connected-sum
semisimplicity. -/
theorem isSurgerySemisimple_iff_isConnectedSumSemisimple
    (h : Submodule.span k (Set.range
      fun X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3 =>
        (ε Z.toFunctor ≫ Z.map X).hom (1 : k)) = ⊤) :
    Z.IsSurgerySemisimple ↔ Z.IsConnectedSumSemisimple := by
  have key : ∀ {Y : ClosedOrientedManifold 3}
      (P : BordismB (ClosedOrientedManifold.sphere 3) Y),
      LinearMap.range (Z.map (BordismB.Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ Y)).hom =
        Submodule.span k (Set.range
          fun X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3 =>
            (ε Z.toFunctor ≫ Z.map X ≫
              Z.map (BordismB.Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ Y)).hom (1 : k)) :=
    fun P => by
      rw [LinearMap.range_eq_map, ← h, Submodule.map_span, ← Set.range_comp]
      rfl
  refine ⟨fun hZ Y e W ι P ι' Φ he hW hP => ?_, fun hZ Y e W ι P ι' Φ he hW hP => ?_⟩
  · rw [← key P]
    exact hZ Y e W ι P ι' Φ he hW hP
  · rw [key P]
    exact hZ Y e W ι P ι' Φ he hW hP

/-- In an Euler characteristic theory one bordism to `S³` spans the value of `S³`. -/
theorem span_bordisms_eulerTQFT (κ ℓ : ℂ)
    (B : BordismB (𝟙_ (ClosedOrientedManifold 3)) (ClosedOrientedManifold.sphere 3)) :
    Submodule.span ℂ (Set.range
      fun X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3 =>
        (ε (BordismB.eulerTQFT 3 κ ℓ).toFunctor ≫ (BordismB.eulerTQFT 3 κ ℓ).map X).hom (1 : ℂ)) =
      ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  have hw : BordismB.eulerWeight κ ℓ B ≠ 0 := Complex.exp_ne_zero _
  have hm := Submodule.smul_mem _ ((show ℂ from z) / BordismB.eulerWeight κ ℓ B)
    (Submodule.subset_span (R := ℂ) (s := Set.range
      fun X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3 =>
        (ε (BordismB.eulerTQFT 3 κ ℓ).toFunctor ≫ (BordismB.eulerTQFT 3 κ ℓ).map X).hom (1 : ℂ))
      ⟨BordismB.Hom.mk B, rfl⟩)
  convert hm using 1
  show (show ℂ from z) = (show ℂ from z) / BordismB.eulerWeight κ ℓ B *
    (BordismB.eulerWeight κ ℓ B * 1)
  rw [mul_one, div_mul_cancel₀ _ hw]

end HandleCalculus
