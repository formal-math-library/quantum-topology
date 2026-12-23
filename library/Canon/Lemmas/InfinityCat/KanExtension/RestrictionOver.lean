import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# Maps that are initial over their restriction

The restriction of maps from `N` to `X` along `j : C ⟶ N`, over the composites with `q : X ⟶ S`, is
a map to a fibre product.  A map is initial over it if the boundaries that start at it fill, over
given maps to `S`, with given fillings on `C`.

## Main definitions and results

* `InfinityCat.restrictOver`: restriction over the composites with `q`.
* `InfinityCat.isInitialOver_restrictOver`: when a map is initial over it.
-/

universe u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace InfinityCat

variable {C N X S : SSet.{u}} (j : C ⟶ N) (q : X ⟶ S)

/-- The restriction of maps along `j`, over their composites with `q`. -/
def restrictOver : (ihom N).obj X ⟶ pullback ((ihom C).map q) ((pre j).app S) :=
  pullback.lift ((pre j).app X) ((ihom N).map q) ((pre j).naturality q).symm

variable {j q}

/-- A map is initial over its restriction if the boundaries that start at it fill. -/
theorem isInitialOver_restrictOver {a : N ⟶ X}
    (h : ∀ (k : ℕ) (v : N ⊗ Δ[k + 1] ⟶ S) (P : N ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ X)
      (B : C ⊗ Δ[k + 1] ⟶ X), P ≫ q = _ ◁ ∂Δ[k + 1].ι ≫ v → B ≫ q = j ▷ _ ≫ v →
        j ▷ _ ≫ P = _ ◁ ∂Δ[k + 1].ι ≫ B →
        lift (𝟙 N) (SSet.const (boundaryVertex k 0)) ≫ P = a →
          ∃ G : N ⊗ Δ[k + 1] ⟶ X, N ◁ ∂Δ[k + 1].ι ≫ G = P ∧ j ▷ Δ[k + 1] ≫ G = B ∧ G ≫ q = v) :
    IsInitialOver (restrictOver j q) (homVertexEquiv N X a) := by
  intro k σ τ hστ hσ
  obtain ⟨G, hGP, hGB, hGq⟩ := h k (uncurry (τ ≫ pullback.snd _ _)) (uncurry σ)
    (uncurry (τ ≫ pullback.fst _ _))
    (by rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left,
      ← reassoc_of% hστ, restrictOver, pullback.lift_snd])
    (by rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_pre_app,
      Category.assoc, Category.assoc, pullback.condition])
    (by rw [← MonoidalClosed.uncurry_pre_app, ← MonoidalClosed.uncurry_natural_left,
      ← reassoc_of% hστ, restrictOver, pullback.lift_fst])
    (by rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry, hσ, Equiv.symm_apply_apply])
  refine ⟨curry G, ?_, pullback.hom_ext ?_ ?_⟩ <;> apply MonoidalClosed.uncurry_injective
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, hGP]
  · rw [Category.assoc, restrictOver, pullback.lift_fst, MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_curry, hGB]
  · rw [Category.assoc, restrictOver, pullback.lift_snd, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, hGq]

end InfinityCat
