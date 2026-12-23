import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.IteratedSpans.Invariance
import Canon.Lemmas.HigherCat.Suspension

/-!
# Fibre products of grids of iterated spans

Families of grids of iterated spans are closed under homotopy fibre products, and under fibre
products along natural Kan fibrations.

## Main results

* `HigherCat.SpanLegs.isSpanFamily_hoPullbackFunctor`: homotopy fibre products.
* `HigherCat.SpanLegs.isSpanDiagram_of_isPullback`: fibre products along Kan fibrations.
-/

open CategoryTheory Simplicial Opposite Limits CartesianMonoidalCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen CobordismSingularities.Pullback

namespace HigherCat.SpanLegs

variable {n m : ℕ} {k : Fin n → SimplexCategory}

/-- A levelwise homotopy fibre product of families of grids of iterated spans is one. -/
theorem isSpanFamily_hoPullbackFunctor {F₁ F₂ F₀ : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}} (f : F₁ ⟶ F₀)
    (g : F₂ ⟶ F₀) (h₁ : IsSpanFamily F₁) (h₂ : IsSpanFamily F₂) (h₀ : IsSpanFamily F₀) :
    IsSpanFamily (hoPullbackFunctor f g) := by
  have := h₁.kanComplex
  have := h₂.kanComplex
  have := h₀.kanComplex
  exact
    { kanComplex x := kanComplex_hoPullback _ _
      isHomotopyPullback c hy hz hwy hwz :=
        (h₁.isHomotopyPullback c hy hz hwy hwz).hoPullback_map
          (h₂.isHomotopyPullback c hy hz hwy hwz) (h₀.isHomotopyPullback c hy hz hwy hwz)
          (f.naturality _).symm (f.naturality _).symm (f.naturality _).symm (f.naturality _).symm
          (g.naturality _).symm (g.naturality _).symm (g.naturality _).symm (g.naturality _).symm
      isWeakEquivalence h hi hj hl :=
        isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (h₁.isWeakEquivalence h hi hj hl)
          (h₂.isWeakEquivalence h hi hj hl) (h₀.isWeakEquivalence h hi hj hl)
          (f.naturality _).symm (g.naturality _).symm
      isWeakEquivalence_lift x U hU :=
        isWeakEquivalence_pi_lift_hoPullback_map _ _ _ (fun _ => (f.naturality _).symm)
          (fun _ => (g.naturality _).symm) (h₁.isWeakEquivalence_lift x U hU)
          (h₂.isWeakEquivalence_lift x U hU) (h₀.isWeakEquivalence_lift x U hU) }

/-- Diagrams of families of grids of iterated spans are closed under fibre products along natural
Kan fibrations. -/
theorem isSpanDiagram_of_isPullback {R : Type} [SmallCategory R] {S : Set R}
    {F F₁ F₂ F₀ : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}} {p : F ⟶ F₁} {q : F ⟶ F₂} {f : F₁ ⟶ F₀}
    {g : F₂ ⟶ F₀} (h : ∀ x, IsPullback (p.app x) (q.app x) (f.app x) (g.app x))
    (hf : ∀ x, Fibration (f.app x)) (h₁ : IsSpanDiagram S m k F₁) (h₂ : IsSpanDiagram S m k F₂)
    (h₀ : IsSpanDiagram S m k F₀) : IsSpanDiagram S m k F := by
  have k₁ : ∀ x, SSet.KanComplex (F₁.obj x) := fun x => (h₁.1 x.2).kanComplex x.1
  have k₂ : ∀ x, SSet.KanComplex (F₂.obj x) := fun x => (h₂.1 x.2).kanComplex x.1
  have k₀ : ∀ x, SSet.KanComplex (F₀.obj x) := fun x => (h₀.1 x.2).kanComplex x.1
  have w : p ≫ f = q ≫ g := by
    ext x : 2
    exact (h x).w
  refine (isSpanDiagram_iff (hoPullbackFunctor.lift w)
    (fun x => isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left (h x))
    (fun x => ?_) fun x => kanComplex_hoPullback _ _).2
    ⟨fun r => isSpanFamily_hoPullbackFunctor (Functor.whiskerLeft _ f) (Functor.whiskerLeft _ g)
      (h₁.1 r) (h₂.1 r) (h₀.1 r), fun r hr x => ?_⟩
  · have := fibration_of_isPullback (h x)
    exact isFibrant_of_fibration (q.app x)
  · have e : IsWeakEquivalence (f.app (x, r)) := .of_comp_right (h₀.2 r hr x)
      (toUnit_unique (f.app (x, r) ≫ toUnit _) (toUnit _) ▸ h₁.2 r hr x)
    exact toUnit_unique (hoPullback.snd (f.app (x, r)) (g.app (x, r)) ≫ toUnit _) (toUnit _) ▸
      (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence e _).comp (h₂.2 r hr x)

end HigherCat.SpanLegs
