/-
Every pair of pants and disc with standard models belong to a circle pseudomonoid.
-/
import Canon.Lemmas.BordismPresentation.Model.Balance
import Canon.Lemmas.FurtherTheory.CircleCellsInput
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid

/-!
# Circle pseudomonoids from standard models

* `FurtherNotions.exists_isCirclePseudomonoid_of_models`: every pair of pants and disc with standard
  models are the product and the unit of a circle pseudomonoid, whose cells are the only ones which
  fit the models.
-/

namespace FurtherNotions

open CategoryTheory Bicategory BordismB IsCirclePseudomonoid
open FurtherTheory.CircleCellsInput BordismPresentation.Model

/-- Every pair of pants and disc with standard models are the product and the unit of a circle
pseudomonoid, and only its cells fit the models. -/
theorem exists_isCirclePseudomonoid_of_models {W : BordismB (circle.sum circle) circle}
    {D : BordismB (ClosedOrientedManifold.empty 1) circle} {e : circle.carrier → ℂ}
    {ι : W.carrier → ℂ} {κ : D.carrier → ℂ} (he : IsUnitCircle e) (hW : IsPantsModel W ι)
    (hD : IsDiscModel D κ) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      IsCirclePseudomonoid P ∧ HEq P.mul W ∧ HEq P.one D ∧
        (∀ α, IsAssociator e ι α ↔ HEq P.assoc.hom α) ∧
        (∀ l, IsLeftUnitor e ι κ l ↔ HEq P.leftUnit.hom l) ∧
        (∀ r, IsRightUnitor e ι κ r ↔ HEq P.rightUnit.hom r) ∧
        (∀ β, IsBraiding ι β ↔ HEq P.braid.hom β) ∧
        ∀ θ : TwoBordism.Class (tube circle) (tube circle), θ.IsDehnTwist ↔ HEq P.twist.hom θ := by
  obtain rfl : e = unitCircle := eq_of_heq he.2
  obtain ⟨α, l, r, β, θ, hc, -⟩ := exists_isCircleCells_balanced (A := circleObj) hW hD
  obtain ⟨σ, δ, hσ, hδ, hα, hl, hr, hβ, hθ⟩ := hc.2.2
  obtain ⟨η, ε, ν, μ, h⟩ := exists_isCircleInput_of_circleCells ⟨ι, κ, hc⟩
  have hW := isStandardPants_of_isPantsModel hW
  have hD := isStandardDisc_of_isDiscModel hD
  have hα := (isAssociator_iff hW hσ _).2 hα
  have hl := (isLeftUnitor_iff hW hD hσ hδ _).2 hl
  have hr := (isRightUnitor_iff hW hD hσ hδ _).2 hr
  let P : BalancedPseudomonoid (BordismBicat 1) :=
    { carrier := circle, mul := W, one := D, assoc := α, leftUnit := l, rightUnit := r,
      pentagon := h.pentagon, triangle := h.triangle, braid := β, twist := θ, hexagon := h.hexagon,
      hexagon' := h.hexagon', balance := h.balanceLaw, twist_one := h.twistUnit }
  refine ⟨P, isCirclePseudomonoid_iff_isCircleCells.2 ⟨rfl, ι, κ, hc⟩, HEq.rfl, HEq.rfl,
    fun a => ⟨fun h => heq_of_eq (hα.unique hW h), ?_⟩,
    fun a => ⟨fun h => heq_of_eq (hl.unique hW hD h), ?_⟩,
    fun a => ⟨fun h => heq_of_eq (hr.unique hW hD h), ?_⟩,
    fun a => ⟨fun h => heq_of_eq (isCircleBraiding_unique hW hβ ((isBraiding_iff a).1 h)), ?_⟩,
    fun a => ⟨fun h => heq_of_eq (hθ.unique h), ?_⟩⟩
  · rintro ⟨⟩
    exact hα
  · rintro ⟨⟩
    exact hl
  · rintro ⟨⟩
    exact hr
  · rintro ⟨⟩
    exact (isBraiding_iff _).2 hβ
  · rintro ⟨⟩
    exact hθ

end FurtherNotions
