/-
The action of closed curves on the objects of a theory of surgeries.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.NeckMorphisms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries

/-!
# Closed curves in a theory of surgeries

The closed curves of a surface act on the objects of its pairs of handlebodies through their first
homology classes. A surgery there and back is the action of the new circle.

## Main definitions

* `FurtherProofs.FloerNaturality.IsCircleExchange`: one circle of a handlebody is exchanged.
* `FurtherProofs.FloerNaturality.SurgeryTheory.IsStep`: surgeries there and back.
* `FurtherProofs.FloerNaturality.LoopAction`: actions of closed curves.
-/

noncomputable section

open CategoryTheory Set Canon Bruschlinsky FloerAnalysis.BDC
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- One circle of a complete system of `X` is exchanged for the circle `γ`, which crosses it once,
and the result is a complete system of `X'`. -/
def IsCircleExchange {F : BasedSurface} (X X' : Body F) (γ : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ (g : ℕ) (b b' : Fin g → SimpleClosedCurve (𝓡 2) F) (j : Fin g), b' j = γ ∧
    IsExchangeSystem (⊤ : Body F) X X' b b' ∧ (∀ i ≠ j, (b i).range = (b' i).range) ∧
      (b j).IsTransverse (b' j) ∧ ∃ x, (b j).range ∩ (b' j).range = {x}

/-- One circle of the second handlebody of `P` is exchanged for the circle `γ`, on a surface of
genus at least two, and no new relations between the two handlebodies arise. -/
structure SurgeryTheory.IsStep {C : Type u} [Category.{v} C] (T : SurgeryTheory C)
    {F : BasedSurface} (P Q : T.Pair F) (γ : SimpleClosedCurve (𝓡 2) F) : Prop where
  forth : T.UpperSurgery P Q
  back : T.UpperSurgery Q P
  lower_eq : T.lower Q = T.lower P
  exchange : IsCircleExchange (T.upper P) (T.upper Q) γ
  inf_windings_le : (T.lower P).windings ⊓ (T.upper Q).windings ≤ (T.upper P).windings
  exists_isOfType : ∃ g, 2 ≤ g ∧ Surface.IsOfType F g 0 0

/-- Closed curves act on the objects of a theory of surgeries. -/
structure LoopAction {C : Type u} [Category.{v} C] [Preadditive C] (T : SurgeryTheory C) where
  /-- The action of a first homology class, given by its pairing with classes of maps to the
  circle. -/
  act {F : BasedSurface} (P : T.Pair F) : (H1 F →ₗ[ℤ] ℤ) →+ End (T.obj P)
  act_lower {F : BasedSurface} (P : T.Pair F) {L : H1 F →ₗ[ℤ] ℤ} (h : L ∈ (T.lower P).windings) :
    act P L = 0
  act_upper {F : BasedSurface} (P : T.Pair F) {L : H1 F →ₗ[ℤ] ℤ} (h : L ∈ (T.upper P).windings) :
    act P L = 0
  act_mul_self {F : BasedSurface} (P : T.Pair F) (L : H1 F →ₗ[ℤ] ℤ) : act P L * act P L = 0
  act_comp_upperHom {F : BasedSurface} {P Q : T.Pair F} (h : T.UpperSurgery P Q)
    (L : H1 F →ₗ[ℤ] ℤ) : act P L ≫ T.upperHom h = T.upperHom h ≫ act Q L
  /-- A surgery there and back. -/
  forth_comp_back {F : BasedSurface} {P Q : T.Pair F} {γ : SimpleClosedCurve (𝓡 2) F}
    (h : T.IsStep P Q γ) : T.upperHom h.forth ≫ T.upperHom h.back = act P (degree (curveMap γ))
  /-- The surgeries that take away a sphere and put it back. -/
  isNeck {F : BasedSurface} (K : Cut F) (e : K.Dual) {P : T.Pair K.base}
    (h : T.UpperSurgery (T.sum K P) (T.bend K e P))
    (h' : T.UpperSurgery (T.bend K e P) (T.sum K P)) : IsNeck (T.upperHom h) (T.upperHom h')

end FurtherProofs.FloerNaturality

end
