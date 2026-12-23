/-
Parameters of strands on diagrams with the same crossings.
-/
import Canon.Lemmas.Diagram.FlatSpots
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StrandParameters

/-!
# Parameters of strands and straight spots

The parameters of the strands of a framed tangle diagram on a plane diagram are parameters on every
plane diagram that agrees with it at the crossings.

## Main definitions

* `FoamCat.StrandParameters.ofAgreesAtCrossings`: the same parameters.
-/

open Diagram

noncomputable section

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []} {D D' : PlaneDiagram r} {δ : ℝ}

/-- Diagrams that agree at their crossings have the same parameters of crossings. -/
theorem _root_.Diagram.PlaneDiagram.AgreesAtCrossings.isCrossingParam_iff
    (h : D.AgreesAtCrossings D') {i j : Fin r} {a b : ℝ} :
    D'.IsCrossingParam i j a b ↔ D.IsCrossingParam i j a b :=
  ⟨fun e => ⟨(h.eq_iff i j a b e.2).1 e.1, e.2⟩, fun e => ⟨(h.eq_iff i j a b e.2).2 e.1, e.2⟩⟩

/-- **The parameters of the strands** on a diagram that agrees with `D` at the crossings. -/
def StrandParameters.ofAgreesAtCrossings (P : StrandParameters T D δ) (h : D.AgreesAtCrossings D') :
    StrandParameters T D' δ where
  place := P.place
  cross := P.cross
  left := P.left
  right := P.right
  cap := P.cap
  cup := P.cup
  crossing j p x y o q hj := by
    have hb : ∀ {i a θ b}, IsBeside D δ i a θ b → IsBeside D' δ i a θ b := fun {i a θ b} hb => by
      simpa only [IsBeside, IsClear, h.isCrossingParam_iff] using hb
    obtain ⟨i, i', hx, hy, hc, hs, ho, h1, h2, h3, h4⟩ := P.crossing j p x y o q hj
    refine ⟨i, i', hx, hy, h.isCrossingParam_iff.2 hc, ?_, ho.trans (h.isOver_iff _ _).symm,
      hb h1, hb h2, hb h3, hb h4⟩
    rwa [(h.eventuallyEq _ _ _ _ hc.2 hc.1).deriv_eq,
      (h.eventuallyEq _ _ _ _ hc.symm.2 hc.symm.1).deriv_eq]
  clear j s i up hs i' a b hab := P.clear j s i up hs i' a b (h.isCrossingParam_iff.1 hab)
  existsUnique i i' a b hab := by
    have hab := h.isCrossingParam_iff.1 hab
    obtain ⟨j, ⟨p, x, y, o, q, i₁, hj, hx, he⟩, hu⟩ := P.existsUnique i i' a b hab
    have key : ∀ {j p x y o q i₁}, T.layers[j]? = some (p, .inr (.inr (.inr (x, y, o))), q) →
        x.1 = some i₁ → (D' i₁ (P.cross j).1 = D' i a ↔ D i₁ (P.cross j).1 = D i a) :=
      fun {j p x y o q i₁} hj hx => by
        obtain ⟨i₂, i', hx', -, hc, -⟩ := P.crossing j p x y o q hj
        obtain rfl : i₁ = i₂ := Option.some_injective _ (hx.symm.trans hx')
        rw [(h.eventuallyEq _ _ _ _ hc.2 hc.1).self_of_nhds,
          (h.eventuallyEq _ _ _ _ hab.2 hab.1).self_of_nhds]
    refine ⟨j, ⟨p, x, y, o, q, i₁, hj, hx, (key hj hx).2 he⟩, ?_⟩
    rintro j' ⟨p, x, y, o, q, i₁, hj, hx, he⟩
    exact hu j' ⟨p, x, y, o, q, i₁, hj, hx, (key hj hx).1 he⟩

end FoamCat

end
