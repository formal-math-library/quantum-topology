import Canon.Lemmas.Diagram.QuandleColouring
import Canon.Published2.SymmetricQuandle.Colouring

/-!
# Colourings of diagrams by symmetric quandles

The proof that Fox colourings do not see mutations, but colourings by quandles with a good
involution can, has its own good involutions, its own rule at a crossing and its own number of
colourings. They agree with the official notions for all quandles and all link diagrams.

## Main results

* `Published2.Links.Diagram.goodInvolutionEquiv`: the good involutions agree.
* `Published2.Links.Diagram.colouringEquiv`: the colourings are the families of elements, one for
  each dart, that obey the rule at every dart, with free elements for the components without
  crossings.
* `Published2.Links.Diagram.numQuandleColourings_eq`: the numbers of colourings agree.
-/

namespace Published2.Links.Diagram

open _root_.Diagram

variable {R : Type*} [Quandle R]

/-- **Good involutions agree**, for all quandles: the two structures have the same map and the same
laws. -/
def goodInvolutionEquiv : Quandle.GoodInvolution R ≃ SymmetricQuandle.GoodInvolution R where
  toFun ρ := ⟨ρ.inv, ρ.inv_inv, fun x y => (ρ.act_inv y x).symm, fun x y => ρ.inv_act y x⟩
  invFun ρ := ⟨ρ, ρ.involutive, fun h x => (ρ.map_act x h).symm, fun h x => ρ.act_map x h⟩

variable (ρ : Quandle.GoodInvolution R) (D : PD)

/-- **Colourings agree**, for all link diagrams: a colouring is a family of elements of the quandle,
one for each dart, which the involution exchanges along every arc and which obeys the rule
`Diagram.PD.QuandleRule` at every dart, with any elements for the components without crossings. -/
def colouringEquiv : SymmetricQuandle.Colouring D (goodInvolutionEquiv ρ) ≃
    {κ : D.Dart → R // (∀ d, κ (D.edge d) = ρ.inv (κ d)) ∧ ∀ d, D.QuandleRule ρ κ d} ×
      (Fin D.loops → R) where
  toFun κ := ⟨⟨κ.dart, κ.dart_edge, fun d => ⟨κ.dart_over d, κ.dart_under d⟩⟩, κ.loop⟩
  invFun κ := ⟨κ.1.1, κ.2, κ.1.2.1, fun d => (κ.1.2.2 d).1, fun d => (κ.1.2.2 d).2⟩

/-- **Numbers of colourings agree**, for all link diagrams and all quandles. -/
theorem numQuandleColourings_eq :
    D.numQuandleColourings ρ = SymmetricQuandle.numColourings D (goodInvolutionEquiv ρ) := by
  rw [SymmetricQuandle.numColourings, Nat.card_congr (colouringEquiv ρ D), Nat.card_prod,
    Nat.card_fun, Nat.card_fin, PD.numQuandleColourings]

end Published2.Links.Diagram
