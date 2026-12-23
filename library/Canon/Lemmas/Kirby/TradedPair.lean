/-
Trades of dotted circles inside diagrams in the category of cobordisms with signatures.
-/
import Canon.Kirby.SignedCobordismCategory
import Canon.Lemmas.Kirby.SignatureBoundary

/-!
# A trade gives the same cobordism with signature

Trades pass into larger diagrams, so two 2-handlebodies that differ by a trade of a dotted unknot
around some strands for an undotted circle, inside any diagram, are one morphism of `3Cob^σ`.

## Main results

* `Kirby.signedBoundaryFunctor_map_eq_of_trade`.
-/

open CategoryTheory

namespace Kirby

open HandlebodyCat KirbyTangleCat KirbyDiagram

/-- Trades pass into larger diagrams. -/
theorem KirbyDiagram.TradeEquiv.fill {a b : ℕ} {f g : KirbyDiagram a b}
    (h : TradeEquiv f g) {A B : ℕ} (T : Context a b A B) :
    TradeEquiv (T.fill f) (T.fill g) := by
  induction T with
  | hole => exact h
  | compBelow u T ih => exact .comp_congr (.refl u) ih
  | compAbove T u ih => exact .comp_congr ih (.refl u)
  | tensorLeft u T ih => exact .tensor_congr (.refl u) ih
  | tensorRight T u ih => exact .tensor_congr ih (.refl u)

/-- Two handlebodies whose diagrams differ by a trade of a dotted unknot for an undotted circle
around the same strands are one cobordism with signature. -/
theorem signedBoundaryFunctor_map_eq_of_trade {X Y : HandlebodyCat} {W W' : X ⟶ Y} {n : ℕ}
    (T : Context n n (2 * X.genus) (2 * Y.genus)) (hW : tangle W = homMk (T.fill (ring n)))
    (hW' : tangle W' = homMk (T.fill (meridianCircle n))) :
    signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' := by
  refine CategoryTheory.Quotient.sound tradeRel ?_
  rw [tradeRel, hW, hW', tradeRel_homMk]
  exact (TradeEquiv.trade n).fill T

end Kirby
