/-
The operations of free loops determine the other transferred operations.
-/
import Canon.GoldmanTuraev.Expansion
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.CarriedOperations

/-!
# The operations of free loops determine the others

An expansion carries all operations of loops as soon as it carries the bracket and the framed
cobracket of free loops.

## Main results

* `GoldmanTuraev.carriesOperations_iff`: the bracket and the framed cobracket suffice.
-/

noncomputable section

namespace GoldmanTuraev

open FurtherTheory KV

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
  {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
  {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}

/-- An expansion carries the operations of loops to `B` and `D` if it carries the bracket to `B` and
the framed cobracket to `D`: the other operations, which are Turaev's cobracket, the double bracket
and the self-intersection map, are then transferred as well. -/
theorem carriesOperations_iff :
    (CarriesBracket γ θ f B ∧ CarriesFramedCobracket γ θ f D ∧ CarriesTuraevCobracket γ θ f D ∧
      (∃! κθ, CarriesDoubleBracket θ κθ) ∧ (∃! μθ, CarriesSelfIntersectionMap θ μθ)) ↔
      CarriesBracket γ θ f B ∧ CarriesFramedCobracket γ θ f D :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h =>
    ⟨h.1, h.2, carriesTuraevCobracket_of_framed h.2,
      existsUnique_carriesDoubleBracket h.1.1.2.1 (coeff_of_isGroupLikeExpansion h.1.1),
      existsUnique_carriesSelfIntersectionMap h.1.1.2.1 (coeff_of_isGroupLikeExpansion h.1.1)⟩⟩

end GoldmanTuraev

end
