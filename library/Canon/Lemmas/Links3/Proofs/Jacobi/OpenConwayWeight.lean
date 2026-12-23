import Canon.Lemmas.Jacobi.OneLoop.Conway
import Canon.Lemmas.MelvinMorton.SymbolValues

/-!
# The Alexander–Conway weight system on open diagrams

`Jacobi.openConwayWeight` is a state sum on open diagrams whose legs are placed on a circle in all
orders. The official weight system of the Alexander–Conway power series is the functional
`MelvinMorton.alexanderConwaySymbol` on closed diagrams over the rational numbers. The first is the
second after the symmetrization map; over other fields of characteristic zero its value on a
diagram is the same rational number.

## Main results

* `Published3.Links.openConwayWeight_eq_alexanderConwaySymbol`: over the rational numbers.
* `Published3.Links.openConwayWeight_of_eq_alexanderConwaySymbol`: on a diagram, over every field of
  characteristic zero.
-/

open Jacobi

namespace Published3.Links

/-- **The Alexander–Conway weight system on open diagrams** is the symbol of the Alexander–Conway
power series after the symmetrization map. -/
theorem openConwayWeight_eq_alexanderConwaySymbol :
    openConwayWeight ℚ = MelvinMorton.alexanderConwaySymbol ∘ₗ
      symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) := by
  rw [MelvinMorton.alexanderConwaySymbol_eq_conwayWeight]
  rfl

/-- The weight of an open diagram is the average, over the orders of its legs, of an integer. -/
theorem openConwayWeight_of_eq_sum (k : Type*) [Field k] [CharZero k] (D : TangleDiagram Unit) :
    openConwayWeight k (TangleSpace.of k _ D) = ((D.numLegs ()).factorial : k)⁻¹ *
      (((D.legs ()).permutations.map fun l => (D.setLegs () l).conwayState).sum : ℤ) := by
  refine (congrArg (conwayWeight k) (TangleSpace.lift_of _ _ _ _ _ _ D)).trans ?_
  rw [map_smul, map_list_sum, List.map_map, smul_eq_mul, Int.cast_list_sum, List.map_map]
  exact congrArg (fun f : _ → k => _ * (List.map f _).sum) (funext fun l => conwayWeight_of k _)

/-- Over every field of characteristic zero, the weight of an open diagram is the value of the
symbol of the Alexander–Conway power series on its symmetrization. -/
theorem openConwayWeight_of_eq_alexanderConwaySymbol (k : Type*) [Field k] [CharZero k]
    (D : TangleDiagram Unit) :
    openConwayWeight k (TangleSpace.of k _ D) =
      (MelvinMorton.alexanderConwaySymbol
        (symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (TangleSpace.of ℚ _ D)) : ℚ) := by
  rw [← LinearMap.comp_apply, ← openConwayWeight_eq_alexanderConwaySymbol,
    openConwayWeight_of_eq_sum, openConwayWeight_of_eq_sum, Rat.cast_mul, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_intCast]

end Published3.Links
