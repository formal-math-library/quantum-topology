import Canon.Lemmas.Lie.ClassicalRMatrix.CartanForm
import Canon.Lemmas.Lie.ClassicalRMatrix.Transport

/-!
# Isometric Belavin–Drinfeld triples

A Belavin–Drinfeld triple `LieAlgebra.BelavinDrinfeldTriple` keeps the inner products of simple
roots for a given form, and `LieAlgebra.BelavinDrinfeldTriple.IsIsometric` says that it keeps those
for the Killing form.

## Main results

* `Published.Links.IsometricTriple.isIsometric_iff`: the second condition makes the same bijection a
  triple for the Killing form.
-/

open LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld Module

namespace Published.Links.IsometricTriple

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H g] {base : (rootSystem H).Base}
  {Φ : LinearMap.BilinForm K (Dual K H)}

/-- The bijection of a triple `T` for any form satisfies
`LieAlgebra.BelavinDrinfeldTriple.IsIsometric` exactly when it is also the bijection of a triple
`LieAlgebra.BelavinDrinfeldTriple` for the form that the Killing form induces on the dual of the
Cartan subalgebra. -/
theorem isIsometric_iff (T : BelavinDrinfeldTriple Φ (simpleRoot base)) :
    T.IsIsometric ↔
      ∃ (T' : BelavinDrinfeldTriple (H.dualForm (killingForm K g)) (simpleRoot base))
        (h : T'.source = T.source),
        ∀ i : T'.source, (T'.map i : base.support) = T.map ⟨i, h.le i.2⟩ := by
  have h (μ ν : Dual K H) : H.dualForm (killingForm K g) μ ν = μ ((cartanEquivDual H).symm ν) := by
    rw [dualForm_eq_mul one_ne_zero fun x y => (one_mul _).symm, inv_one, one_mul]
  refine ⟨fun hT => ⟨⟨T.source, T.target, T.map, fun i j => ?_, T.nilpotent⟩, rfl, fun _ => rfl⟩,
    ?_⟩
  · rw [h, h, hT]
  · rintro ⟨T', hs, hm⟩ i j
    have := T'.form_map ⟨i, hs.ge i.2⟩ ⟨j, hs.ge j.2⟩
    rwa [hm, hm, h, h] at this

end Published.Links.IsometricTriple
