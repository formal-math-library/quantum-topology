import Canon.Lemmas.QuantumSchurWeyl.LabellingModule
import Canon.Published.Hecke.Normalisation

/-!
# The change of normalisation of the Hecke algebra

Over a field the isomorphism `HeckeAlgebraB.sqEquiv` from the Hecke algebra of type `A` with the
relation `(T - v) (T + v⁻¹) = 0` to the one with the relation `(T - v²) (T + 1) = 0` is the
isomorphism `Published.Hecke.normalisationEquiv`, which exists over every commutative ring.

## Main result

* `Published.Links.HeckeNormalisation.normalisationEquiv_eq`: the two isomorphisms are equal.
-/

open HeckeAlgebraB
open Published.Hecke (normalisationEquiv)

namespace Published.Links.HeckeNormalisation

/-- The isomorphism `Published.Hecke.normalisationEquiv` sends a generator to `v⁻¹` times the
generator. -/
theorem normalisationEquiv_T {R : Type*} [CommRing R] (v : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    normalisationEquiv v n (T _ _ i) = (↑v⁻¹ : R) • T _ _ i :=
  lift_T _ _ _ _ _ _ i

/-- For a nonzero element `v` of a field and every number of strands, the isomorphism
`Published.Hecke.normalisationEquiv` is `HeckeAlgebraB.sqEquiv`, followed by the identity of the
Hecke algebra whose parameters are written with `v * v` or with `v ^ 2`. -/
theorem normalisationEquiv_eq {k : Type*} [Field k] (v : kˣ) (n : ℕ) :
    normalisationEquiv v n = (sqEquiv v).trans (congrParam n (by rw [sq]) (sq (v : k)).symm) := by
  refine AlgEquiv.coe_toAlgHom_injective (algHom_ext _ _ fun i => ?_)
  refine (normalisationEquiv_T v i).trans ?_
  change _ = congrParam n _ _ (sqEquiv v (T _ _ i))
  rw [sqEquiv_T, map_smul, congrParam_apply_T]

end Published.Links.HeckeNormalisation
