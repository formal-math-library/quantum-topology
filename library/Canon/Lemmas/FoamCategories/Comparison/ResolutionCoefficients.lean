/-
The coefficients of a step between the resolutions of a diagram.
-/
import Canon.Lemmas.FoamCategories.Comparison.StateDiagram

/-!
# The steps of the resolutions

Between two tuples of states that differ at one place, by one degree, the step of the resolutions
changes the member of the basis at that place alone: by the map of the crossing there, with the
sign of the degrees of the places before it.

* `FoamCat.ColouredKR.Place.delta_crossing_apply`: `δ` of a crossing between two states.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k P : Type} {colP : P → ℕ} [CommRing k] {N : ℕ}
  {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}

/-- **`δ` of a crossing between two states** is the map of the step, expanded. -/
theorem Place.delta_crossing_apply (C : Corners colP) {t t' : CrossingState C.1 C.2.1}
    (h : CrossingStep C.2.2.1 t t') (g : (Place.web k N (.inr C) t).Gen)
    (g' : (Place.web k N (.inr C) t').Gen) :
    (Place.factor N χ (.inr C)).δ ((Place.stateEquiv N χ (.inr C) t).symm g).1
        ((Place.stateEquiv N χ (.inr C) t').symm g').1 =
      expand (crossingWeb C.1 C.2.1 t') C.2.2.2.1 C.2.2.2.2
        (χ C.1 C.2.1 C.2.2.1 t t' (basisElement k (crossingWeb C.1 C.2.1 t) g)) g' := by
  classical
  show (Factor.ofCrossing N C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1 C.2.2.2.2).δ
    ⟨t, g⟩ ⟨t', g'⟩ = _
  dsimp only [Factor.δ, Factor.ofCrossing]
  refine (Finsupp.finsetSum_apply _ _ _).trans ?_
  rw [Finset.sum_eq_single t' (fun u _ hu => ?_) (by simp), if_pos h]
  · exact Finsupp.mapDomain_apply sigma_mk_injective _ _
  · split_ifs
    · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => hu (congrArg Sigma.fst hx)
    · simp

variable {m : ℕ} {q : Fin m → Place colP}

end FoamCat.ColouredKR

end
