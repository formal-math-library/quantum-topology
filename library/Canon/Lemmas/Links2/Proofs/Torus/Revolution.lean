/-
The torus about a round circle in the proof of Dehn's lemma is the torus of revolution.
-/
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.Torus
import Canon.Published2.Torus.Revolution

/-!
# The torus of revolution: the two equations agree

## Main results

* `Published2.Links.TorusOfRevolution.torusEq_eq_equation`
-/

namespace Published2.Links.TorusOfRevolution

/-- The equation of the torus at distance `ε` from the circle of radius `ρ`, in the proof of Dehn's
lemma, is the official defining function of the torus of revolution with the radii `ρ` and `ε`, for
all radii and at all points. -/
theorem torusEq_eq_equation :
    Canon.DehnLemma.torusEq = Published2.TorusOfRevolution.equation :=
  rfl

/-- The open annulus of the proof is the official torus less its outer circle. -/
theorem openAnnulus_eq (ρ ε : ℝ) :
    Canon.DehnLemma.openAnnulus ρ ε =
      {x | Published2.TorusOfRevolution.equation ρ ε x = 0} \
        {x | x 2 = 0 ∧ ρ < √(x 0 ^ 2 + x 1 ^ 2)} :=
  rfl

end Published2.Links.TorusOfRevolution
