import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.ModelField
import Canon.Published2.BirthDeath.SaddleNode

/-!
# The linearisable field of a birth

The field `((u² - 1) / 2, s₁ v₁, …, sₙ vₙ)`, which the proofs use near the two critical points that
are born, is the member of the standard unfolding of a saddle-node with `a = 1 / 2` and
`μ = -1 / 2`. It has the two zeros `(±1, 0)`.

## Main result

* `Published2.Links.BirthDeath.axisField_eq`
-/

namespace Published2.Links.BirthDeath

/-- **The linearisable field of a birth is a member of the standard unfolding of a saddle-node.** -/
theorem axisField_eq {n : ℕ} (s : Fin n → ℝ) :
    HandleCalculus.BirthModel.axisField s =
      Published2.BirthDeath.saddleNodeField (1 / 2) (-1 / 2) s := by
  funext p
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Published2.BirthDeath.saddleNodeField]
    ring
  · simp [Published2.BirthDeath.saddleNodeField]

end Published2.Links.BirthDeath
