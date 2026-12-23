/-
The spliced map near a broken trajectory is the official splice.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood
import Canon.Published2.Pregluing

/-!
# Splicing two trajectories

`FloerAnalysis.GLUB.splice` puts two maps of `(s, t)` together: the first, moved to the time `a`,
up to the middle between `a` and `b`, and then the second, moved to the time `b`.  This is
`Published2.Pregluing.splice`, for all maps and all times; the one is written for maps of two
variables and the other for maps on the product.
-/

namespace Published2.Links.Pregluing

variable {σ X : Type*}

/-- For all maps `f₁`, `f₂` and all times `a`, `b`, the map `FloerAnalysis.GLUB.splice f₁ f₂ a b`
of two variables is `Published2.Pregluing.splice`, as a map on the product. -/
theorem uncurry_splice (f₁ f₂ : σ → ℝ → X) (a b : ℝ) :
    Function.uncurry (FloerAnalysis.GLUB.splice f₁ f₂ a b) =
      Published2.Pregluing.splice a b (Function.uncurry f₁) (Function.uncurry f₂) :=
  rfl

end Published2.Links.Pregluing
