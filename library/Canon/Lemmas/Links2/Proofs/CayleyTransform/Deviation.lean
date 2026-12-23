import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Canon.Published2.CayleyTransform

/-!
# The deviation of a complex structure from multiplication by `i`

`FloerAnalysis.Scaling.deviation` measures how far a real endomorphism of a complex vector space is
from multiplication by `i`. It is the Cayley transform `Published2.CayleyTransform.cayley` relative
to this multiplication, in the ring of continuous real endomorphisms.
-/

namespace Published2.Links.CayleyTransform

open FloerAnalysis.Scaling Published2.CayleyTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The deviation of an endomorphism from multiplication by `i` is its Cayley transform** relative
to this multiplication, for every endomorphism. -/
theorem deviation_eq_cayley (J : E →L[ℝ] E) : deviation J = cayley (mulI E) J :=
  rfl

/-- **The endomorphism with a given deviation is the inverse Cayley transform** of it, for every
deviation. -/
theorem ofDeviation_eq_inverseCayley (μ : E →L[ℝ] E) :
    ofDeviation μ = inverseCayley (mulI E) μ :=
  rfl

end Published2.Links.CayleyTransform
