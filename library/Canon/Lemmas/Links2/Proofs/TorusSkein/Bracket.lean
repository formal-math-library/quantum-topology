import Canon.Lemmas.SkeinStructure.TorusSkein.Relations
import Canon.Published2.TorusBracket

/-!
# The commutation relation of the skein algebra of the torus

## Main results

* `Published2.Links.TorusSkein.satisfiesBracket_iff`
-/

namespace Published2.Links.TorusSkein

/-- The commutation relation of two vectors in the proofs, `SkeinStructure.SatisfiesBracket`, is the
official one, `Published2.SatisfiesBracket`. -/
theorem satisfiesBracket_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] (s : Kˣ)
    (P : ℤ × ℤ → A) (x y : ℤ × ℤ) :
    SkeinStructure.SatisfiesBracket s P x y ↔ Published2.SatisfiesBracket s P x y :=
  Iff.rfl

end Published2.Links.TorusSkein
