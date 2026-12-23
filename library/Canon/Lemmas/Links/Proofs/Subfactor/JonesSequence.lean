import Canon.Lemmas.Subfactor.MarkovSequence
import Canon.Published.Subfactor.JonesSequence

/-!
# Sequences of Jones projections

The relations of a sequence of Jones projections with a parameter `τ` are stated twice in the
library: as `Subfactor.MarkovSequence.IsJonesSequence`, for a complex algebra and a real parameter,
and as `Published.Subfactor.IsJonesSequence`, for an algebra over any commutative ring. For complex
algebras and real parameters the same sequences satisfy both.

## Main results

* `Published.Links.JonesSequence.isJonesSequence_iff`: the two conditions are equivalent.
-/

namespace Published.Links.JonesSequence

/-- For a sequence `e` of elements of a complex algebra and a real parameter `τ`, the relations
`Subfactor.MarkovSequence.IsJonesSequence` hold exactly when the relations
`Published.Subfactor.IsJonesSequence` hold with the complex number `τ` as parameter. -/
theorem isJonesSequence_iff {A : Type*} [Ring A] [Algebra ℂ A] (e : ℕ → A) (τ : ℝ) :
    _root_.Subfactor.MarkovSequence.IsJonesSequence e τ ↔
      Published.Subfactor.IsJonesSequence (τ : ℂ) e :=
  ⟨fun h => ⟨h.idem, h.mul_succ_mul, h.succ_mul_mul, h.comm⟩,
    fun h => ⟨h.isIdempotentElem, h.mul_succ_mul, h.succ_mul_mul, h.commute⟩⟩

end Published.Links.JonesSequence
