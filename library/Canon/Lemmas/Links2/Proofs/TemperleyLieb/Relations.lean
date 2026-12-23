import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Published2.TemperleyLieb.Relations

/-!
# The Temperley–Lieb relations

The proofs state the Temperley–Lieb relations for the first terms of a sequence, the official
version states them for a finite family of elements.

## Main results

* `jonesForm_relations_iff`: the two versions agree.
-/

namespace Published2.Links.TemperleyLieb

/-- The first `N` terms of a sequence satisfy the Temperley–Lieb relations of the proofs exactly
when they satisfy the official ones, in every algebra and for every loop value. -/
theorem jonesForm_relations_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {δ : R}
    {a : ℕ → A} {N : ℕ} :
    TemperleyLiebB.JonesForm.Relations δ a N ↔
      Published2.TemperleyLieb.Relations δ fun i : Fin N => a i := by
  refine ⟨fun h => ⟨fun i => h.sq i i.isLt, fun i j hij => h.braid i j i.isLt j.isLt (by omega),
      fun i j hij => h.comm i j j.isLt hij⟩,
    fun h => ⟨fun i hi => h.mul_self ⟨i, hi⟩, fun i j hi hj hij => ?_, fun i j hj hij => ?_⟩⟩
  · exact h.mul_mul_self ⟨i, hi⟩ ⟨j, hj⟩ (by simp only; omega)
  · exact h.commute ⟨i, by omega⟩ ⟨j, hj⟩ hij

end Published2.Links.TemperleyLieb
