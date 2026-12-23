import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Wenzl
import Canon.Published2.TemperleyLieb.Relations

/-!
# The Temperley–Lieb relations in Wenzl's recursion

Wenzl's recursion for the Jones–Wenzl projectors is carried out for any sequence of elements of an
algebra whose first terms satisfy the Temperley–Lieb relations. These are the official relations of
the finite family of the first terms.
-/

namespace Published2.Links.TemperleyLieb

/-- In every algebra and for every loop value, the first `N` terms of a sequence satisfy the
relations of the proofs exactly if they satisfy the official Temperley–Lieb relations. -/
theorem isTLFamily_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {δ : R} {N : ℕ}
    {e : ℕ → A} : Canon.TemperleyLieb.IsTLFamily δ N e ↔
      Published2.TemperleyLieb.Relations δ fun i : Fin N => e i := by
  refine ⟨fun h =>
      ⟨fun i => h.sq i i.isLt, fun i j hij => ?_, fun i j hij => h.comm i j hij j.isLt⟩,
    fun h => ⟨fun i hi => h.mul_self ⟨i, hi⟩,
      fun i hi => h.mul_mul_self ⟨i, by omega⟩ ⟨i + 1, hi⟩ (.inl rfl),
      fun i hi => h.mul_mul_self ⟨i + 1, hi⟩ ⟨i, by omega⟩ (.inr rfl),
      fun i j hij hj => h.commute ⟨i, by omega⟩ ⟨j, hj⟩ hij⟩⟩
  rcases hij with hij | hij
  · exact hij ▸ h.up i (hij ▸ j.isLt)
  · exact hij ▸ h.down j (hij ▸ i.isLt)

end Published2.Links.TemperleyLieb
