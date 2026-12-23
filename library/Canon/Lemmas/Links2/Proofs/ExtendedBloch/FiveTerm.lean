import Canon.Lemmas.ExtendedBloch.Decorated.Values
import Canon.RingTheory.KTheory.FlattenedBloch

/-!
# Lifted five-term relations of flattened tetrahedra

A lifted five-term configuration consists of five flattenings `(z; p, q)`.  The official notion
takes the five flattenings; the notion of the proofs takes five complex numbers and five pairs of
integers.  They agree: the conditions force the five complex numbers to be shapes.

## Main results

* `isFiveTerm_iff`: `DecoratedSimplex.IsFiveTerm` of five shapes and ten integers is
  `FlattenedBloch.IsLiftedFiveTerm` of the five flattenings.
* `isFiveTerm_iff_exists`: the same for any five complex numbers.
-/

open FlattenedBloch

namespace Published2.Links.ExtendedBloch

/-- Five flattenings form a lifted five-term configuration exactly when their shapes and integers
do. -/
theorem isFiveTerm_iff (F : Fin 5 → Flattening) :
    DecoratedSimplex.IsFiveTerm (fun i => (F i).z.1) (fun i => (F i).p) (fun i => (F i).q) ↔
      IsLiftedFiveTerm F :=
  Iff.rfl

/-- The five complex numbers of a lifted five-term relation are not `0` or `1`. -/
theorem isShape_of_isFiveTerm {x : Fin 5 → ℂ} {p q : Fin 5 → ℤ}
    (h : DecoratedSimplex.IsFiveTerm x p q) (i : Fin 5) : x i ≠ 0 ∧ x i ≠ 1 := by
  obtain ⟨⟨a, b, ha₀, ha₁, hb₀, hb₁, hab, hx⟩, -⟩ := h
  have ha : 1 - a ≠ 0 := sub_ne_zero.2 ha₁.symm
  have hb : 1 - b ≠ 0 := sub_ne_zero.2 hb₁.symm
  have ha' : 1 - a⁻¹ ≠ 0 := sub_ne_zero.2 (by simpa [eq_comm] using ha₁)
  have hb' : 1 - b⁻¹ ≠ 0 := sub_ne_zero.2 (by simpa [eq_comm] using hb₁)
  rw [hx]
  fin_cases i <;> simp [ha₀, ha₁, hb₀, hb₁, ha, hb, ha', hb', div_eq_one_iff_eq, hab, hab.symm]

/-- Five complex numbers and five pairs of integers satisfy the lifted five-term relation exactly
when they are the shapes and the integers of a lifted five-term configuration. -/
theorem isFiveTerm_iff_exists (x : Fin 5 → ℂ) (p q : Fin 5 → ℤ) :
    DecoratedSimplex.IsFiveTerm x p q ↔
      ∃ F, IsLiftedFiveTerm F ∧ ∀ i, (F i).z.1 = x i ∧ (F i).p = p i ∧ (F i).q = q i := by
  constructor
  · intro h
    exact ⟨fun i => ⟨⟨x i, isShape_of_isFiveTerm h i⟩, p i, q i⟩, h, fun i => ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨F, hF, h⟩
    obtain rfl : (fun i => (F i).z.1) = x := funext fun i => (h i).1
    obtain rfl : (fun i => (F i).p) = p := funext fun i => (h i).2.1
    obtain rfl : (fun i => (F i).q) = q := funext fun i => (h i).2.2
    exact hF

end Published2.Links.ExtendedBloch
