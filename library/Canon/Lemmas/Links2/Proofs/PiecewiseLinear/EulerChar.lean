/-
The Euler characteristic of a polyhedron by its faces: the notion of the proofs and the official
one.
-/
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The Euler characteristic of a polyhedron

`Canon.HasPLEulerChar A χ` says that the set `A` is the space of a finite simplicial complex whose
faces, counted with signs, give `χ`.  The official `Geometry.SimplicialComplex.eulerChar` is this
count for a given complex, and `AlgebraicTopology.eulerCharacteristic` is the alternating sum of the
Betti numbers.

## Main results

* `Published2.Links.PLEulerChar.hasPLEulerChar_iff`: the counts of the faces agree.
* `Published2.Links.PLEulerChar.hasPLEulerChar_iff_eulerCharacteristic`: the number does not depend
  on the complex, and is the Euler characteristic of the polyhedron.
-/

open Geometry

namespace Published2.Links.PLEulerChar

/-- The official Euler characteristic of a finite complex is the alternating count of its faces. -/
private theorem eulerChar_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) : K.eulerChar = ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card + 1) := by
  rw [SimplicialComplex.eulerChar, ← finsum_mem_eq_finite_toFinset_sum _ hK,
    ← finsum_set_coe_eq_finsum_mem]

/-- The two signs of a face are the same. -/
private theorem sum_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) : ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) =
      ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card + 1) :=
  Finset.sum_congr rfl fun s hs => by
    have := (K.nonempty_of_mem_faces (hK.mem_toFinset.1 hs)).card_pos
    rw [show s.card + 1 = s.card - 1 + 2 by omega, pow_add, neg_one_sq, mul_one]

/-- **The counts of the faces agree.**  A set has the number `χ` as its Euler characteristic in the
sense of the proofs if and only if it is the space of a finite complex whose official Euler
characteristic is `χ`. -/
theorem hasPLEulerChar_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    {χ : ℤ} : Canon.HasPLEulerChar A χ ↔
      ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = A ∧ K.eulerChar = χ := by
  constructor
  · rintro ⟨K, hK, hA, hχ⟩
    exact ⟨K, hK, hA, by rw [eulerChar_eq K hK, ← sum_eq K hK, hχ]⟩
  · rintro ⟨K, hK, hA, hχ⟩
    exact ⟨K, hK, hA, by rw [sum_eq K hK, ← eulerChar_eq K hK, hχ]⟩

/-- The number is the Euler characteristic of the polyhedron: a set has it if and only if the set is
the space of a finite complex and the alternating sum of its Betti numbers is this number. -/
theorem hasPLEulerChar_iff_eulerCharacteristic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {χ : ℤ} : Canon.HasPLEulerChar A χ ↔
      (∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = A) ∧
        AlgebraicTopology.eulerCharacteristic A = χ := by
  have key : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      AlgebraicTopology.eulerCharacteristic K.space = K.eulerChar := fun K hK => by
    obtain ⟨-, -, h⟩ := K.exists_isHomologyFinite_and_eulerCharacteristic_space hK
    rw [h, eulerChar_eq K hK]
  rw [hasPLEulerChar_iff]
  constructor
  · rintro ⟨K, hK, rfl, rfl⟩
    exact ⟨⟨K, hK, rfl⟩, key K hK⟩
  · rintro ⟨⟨K, hK, rfl⟩, rfl⟩
    exact ⟨K, hK, rfl, (key K hK).symm⟩

end Published2.Links.PLEulerChar
