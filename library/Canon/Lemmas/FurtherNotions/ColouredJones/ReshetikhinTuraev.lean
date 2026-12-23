/-
The coloured Jones polynomials read from the skein module are the invariants of Reshetikhin and
Turaev for quantum `sl₂`.
-/
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.FurtherNotions.ColouredJones.LinkValue
import Canon.Lemmas.FurtherNotions.ColouredJones.LongitudeValue
import Canon.Lemmas.QuantumInvariant.ColoredJonesValues
import Canon.Lemmas.Skein.PeripheralAction.Existence
import Canon.QuantumInvariant.ColoredJonesFunction
import Canon.Skein.PeripheralColouredJones

/-!
# The skein module and quantum `sl₂`

`Skein.IsColouredJones K A (n + 1) x` says that `x` is the coloured Jones polynomial of the knot
`K` for the dimension `n + 1`, read from the skein module of the complement of `K` at the parameter
`A`.  This file compares it with the invariant that Reshetikhin and Turaev construct from the
irreducible module of dimension `n + 1` of quantum `sl₂`.  The two agree, for the knot with framing
zero, when the root `s` of the quantum parameter `v = s ^ 2` is `A`, up to the sign `(-1) ^ n`.

The sign is that of the unknot: the skein module gives `(-1) ^ n [n + 1]`, and the quantum group
gives the quantum dimension `[n + 1]`.

## Main results

* `FurtherNotions.ColouredJones.isColouredJones_iff_eq_eval₂`: the coloured Jones polynomials of the
  skein module are the values at `T = A` of the coloured Jones function, up to sign.
* `FurtherNotions.ColouredJones.isColouredJones_iff_isLinkValue`: the two invariants agree over a field,
  when `A` is not a root of unity.
* `FurtherNotions.ColouredJones.isColouredJones_iff_of_isColoredJonesFunction`: over any commutative
  ring, the first is a value of the Laurent polynomial that the second determines.
-/

open Metric LaurentPolynomial QuantumGroup QuantumInvariant CartanDatum ColoredJones
open scoped Manifold

noncomputable section

namespace FurtherNotions.ColouredJones

/-- **The coloured Jones polynomials read from the skein module** are the values at `T = A` of the
coloured Jones function of the knot, up to the sign `(-1) ^ n` in the colour `n + 1`. -/
theorem isColouredJones_iff_eq_eval₂
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {J : ℤ → ℤ[T;T⁻¹]}
    (hJ : IsJonesFunction K J) {R : Type*} [CommRing R] (A : Rˣ) (n : ℕ) (x : R) :
    Skein.IsColouredJones K A (n + 1) x ↔
      x = (-1) ^ n * eval₂ (Int.castRingHom R) A (J (n + 1)) := by
  rw [Skein.IsColouredJones, Nat.cast_succ, add_sub_cancel_right]
  constructor
  · rintro ⟨ρ, hρ, hx⟩
    exact (inclusion_peripheralAction_eq_smul_iff hJ hρ n x).1 hx
  · intro hx
    obtain ⟨ρ, hρ⟩ := Skein.exists_isKnotPeripheralAction K R A
    exact ⟨ρ, hρ, (inclusion_peripheralAction_eq_smul_iff hJ hρ n x).2 hx⟩

/-- **The coloured Jones polynomials of the skein module are the invariants of Reshetikhin and
Turaev for quantum `sl₂`.**  Let `A` be a unit of a field that is not a root of unity.  Then `x` is
the coloured Jones polynomial of the knot `K` for the dimension `n + 1`, read from the skein module
of the complement, exactly when `(-1) ^ n * x` is the quantum invariant of `K` with framing zero,
coloured by the irreducible module of dimension `n + 1` of the quantum group with `s = A`, that is
with the parameter `v = A ^ 2`. -/
theorem isColouredJones_iff_isLinkValue {F : Type*} [Field F] {A : Fˣ} (hA : ¬ IsOfFinOrder A)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) (x : F) :
    Skein.IsColouredJones K A (n + 1) x ↔
      IsLinkValue (typeA 1) A
        (⟨K, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => (n : ℤ)) ((-1) ^ n * x) := by
  obtain ⟨K₀, hK⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  have hJ := isJonesFunction_wordFunction (R := ℤ) hK hw
  have hsq : (-1 : F) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [isColouredJones_iff_eq_eval₂ hJ, isLinkValue_iff_eq_eval₂ hJ hA]
  constructor
  · rintro rfl
    rw [← mul_assoc, hsq, one_mul]
  · intro h
    rw [← h, ← mul_assoc, hsq, one_mul]

/-- Over any commutative ring, the coloured Jones polynomials read from the skein module are the
values at `T = A` of the Laurent polynomials that the invariant of Reshetikhin and Turaev for
quantum `sl₂` attaches to the knot, up to the sign `(-1) ^ n` for the dimension `n + 1`. -/
theorem isColouredJones_iff_of_isColoredJonesFunction
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]}
    (hJ : QuantumInvariant.IsColoredJonesFunction (typeA 1) K₀ J) {R : Type*} [CommRing R]
    (A : Rˣ) (n : ℕ) (x : R) :
    Skein.IsColouredJones K₀.toSphere A (n + 1) x ↔
      x = (-1) ^ n * eval₂ (Int.castRingHom R) A (J fun _ => n) := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  have hK := isJonesFunction_wordFunction (R := ℤ) (Knot.Link.IsotopicB.refl K₀.toSphere) hw
  rw [isColouredJones_iff_eq_eval₂ hK, eval₂_ratFuncX_injective
    ((isLinkValue_iff_eq_eval₂ hK not_isOfFinOrder_ratFuncX n _).1 (hJ.2 fun _ => n))]

end FurtherNotions.ColouredJones
