/-
The invariant of Reshetikhin and Turaev of a knot coloured by an irreducible module of quantum
`sl₂`.
-/
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.Homfly.SymmetricColoured.KnotValue
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.FurtherNotions.ColouredJones.WeylBraiding
import Canon.Lemmas.QuantumInvariant.Sl2AdjointHopf

/-!
# The quantum `sl₂` invariant of a knot

The invariant of Reshetikhin and Turaev of a knot, coloured by the irreducible module of dimension
`n + 1` of quantum `sl₂`, is a value of the coloured Jones function of the knot at `n + 1`.  The
knot has framing zero, and the module is that of the quantum group with a root `s` of the parameter
that is not a root of unity.

## Main results

* `FurtherNotions.ColouredJones.isLinkValue_iff_eq_eval₂`: the invariant is the value at `T = s`.
-/

open Metric LaurentPolynomial QuantumGroup QuantumInvariant CartanDatum ColoredJones
open scoped Manifold

noncomputable section

namespace FurtherNotions.ColouredJones

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {J : ℤ → ℤ[T;T⁻¹]}

/-- The value at `T = s` of the function of a braid word is the value at `T = s⁻¹` of the
coloured Jones polynomial of the word. -/
theorem eval₂_wordFunction {R : Type*} [CommRing R] (s : Rˣ) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) (n : ℕ) :
    eval₂ (Int.castRingHom R) s (wordFunction ℤ m w ((n : ℤ) + 1)) =
      eval₂ (Int.castRingHom R) s⁻¹ (unnormalized (n + 1) m w) := by
  rw [wordFunction_natCast_add_one, eval₂_invert]

/-- **The invariant of Reshetikhin and Turaev for quantum `sl₂`**: the value of a knot with framing
zero, coloured by the irreducible module of highest weight `n`, is the value at `T = s` of the
coloured Jones function of the knot at `n + 1`. -/
theorem isLinkValue_iff_eq_eval₂ (hJ : IsJonesFunction K J) {F : Type*} [Field F] {s : Fˣ}
    (hs : ¬ IsOfFinOrder s) (n : ℕ) (x : F) :
    IsLinkValue (typeA 1) s
        (⟨K, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => (n : ℤ)) x ↔
      x = eval₂ (Int.castRingHom F) s (J (n + 1)) := by
  set L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ⟨K, fun _ => 0⟩
  have key : ∀ y, IsLinkValue (typeA 1) s L (fun _ _ => (n : ℤ)) y →
      y = eval₂ (Int.castRingHom F) s (J (n + 1)) := fun y hy => by
    obtain ⟨k, u, e, hk, hfc, hcyc, hu⟩ := Homfly.SymColour.exists_word_of_framing_eq_zero L rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hs4 : (s : F) ^ 4 ≠ 1 := fun h => hs (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num,
      Units.ext (by rwa [Units.val_pow_eq_pow_val, Units.val_one])⟩)
    obtain ⟨f, L₀, hcb, hiso, -, -⟩ := id hfc
    have hE : wordExponent u = 0 := by rw [wordExponent_eq_exponentSum]; exact hu
    rw [Homfly.SymColour.isLinkValue_eq_wordTrace hfc hcyc hy (weylRep s n hs4)
        (isHighestWeightSum_weylRep s hs4 hs n) isLongestWord_typeA_one,
      wordTrace_weylRep s n hs4 (pow_index_pow_ne_one _ s (isFiniteType_typeA 1) hs),
      hJ.eq_wordFunction hiso ⟨u, L₀, rfl, ⟨f, hcb⟩, Knot.Link.IsotopicB.refl _⟩,
      eval₂_wordFunction, unnormalized, hE, mul_zero, T_zero, one_mul]
  refine ⟨key x, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := exists_isLinkValue (typeA 1) s (isFiniteType_typeA 1) hs L (fun _ _ => (n : ℤ))
    fun _ _ => Int.natCast_nonneg n
  exact key y hy ▸ hy

end FurtherNotions.ColouredJones
