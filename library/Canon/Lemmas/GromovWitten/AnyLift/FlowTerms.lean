/-
The change of an amplitude with marked points in the weights of the torus.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Gatherings
import Canon.Lemmas.GromovWitten.AnyLift.Marks
import Canon.Lemmas.GromovWitten.AnyLift.SeriesDerivation
import Mathlib.NumberTheory.Bernoulli

/-!
# The flow of amplitudes in the weights

A derivation of the weights inserts Chern characters of the Hodge bundle, and by Mumford's formula
one such character is one marked point more, one marked point raised, or two marked points more on
one curve or on two.  For a connected vertex the two curves give a product.  In the sum over all
gatherings they are one of the gatherings, so there the formula is linear.

## Main definitions

* `GromovWitten.AnyLift.characterTerm`: one Chern character, over given terms for two points more.
* `GromovWitten.AnyLift.vertexFlow`: the derivative of a connected vertex.
* `GromovWitten.AnyLift.amplitudeFlow`: the same for all gatherings.

## Main results

* `GromovWitten.AnyLift.splitMul_vertexFlow`: **from one vertex to all gatherings.**
-/

noncomputable section

open Finset GraphSum SplitProduct TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K]

/-- A flag as it is, and a marked point with its power raised by `l`. -/
def raiseMark (l : ℕ) : (Fin 3 × ℕ) ⊕ ℕ → (Fin 3 × ℕ) ⊕ ℕ :=
  Sum.map id (· + l)

/-- The factor of a flag or a marked point in the insertion of a Chern character of degree `l`. -/
def raiseFactor (w : Fin 3 → K) (l : ℕ) : (Fin 3 × ℕ) ⊕ ℕ → K :=
  Sum.elim (fun p => flagParameter w p ^ l) fun _ => 1

/-- The insertion of `ch_{2p+1}` into a function of flags and marked points, without its Bernoulli
factor, `Q` being the terms with two points more. -/
def characterTerm (w : Fin 3 → K) (p : ℕ) (Φ : Multiset ((Fin 3 × ℕ) ⊕ ℕ) → LaurentSeries K)
    (Q : ℕ → ℕ → LaurentSeries K) (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : LaurentSeries K :=
  HahnSeries.single (-1) (∏ i, w i)⁻¹ * Φ (.inr (2 * p + 2) ::ₘ M) -
    (M.map fun y => HahnSeries.C (raiseFactor w (2 * p + 1) y) *
      Φ (raiseMark (2 * p + 1) y ::ₘ M.erase y)).sum -
    HahnSeries.C (2 * ∏ i, w i)⁻¹ * ∑ a ∈ range (2 * p + 1), (-1) ^ a * Q a (2 * p - a)

/-- The terms of the derivative: the Chern characters up to `N` and the power of the weights. -/
def flowTerms [Algebra ℚ K] (D : Derivation ℚ K K) (w : Fin 3 → K) (N : ℕ)
    (Φ : Multiset ((Fin 3 × ℕ) ⊕ ℕ) → LaurentSeries K) (Q : ℕ → ℕ → LaurentSeries K)
    (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : LaurentSeries K :=
  ∑ p ∈ range N, HahnSeries.C (algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
      ∑ i, D (w i) / w i ^ (2 * p + 2)) * characterTerm w p Φ Q M +
    HahnSeries.C (∑ i, D (w i) / w i) *
      (HahnSeries.single (-1) (2 * ∏ i, w i)⁻¹ * Φ (.inr 1 ::ₘ M) +
        HahnSeries.C ((M.card : K) / 2) * Φ M)

variable [Algebra ℚ K]

/-- **The derivative of a connected vertex** in the weights, up to the Chern character `N`. -/
def vertexFlow (D : Derivation ℚ K K) (w : Fin 3 → K) (N : ℕ) (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    LaurentSeries K :=
  flowTerms D w N (markedSeries w) (fun a b => markedSeries w (.inr a ::ₘ .inr b ::ₘ M) +
    splitMul (fun S => markedSeries w (.inr a ::ₘ S)) (fun S => markedSeries w (.inr b ::ₘ S)) M) M

/-- **The derivative of the sum over all gatherings** in the weights, up to the Chern character `N`
and the terms without flags and marked points. -/
def amplitudeFlow (D : Derivation ℚ K K) (w : Fin 3 → K) (N : ℕ)
    (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : LaurentSeries K :=
  flowTerms D w N (gatheringSum (markedSeries w))
    (fun a b => gatheringSum (markedSeries w) (.inr a ::ₘ .inr b ::ₘ M)) M

/-- One Chern character in all gatherings. -/
theorem splitMul_characterTerm (w : Fin 3 → K) (p : ℕ) (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    splitMul (fun S => characterTerm w p (markedSeries w) (fun a b =>
        markedSeries w (.inr a ::ₘ .inr b ::ₘ S) + splitMul (fun T => markedSeries w (.inr a ::ₘ T))
          (fun T => markedSeries w (.inr b ::ₘ T)) S) S) (gatheringSum (markedSeries w)) M =
      characterTerm w p (gatheringSum (markedSeries w))
        (fun a b => gatheringSum (markedSeries w) (.inr a ::ₘ .inr b ::ₘ M)) M := by
  have hφ := markedSeries_zero w
  simp only [characterTerm, splitMul_sub_left, splitMul_const_mul_left, splitMul_finsetSum_left,
    gatheringSum_cons_cons hφ,
    sum_map_gatheringSum hφ fun y => HahnSeries.C (raiseFactor w (2 * p + 1) y)]
  rw [gatheringSum_cons hφ]

/-- **From one vertex to all gatherings**: the split product with all gatherings turns the
derivative of a connected vertex into the linear terms. -/
theorem splitMul_vertexFlow (D : Derivation ℚ K K) (w : Fin 3 → K) (N : ℕ)
    (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    splitMul (vertexFlow D w N) (gatheringSum (markedSeries w)) M = amplitudeFlow D w N M := by
  have hφ := markedSeries_zero w
  have hc : ∀ S : Multiset ((Fin 3 × ℕ) ⊕ ℕ), (HahnSeries.C ((S.card : K) / 2) : LaurentSeries K) =
      (S.map fun _ => HahnSeries.C (1 / 2 : K)).sum := fun S => by
    rw [Multiset.map_const', Multiset.sum_replicate, ← map_nsmul, nsmul_eq_mul, mul_one_div]
  unfold vertexFlow
  simp only [amplitudeFlow, flowTerms, splitMul_add_left, splitMul_finsetSum_left,
    splitMul_const_mul_left, splitMul_characterTerm, hc, ← sum_mul_gatheringSum hφ]
  rw [gatheringSum_cons hφ]

end GromovWitten.AnyLift
