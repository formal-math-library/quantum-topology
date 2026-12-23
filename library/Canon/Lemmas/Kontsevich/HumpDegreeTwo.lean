/-
The term of degree two of the framed Kontsevich integral of the hump, as a chord diagram and as
a closed Jacobi diagram.
-/
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.Jacobi.TwoChords

/-!
# The term of degree two of the framed integral of the hump

The Kontsevich integral of the hump is `1 + X / 24 + ⋯`, `X` being the diagram of two crossing
chords. Its framed integral for the zero framing lifts `X` to `X - Θ²`, the deframing of `X`.
Among the closed Jacobi diagrams the difference of the two chord diagrams with two chords is not
zero (`Jacobi.TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero`), so that this term
does not vanish there.

* `ChordDiagram.unframedSection_cross`: the lift of `X` is `X - Θ²`.
* `Kontsevich.framedIntegral_hump_apply_two`: the term of degree two, as a chord diagram.
* `Kontsevich.ofChordSpace_framedIntegral_hump_apply_two`: the same term as a closed Jacobi
  diagram.
-/

open scoped Manifold

noncomputable section

namespace ChordDiagram

open Finset

variable (R : Type*) [CommRing R]

/-- The map induced by the deframing operator sends the class of the diagram with two crossing
chords to that diagram minus the diagram `Θ ^ 2` with two isolated chords. -/
theorem unframedSection_cross :
    unframedSection R 1 (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
        - Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  rw [unframedSection_of, OnCircles.isolateSum_mk,
    show selfLetters ![[0, 1, 0, 1]] = insert 0 (insert 1 ∅) by decide,
    sum_powerset_insert (by decide), sum_powerset_insert (notMem_empty _),
    sum_powerset_insert (notMem_empty _), powerset_empty, sum_singleton, sum_singleton,
    sum_singleton, sum_singleton, isolate_empty,
    show isolate ![[0, 1, 0, 1]] (insert 1 ∅) = ![[0, 1, 1, 0]] by decide,
    show isolate ![[0, 1, 0, 1]] (insert 0 ∅) = ![[0, 0, 1, 1]] by decide,
    show isolate ![[0, 1, 0, 1]] (insert 0 (insert 1 ∅)) = ![[0, 0, 1, 1]] by decide,
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 1, 0, 1]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 0, 1, 1]]),
    Space.ofWords_of_isCode R (by decide : IsCode ![[0, 1, 1, 0]]),
    show OnCircles.mk ![[0, 1, 1, 0]] (by decide) = OnCircles.mk ![[0, 0, 1, 1]] (by decide) by
      decide,
    show #(insert 0 (insert 1 ∅) : Finset ℕ) = 2 by decide,
    show #(insert 1 ∅ : Finset ℕ) = 1 by decide, show #(insert 0 ∅ : Finset ℕ) = 1 by decide,
    card_empty]
  simp only [pow_zero, pow_one, one_smul, neg_smul, neg_sq, one_pow]
  abel

end ChordDiagram

namespace Jacobi

open ChordDiagram

variable (k : Type*) [CommRing k]

/-- The map `λ` sends the chord diagram with two chords side by side to the closed diagram with
two chords side by side. -/
theorem ofChordSpace_of_parallel :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
      = TangleSpace.of k _ SmallDiagram.parallelChords := by
  rw [ofChordSpace_of_mk]
  exact of_chordTangle_parallel k _

/-- The map `λ` sends the chord diagram with two crossing chords to the closed diagram with two
crossing chords. -/
theorem ofChordSpace_of_cross :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
      = TangleSpace.of k _ SmallDiagram.crossedChords := by
  rw [ofChordSpace_of_mk]
  exact of_chordTangle_cross k _

end Jacobi

namespace Kontsevich

open ChordDiagram Jacobi

/-- The term of degree two of the framed integral of the hump with framing zero is `1/24` times
the difference of the diagram of two crossing chords and the diagram `Θ²` of two chords side by
side. -/
theorem framedIntegral_hump_apply_two :
    (framedIntegral hump 0 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) := by
  have h2 : (framedIntegral.expTheta (((0 : Fin 1 → ℤ) 0 : ℤ) / 2 : ℂ) 2 : Space ℂ 1) = 0 := by
    change ((((0 : Fin 1 → ℤ) 0 : ℤ) / 2 : ℂ) ^ 2 / ((2 : ℕ).factorial : ℂ))
      • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2 = _
    simp
  have h1 : (framedIntegral.expTheta (((0 : Fin 1 → ℤ) 0 : ℤ) / 2 : ℂ) 1 : Space ℂ 1) = 0 := by
    rw [framedIntegral.expTheta_apply_one]
    simp
  rw [framedIntegral_eq_mul, Space.Completed.mul_apply_two, h1, h2,
    framedIntegral.expTheta_apply_zero, mul_zero, mul_zero, zero_add, zero_add, mul_one]
  change unframedSection ℂ 1 (integral hump 2) = _
  rw [integral_apply_two_of_eq_hump hump (fun _ => rfl) (fun _ _ => rfl), map_smul,
    unframedSection_cross]

/-- Among the closed Jacobi diagrams, the term of degree two of the framed integral of the hump
with framing zero is `1/24` times the difference of two crossing chords and two chords side by
side. -/
theorem ofChordSpace_framedIntegral_hump_apply_two :
    ofChordSpace ℂ (framedIntegral hump 0 2 : Space ℂ 1)
      = (1 / 24 : ℂ) •
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords) := by
  rw [framedIntegral_hump_apply_two, map_smul, map_sub, ofChordSpace_of_cross,
    ofChordSpace_of_parallel]

end Kontsevich

end
