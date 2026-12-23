/-
The invariant of q-tangles normalised by the maxima of a diagram.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Assembly
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.EndPlaces
import Canon.Lemmas.FurtherTheory.QTangle.Extrema

/-!
# Invariance with the maxima as exponents

The integral of a q-tangle diagram with one `ν` for each minimum depends only on the framed tangle
and its outer words.  The ends of a component give the difference of its numbers of minima and
maxima, so the same holds with one `ν` for each maximum.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.withNu_numMaxima_eq`
-/

namespace FiniteTypeFoundations.QTangleDecomposition

open StrandChord

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The integral with one `ν` for each maximum is an invariant of framed tangles** with given
outer words. -/
theorem Presents.withNu_numMaxima_eq {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {a c : ℕ} {e : X ≃ Fin a ⊕ Fin c}
    {S : FramedTangleB a c} {D D' : QTangleDecomposition X} (hD : D.Presents e S)
    (hD' : D'.Presents e S) (ht : D.top = D'.top) (hb : D.bottom = D'.bottom) :
    completedChordsToJacobi ℚ D.closed (D.withNu Φ D.numMaxima) =
      completedChordsToJacobi ℚ D.closed (D'.withNu Φ D'.numMaxima) := by
  have hcl : D.closed = D'.closed := by
    obtain ⟨T, T₁, -, hT, -⟩ := hD
    obtain ⟨T', T₁', -, hT', -⟩ := hD'
    exact funext fun x => (hT.1 x).trans (hT'.1 x).symm
  let α : QTangleDecomposition X → X → ℕ := fun D x =>
    if D.closed x = false ∧ (D.entryPlace x).1 = false then 1 else 0
  let β : QTangleDecomposition X → X → ℕ := fun D x =>
    if D.closed x = false ∧ (D.exitPlace x).1 = true then 1 else 0
  have hends : α D = α D' ∧ β D = β D' := by
    obtain ⟨T, z, hT, -⟩ := hD.exists_endsMatch
    have key : ∀ x, D.closed x = false → (D.entryPlace x).1 = (D'.entryPlace x).1 ∧
        (D.exitPlace x).1 = (D'.exitPlace x).1 := fun x hx => by
      rcases hi : e x with i | j
      · exact ⟨Bool.eq_iff_iff.2 ((hD.entryPlace_eq hi).1.trans (hD'.entryPlace_eq hi).1.symm),
          Bool.eq_iff_iff.2 ((hD.exitPlace_eq hi).1.trans (hD'.exitPlace_eq hi).1.symm)⟩
      · rw [hT.closed, hi] at hx
        cases hx
    refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;>
      · simp only [α, β, ← hcl]
        by_cases hx : D.closed x = false
        · simp only [(key x hx).1, (key x hx).2]
        · simp [hx]
  have h := hD.completedChordsToJacobi_withNu_eq hΦ hG hD' ht hb (α D)
  have hm : ∀ E : QTangleDecomposition X, (fun x => E.numMinima x + α E x) =
      fun x => E.numMaxima x + β E x := fun E => funext fun x => E.numMinima_add_eq x
  rw [hm D] at h
  conv_rhs at h => rw [hends.1, hm D', ← hends.2]
  rw [withNu_add, withNu_add] at h
  have hu := GradedCompletion.isUnit_of_component_zero_eq_one _
    (component_zero_compositeValue zigzag Φ hΦ.component_zero)
  have h1 : ∀ w, singles (fun x => zigzag.compositeValue Φ ^ β D x) *
      (singles (fun x => nu Φ ^ β D x) * w) = w := fun w => by
    rw [← mul_assoc, ← singles_mul]
    have : (fun x => zigzag.compositeValue Φ ^ β D x * nu Φ ^ β D x) = 1 := funext fun x => by
      rw [nu_eq, ← Commute.mul_pow, Ring.mul_inverse_cancel _ hu, one_pow]
      · rfl
      · exact (Ring.mul_inverse_cancel _ hu).trans (Ring.inverse_mul_cancel _ hu).symm
    rw [this, singles_one, one_mul]
  have h2 := completedChordsToJacobi_singles_congr Finset.univ.toList id
    (fun x => zigzag.compositeValue Φ ^ β D x) h
  change completedChordsToJacobi ℚ D.closed (singles _ * _) =
    completedChordsToJacobi ℚ D.closed (singles _ * _) at h2
  rwa [h1, h1] at h2

end FiniteTypeFoundations.QTangleDecomposition
