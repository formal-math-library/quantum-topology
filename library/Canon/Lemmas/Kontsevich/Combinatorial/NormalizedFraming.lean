/-
The normalised combinatorial integral is the framed lift of its unframed image.
-/
import Canon.Lemmas.ChordDiagram.ConnectedSumGroupLike
import Canon.Lemmas.Kontsevich.Combinatorial.FramingLift

/-!
# The framing lift of the normalised combinatorial integral

For a series `Φ` with coproduct equal to its square, beginning with `1` and without term of
degree one, the value at the hump is invertible, and the normalised integral of a diagram begins
with the diagram without chords, has coproduct equal to its square and has in degree one half of
the self-writhe on every component.  So it is determined by its image among unframed chord
diagrams and the self-writhes.

## Main results

* `Kontsevich.ParenthesizedDiagram.comul_normalizedCombinatorialIntegral`,
  `Kontsevich.ParenthesizedDiagram.onlyOn_normalizedCombinatorialIntegral_one`.
* `Kontsevich.ParenthesizedDiagram.toReduced_normalizedCombinatorialIntegral`: the unframed
  image of the normalised integral.
* `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_eq_of_toReduced_eq`.
-/

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open ChordDiagram (Space onlyOn)

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k) {R : Type*} [CommRing R] [Algebra ℚ R]
  {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The value at the hump begins with the diagram without chords. -/
theorem humpValue_apply_zero (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    (humpValue Φ 0 : Space R 1) = 1 := by
  rw [humpValue, hump.combinatorialIntegral_apply_zero h0, Space.one_eq_of]
  exact Space.ofWords_of_isCode R ChordDiagram.isCode_empty

/-- The value at the hump has coproduct equal to its square. -/
theorem isComulSquare_humpValue (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (hΦ : IsComulSquare R Φ) : Space.Completed.IsComulSquare (humpValue Φ) :=
  hump.comul_combinatorialIntegral h0 hΦ

/-- The value at the hump has no chord in degree one. -/
theorem onlyOn_humpValue_one (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) :
    onlyOn R (0 : Fin 1) (fun _ => (1 : R)) (humpValue Φ 1 : Space R 1) = 0 := by
  rw [humpValue, hump.onlyOn_combinatorialIntegral_one h0 h1, selfWrithe_hump, Int.cast_zero,
    zero_div,
    map_zero]

/-- The properties of the framed lift are kept by joining powers of the inverse of the value at
the hump to the circles of a list. -/
theorem foldr_connectedSum_inverse_humpValue
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare R Φ)
    (l : List (Fin k)) :
    ((l.foldr (fun c x => Space.Completed.connectedSum c
        (Ring.inverse (humpValue Φ) ^ D.numMaxima c) x) (D.combinatorialIntegral Φ)) 0 :
          Space R k) =
      Space.ofWords R (fun _ => []) ∧
    Space.Completed.IsComulSquare (l.foldr (fun c x => Space.Completed.connectedSum c
        (Ring.inverse (humpValue Φ) ^ D.numMaxima c) x) (D.combinatorialIntegral Φ)) ∧
    ∀ c, onlyOn R c (fun _ => (1 : R)) ((l.foldr (fun c x => Space.Completed.connectedSum c
        (Ring.inverse (humpValue Φ) ^ D.numMaxima c) x) (D.combinatorialIntegral Φ)) 1 :
          Space R k) =
      algebraMap ℚ R ((D.selfWrithe c : ℚ) / 2) := by
  induction l with
  | nil =>
    exact ⟨D.combinatorialIntegral_apply_zero h0, D.comul_combinatorialIntegral h0 hΦ,
      D.onlyOn_combinatorialIntegral_one h0 h1⟩
  | cons i l ih =>
    obtain ⟨hz, hc, ho⟩ := ih
    have hν0 : (Ring.inverse (humpValue Φ) 0 : Space R 1) = 1 :=
      Space.Completed.ringInverse_apply_zero (humpValue_apply_zero h0)
    have hp0 : ((Ring.inverse (humpValue Φ) ^ D.numMaxima i) 0 : Space R 1) = 1 :=
      Space.Completed.pow_apply_zero hν0 _
    simp only [List.foldr_cons]
    refine ⟨Space.Completed.connectedSum_apply_zero_of_one hp0 hz i,
      (((isComulSquare_humpValue h0 hΦ).ringInverse (humpValue_apply_zero h0)).pow _).connectedSum
        hc i,
      fun c => ?_⟩
    rw [Space.Completed.onlyOn_connectedSum_one hp0 hz i c, ho c,
      Space.Completed.pow_apply_one hν0, Space.Completed.ringInverse_apply_one
        (humpValue_apply_zero h0),
      map_nsmul, map_neg, onlyOn_humpValue_one h0 h1, neg_zero, smul_zero, ite_self, zero_add]

/-- The normalised integral begins with the diagram without chords. -/
theorem normalizedCombinatorialIntegral_apply_zero
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare R Φ) :
    (D.normalizedCombinatorialIntegral Φ 0 : Space R k) = Space.ofWords R (fun _ => []) :=
  (D.foldr_connectedSum_inverse_humpValue h0 h1 hΦ _).1

/-- **The normalised integral has coproduct equal to its square.** -/
theorem comul_normalizedCombinatorialIntegral
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare R Φ) :
    Space.Completed.IsComulSquare (D.normalizedCombinatorialIntegral Φ) :=
  (D.foldr_connectedSum_inverse_humpValue h0 h1 hΦ _).2.1

/-- The normalised integral has in degree one half of the self-writhe on every component. -/
theorem onlyOn_normalizedCombinatorialIntegral_one
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare R Φ)
    (c : Fin k) :
    onlyOn R c (fun _ => (1 : R)) (D.normalizedCombinatorialIntegral Φ 1 : Space R k) =
      algebraMap ℚ R ((D.selfWrithe c : ℚ) / 2) :=
  (D.foldr_connectedSum_inverse_humpValue h0 h1 hΦ _).2.2 c

/-- The unframed image of the normalised integral is the unframed image of the integral with the
powers of the inverse of the unframed value at the hump joined to the circles. -/
theorem toReduced_normalizedCombinatorialIntegral
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    Space.Completed.toReduced R k (D.normalizedCombinatorialIntegral Φ) =
      (List.finRange k).foldr (fun c x => ChordDiagram.Completed.connectedSum c
          (Ring.inverse (Space.Completed.toReduced R 1 (humpValue Φ)) ^ D.numMaxima c) x)
        (Space.Completed.toReduced R k (D.combinatorialIntegral Φ)) := by
  rw [normalizedCombinatorialIntegral, Space.Completed.toReduced_foldr_connectedSum]
  simp only [Space.Completed.toReduced_pow,
    Space.Completed.toReduced_ringInverse (Space.Completed.isUnit_of_apply_zero _
      (humpValue_apply_zero h0))]

/-- **The normalised integral is determined by its unframed image and the self-writhes**: two
diagrams, with two series as above over a field of characteristic zero, have the same normalised
integral when these data agree. -/
theorem normalizedCombinatorialIntegral_eq_of_toReduced_eq {K : Type*} [Field K] [CharZero K]
    (D' : ParenthesizedDiagram k) {Φ Φ' : CompletedChordAlgebra K (Fin 3)}
    (h0 : component (ChordAlgebra.degreePart K (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart K (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare K Φ)
    (h0' : component (ChordAlgebra.degreePart K (Fin 3)) 0 Φ' = 1)
    (h1' : component (ChordAlgebra.degreePart K (Fin 3)) 1 Φ' = 0) (hΦ' : IsComulSquare K Φ')
    (hw : ∀ c, D.selfWrithe c = D'.selfWrithe c)
    (h : Space.Completed.toReduced K k (D.normalizedCombinatorialIntegral Φ) =
      Space.Completed.toReduced K k (D'.normalizedCombinatorialIntegral Φ')) :
    D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ' := by
  refine Space.Completed.eq_of_toReduced_eq_of_comul _ _
    (D.normalizedCombinatorialIntegral_apply_zero h0 h1 hΦ)
    (D'.normalizedCombinatorialIntegral_apply_zero h0' h1' hΦ')
    (D.comul_normalizedCombinatorialIntegral h0 h1 hΦ)
    (D'.comul_normalizedCombinatorialIntegral h0' h1' hΦ') (fun c => ?_) h
  rw [D.onlyOn_normalizedCombinatorialIntegral_one h0 h1 hΦ,
    D'.onlyOn_normalizedCombinatorialIntegral_one h0' h1' hΦ', hw c]

end Kontsevich.ParenthesizedDiagram
