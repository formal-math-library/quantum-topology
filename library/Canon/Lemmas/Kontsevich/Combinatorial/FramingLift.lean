/-
The combinatorial integral is the framed lift of its unframed image.
-/
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.ChordDiagram.SplitUnique
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.Kontsevich.FramedSplitting

/-!
# The framing lift of the combinatorial integral

For a series with coproduct equal to its square, beginning with `1` and without term of degree
one, the combinatorial integral of a diagram is determined by its image among unframed chord
diagrams and the self-writhes of the components.

## Main results

* `Kontsevich.ParenthesizedDiagram.combinatorialIntegral_eq_of_toReduced_eq`: two such series
  whose integrals agree without framing give the same integral.
-/

open scoped Manifold
open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

namespace StrandChord

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- An even associator is an associator. -/
theorem IsEvenAssociator.isAssociator (h : IsEvenAssociator R Φ) : IsAssociator R Φ :=
  h.toIsAssociator

/-- An even associator has no term of degree one. -/
theorem IsEvenAssociator.component_one (h : IsEvenAssociator R Φ) :
    component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ := ⟨_, rfl⟩
  have h1 : -x = x := by
    have e := h.even 1
    rwa [pow_one, neg_one_smul, ← hx] at e
  have h2 : algebraMap ℚ R 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [← hx, ← one_smul R x, ← h2, mul_smul, two_smul]
  nth_rw 1 [← h1]
  rw [neg_add_cancel, smul_zero]

omit [Algebra ℚ R] in
/-- A group-like series has coproduct equal to its square. -/
theorem IsGroupLike.isComulSquare (h : IsGroupLike Φ) : IsComulSquare R Φ :=
  h.comul_component

end StrandChord

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- Over a field of characteristic zero two series with coproduct equal to their square, without
term of degree one, give the same integral when their integrals agree without framing. -/
theorem combinatorialIntegral_eq_of_toReduced_eq {K : Type*} [Field K] [CharZero K]
    {Φ Φ' : CompletedChordAlgebra K (Fin 3)}
    (h0 : component (ChordAlgebra.degreePart K (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart K (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare K Φ)
    (h0' : component (ChordAlgebra.degreePart K (Fin 3)) 0 Φ' = 1)
    (h1' : component (ChordAlgebra.degreePart K (Fin 3)) 1 Φ' = 0) (hΦ' : IsComulSquare K Φ')
    (h : ChordDiagram.Space.Completed.toReduced K k (D.combinatorialIntegral Φ) =
      ChordDiagram.Space.Completed.toReduced K k (D.combinatorialIntegral Φ')) :
    D.combinatorialIntegral Φ = D.combinatorialIntegral Φ' := by
  refine ChordDiagram.Space.Completed.eq_of_toReduced_eq_of_comul _ _
    (D.combinatorialIntegral_apply_zero h0) (D.combinatorialIntegral_apply_zero h0')
    (D.comul_combinatorialIntegral h0 hΦ) (D.comul_combinatorialIntegral h0' hΦ') (fun c => ?_) h
  rw [D.onlyOn_combinatorialIntegral_one h0 h1, D.onlyOn_combinatorialIntegral_one h0' h1']

/-- The hump has self-writhe zero. -/
theorem selfWrithe_hump (c : Fin 1) : hump.selfWrithe c = 0 := by
  fin_cases c
  decide

end Kontsevich.ParenthesizedDiagram
