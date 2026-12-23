import Canon.Lemmas.KLR.Positivity.RealFrame
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Laws
import Canon.Published3.KLR.SequencePart

/-!
# Operators between words and diagrams between sequences

The proof of the positivity of the canonical basis works with operators on polynomials between the
words of a weight. They are the diagrams between these words in the Khovanov–Lauda–Rouquier algebra
over the real numbers, for the quiver with the arrows that the Cartan datum counts.

## Main definitions

* `Published3.Links.SequencePart.arrowQuiver`: the quiver of a Cartan datum on an ordered set.

## Main results

* `Published3.Links.SequencePart.exists_wordHoms_equiv`: the homogeneous operators between two words
  are the homogeneous diagrams between them, and composition is that of diagrams.
-/

open KLRAlgebra QuantumGroup QuantumGroup.PositivityRoute Published3.KLR

namespace Published3.Links.SequencePart

section

universe u v

variable {I : Type u} {k : Type v} [CommRing k] {ν : Multiset I}

/-- The part between two sequences consists of the homogeneous elements that the two idempotents
fix. -/
theorem sequencePart_eq_idemGraded (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    (j i : Seq ν) (N : ℤ) : sequencePart c Q j i N = idemGraded Q c j i N := by
  ext x
  refine ⟨?_, fun h => ⟨x, h.2, h.1⟩⟩
  rintro ⟨y, hy, rfl⟩
  refine ⟨?_, ?_⟩
  · change idem Q j * (idem Q j * y * idem Q i) * idem Q i = idem Q j * y * idem Q i
    rw [mul_assoc, mul_assoc _ (idem Q i), idem_mul_idem, ← mul_assoc, ← mul_assoc, idem_mul_idem]
  · have := mul_mem_grading c Q ν (mul_mem_grading c Q ν (idem_mem_grading c Q ν j) hy)
      (idem_mem_grading c Q ν i)
    simpa using this

end

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The quiver of a Cartan datum on an ordered set, whose arrows go up in the order. -/
abbrev arrowQuiver (C : CartanDatum I) : Quiver.{0} I := ⟨fun x y => Fin (arrows C x y)⟩

variable {C : CartanDatum I} (L : OperatorLaws C)

/-- **The operators between two words are the diagrams between them**, degree by degree, and they
are composed as diagrams are. -/
theorem exists_wordHoms_equiv (ν : Multiset I) :
    ∃ e : ∀ (j i : Seq ν) (N : ℤ),
        sequencePart C.pairing (orientedDatum (k := ℝ) (arrowQuiver C)) j i N ≃ₗ[ℝ]
          (L.wordHoms (seqWeight ν)).hom (seqWordEquiv i) (seqWordEquiv j) N,
      ∀ (l j i : Seq ν) (M N : ℤ)
        (b : sequencePart C.pairing (orientedDatum (k := ℝ) (arrowQuiver C)) l j M)
        (a : sequencePart C.pairing (orientedDatum (k := ℝ) (arrowQuiver C)) j i N),
        ∃ h, (e l i (M + N) ⟨b * a, h⟩ : Module.End ℝ (Pol (seqWeight ν))) =
          e l j M b * e j i N a := by
  have hΓ (x y : I) (_ : x ≠ y) : Nat.card ((arrowQuiver C).Hom x y) = arrows C x y :=
    Nat.card_fin _
  have : Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) (arrowQuiver C))) :=
    ⟨isHomogeneous_orientedDatum_pairing _ _ C hΓ L.pairing_self fun _ _ => rfl⟩
  refine ⟨fun j i N => (LinearEquiv.ofEq _ _ (sequencePart_eq_idemGraded _ _ j i N)).trans
    (operatorEntryEquiv _ _ C hΓ L.pairing_self (fun _ _ => rfl) j i N), ?_⟩
  rintro l j i M N ⟨b, hb⟩ ⟨a, ha⟩
  rw [sequencePart_eq_idemGraded] at ha hb
  refine ⟨?_, ?_⟩
  · rw [sequencePart_eq_idemGraded]
    refine ⟨?_, mul_mem_grading _ _ ν hb.2 ha.2⟩
    have h₁ : idem _ l * b = b := by
      rw [← hb.1, ← mul_assoc, ← mul_assoc, idem_mul_idem]
    have h₂ : a * idem _ i = a := by
      rw [← ha.1, mul_assoc, idem_mul_idem]
    rw [← mul_assoc, h₁, mul_assoc, h₂]
  · change operatorEntry _ l i (b * a) = operatorEntry _ l j b * operatorEntry _ j i a
    rw [operatorEntry_mul]
    exact Finset.sum_eq_single j (fun m _ h => by
      rw [operatorEntry_eq_zero_of_ne _ _ ha h, mul_zero]) fun h => absurd (Finset.mem_univ j) h

end Published3.Links.SequencePart
