import Canon.Lemmas.Links3.Proofs.KLR.SequencePart

/-!
# The operators between two words are the diagrams between two sequences

The proof that the structure constants are positive uses the operators of degree `N` between two
words.  For a quiver whose arrows are counted by the Cartan datum, the faithful representation of
the Khovanov–Lauda–Rouquier algebra `R(ν)` on polynomials identifies them with the official part of
degree `N` of `1_j R(ν) 1_i`.

## Main results

* `Published3.Links.GradedOperators.map_operatorEntry`
* `Published3.Links.GradedOperators.sequencePartEquiv`
-/

open KLRAlgebra QuantumGroup PositivityRoute

namespace Published3.Links.GradedOperators

universe w

variable {I : Type} [Fintype I] [LinearOrder I] (Γ : Quiver.{w} I) (C : CartanDatum I)
  (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y) (hC : ∀ x, C.pairing x x = 2)
  {ν : Multiset I} (j i : Seq ν) (N : ℤ)

include hΓ hC in
/-- **The operators of degree `N`** from the word of `i` to the word of `j` are the values of the
representation at the part of degree `N` of `1_j R(ν) 1_i`. -/
theorem map_operatorEntry :
    (KLR.sequencePart C.pairing (orientedDatum (k := ℝ) Γ) j i N).map (operatorEntry Γ j i) =
      gradedOperators C (seqWeight ν) (seqWord i) (seqWord j) N := by
  have := Fact.mk (isHomogeneous_orientedDatum_pairing Γ C.pairing C hΓ hC fun _ _ => rfl)
  rw [← range_operatorEntry Γ C.pairing C hΓ hC (fun _ _ => rfl), LinearMap.range_domRestrict,
    SequencePart.sequencePart_eq_idemGraded]

/-- The representation **identifies** the part of degree `N` of `1_j R(ν) 1_i` with the operators of
degree `N` from the word of `i` to the word of `j`. -/
noncomputable def sequencePartEquiv :
    KLR.sequencePart C.pairing (orientedDatum (k := ℝ) Γ) j i N ≃ₗ[ℝ]
      gradedOperators C (seqWeight ν) (seqWord i) (seqWord j) N :=
  have := Fact.mk (isHomogeneous_orientedDatum_pairing Γ C.pairing C hΓ hC fun _ _ => rfl)
  .ofEq _ _ (SequencePart.sequencePart_eq_idemGraded _ _ j i N) ≪≫ₗ
    operatorEntryEquiv Γ C.pairing C hΓ hC (fun _ _ => rfl) j i N

/-- The identification is the representation. -/
theorem sequencePartEquiv_apply
    (a : KLR.sequencePart C.pairing (orientedDatum (k := ℝ) Γ) j i N) :
    (sequencePartEquiv Γ C hΓ hC j i N a).1 = operatorEntry Γ j i a.1 :=
  rfl

end Published3.Links.GradedOperators
