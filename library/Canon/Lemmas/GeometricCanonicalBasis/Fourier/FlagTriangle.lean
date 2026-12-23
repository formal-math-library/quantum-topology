import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.FlagTwist
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.LinearFormTriangle
import Canon.Lemmas.GeometricCanonicalBasis.FlagGood

/-!
# The twist of the complexes of flags

The twist of the representations with a stable flag in the matrices of the arrows in `A` is the
integral along a linear form whose zero locus is the variety of stable flags for the graph in which
the arrows in `A` are turned round.
-/

universe u

open CategoryTheory AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]
  {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {d : I → ℕ} {m : ℕ}
  {ν : Fin m → I → ℕ} {A : Set Ω} [∀ a, Decidable (a ∈ A)] [Fintype A]

/-- The direct image with compact support of the constant sheaf along the twist of the variety of
stable flags is the direct image of the constant sheaf on the variety of stable flags for the other
graph along the zero section, up to a complex that is an inverse image from the base. -/
theorem exists_triangle_flagMap (hν : ∀ i, ∑ r, ν r i = d i)
    (hA : ∀ a ∈ A, ∀ r, ν r (inn a) = 0 ∨ ν r (out a) = 0)
    {K : AdicComplex ℓ (AffineLine (repSpace out inn k d))}
    (hK : IsConstantImage ℓ k (twistPoint (fun b : ArrowEntry out inn d A => ⟨b.1, b.2⟩) 1
      ((𝔸(ArrowEntry out inn d A; flagScheme out inn k d ν) ↘ flagScheme out inn k d ν) ≫
        flagMap out inn k d ν ≫ lineZero _) (AffineSpace.coord _)) K) :
    ∃ (N : AdicComplex ℓ (repSpace out inn k d)) (T : Triangle (AdicComplex ℓ
        (AffineLine (repSpace out inn k d)))) (_ : T ∈ distTriang _),
      N.IsConstructible ∧
      Nonempty (T.obj₁ ≅ (AdicComplex.pullback ℓ (AffineLine _ ↘ _)).obj N) ∧
      Nonempty (T.obj₂ ≅ K) ∧
      Nonempty (T.obj₃ ≅ (AdicComplex.pushforward ℓ (lineZero _)).obj
        (((AdicComplex.pushforward ℓ (flagMap (A.piecewise inn out) (A.piecewise out inn) k d ν ≫
          (repReverse out inn k d A).hom)).obj (AdicComplex.constant ℓ _))⟦
            (-2 * Fintype.card (ArrowIndex out inn ν A) : ℤ)⟧)) := by
  rw [twistPoint_flagMap] at hK
  have := irreducibleSpace_flagScheme (out := A.piecewise inn out) (inn := A.piecewise out inn)
    (k := k) hν
  have := irreducibleSpace_flagScheme (out := out ∘ (Subtype.val : {a // a ∉ A} → Ω))
    (inn := inn ∘ Subtype.val) (k := k) hν
  have : IsOfFiniteType k (Spec (.of k)) := ⟨𝟙 _, inferInstance, inferInstance⟩
  have hρ := MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _)
    (isPullback_repExtend (A := A) (flagMap (out ∘ (Subtype.val : {a // a ∉ A} → Ω))
      (inn ∘ Subtype.val) k d ν)).flip (isGood_flagMap (NeZero.ne _) ν)
  have := exists_triangle_linearForm_comp (isLinearForm_flagPairing hA) hρ hK
  rwa [reverseEntries_repExtend] at this

end ComparisonTheorems.GeometricCanonicalBasis
