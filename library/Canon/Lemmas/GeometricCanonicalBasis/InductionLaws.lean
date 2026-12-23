import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.FurtherNotions.GeometricCanonicalBasis.Induction

/-!
# The laws of Lusztig's induction

The properties of Lusztig's induction that make the Grothendieck group `K` an algebra.
-/

universe u

open CategoryTheory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] [Finite Ω]

/-- The laws of Lusztig's induction: simple perverse sheaves of the sets `P_T` and `P_W` induce a
complex, two complexes that are induced from the same objects of `Q_T` and `Q_W` are isomorphic, and
`L_ν` and `L_ν'` induce the complex of the sequence that consists of `ν` and `ν'`. -/
structure InductionLaws (out inn : Ω → I) (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  exists_isInduced {t w : I → ℕ} {P : AdicComplex ℓ (repSpace out inn k t)}
    {P' : AdicComplex ℓ (repSpace out inn k w)} :
    lusztigSheaves out inn k ℓ t P → lusztigSheaves out inn k ℓ w P' → ∃ D, P.IsInduced P' D
  nonempty_iso {t w : I → ℕ} {A : AdicComplex ℓ (repSpace out inn k t)}
    {B : AdicComplex ℓ (repSpace out inn k w)} {D D' : AdicComplex ℓ (repSpace out inn k (t + w))} :
    lusztigCategory out inn k ℓ t A → lusztigCategory out inn k ℓ w B → A.IsInduced B D →
      A.IsInduced B D' → Nonempty (D ≅ D')
  flagComplex {m m' : ℕ} (ν : Fin m → I × ℕ) (ν' : Fin m' → I × ℕ) :
    (flagComplex out inn k ℓ (∑ r, flagType ν r) ν).IsInduced
      (flagComplex out inn k ℓ (∑ r, flagType ν' r) ν')
        (flagComplex out inn k ℓ _ (Fin.append ν ν'))

end ComparisonTheorems.GeometricCanonicalBasis
