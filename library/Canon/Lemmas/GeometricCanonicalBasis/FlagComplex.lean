import Canon.Lemmas.GeometricCanonicalBasis.FlagDimension
import Canon.Lemmas.GeometricCanonicalBasis.OccursUpToShift
import Canon.FurtherNotions.GeometricCanonicalBasis.GrothendieckGroup

/-!
# The complexes `L_ν` with Lusztig's shift

In Lusztig's *Introduction to quantum groups*, chapter 9, the complexes `L_ν` are shifted by the
dimension of the variety of stable flags. This is the number of coordinates of its charts.

## Main definitions

* `flagComplex out inn k ℓ d ν`: the shifted complex.
-/

universe u

open CategoryTheory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} {m m' : ℕ}

/-- The flag type of two sequences in a row consists of their flag types in a row. -/
theorem flagType_append (ν : Fin m → I × ℕ) (ν' : Fin m' → I × ℕ) :
    flagType (Fin.append ν ν') = Fin.append (flagType ν) (flagType ν') := by
  funext r
  induction r using Fin.addCases <;> simp [flagType]

variable [Finite I] (out inn : Ω → I) (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The complex `L_ν` with Lusztig's shift, the dimension of the variety of stable flags of type
`ν`. -/
noncomputable def flagComplex (d : I → ℕ) (ν : Fin m → I × ℕ) :
    AdicComplex ℓ (repSpace out inn k d) :=
  ((AdicComplex.pushforward ℓ (flagMap out inn k d (flagType ν))).obj (AdicComplex.constant ℓ
    _))⟦(((topologicalKrullDim (flagScheme out inn k d (flagType ν))).unbotD 0).toNat : ℤ)⟧

variable {out inn k ℓ} in
/-- The set `P_V` may be defined with the shifted complexes. -/
theorem lusztigSheaves_iff {d : I → ℕ} {P : AdicComplex ℓ (repSpace out inn k d)} :
    lusztigSheaves out inn k ℓ d P ↔ P.IsSimplePerverse ∧ ∃ (m : ℕ) (ν : Fin m → I × ℕ),
      ∑ r, flagType ν r = d ∧ OccursUpToShift P (flagComplex out inn k ℓ d ν) :=
  and_congr_right fun _ => exists₂_congr fun _ _ =>
    and_congr_right fun _ => (occursUpToShift_shift_right_iff _).symm

variable [Finite Ω]

/-- The complex `L_ν` is shifted by the number of coordinates of the charts of the variety of stable
flags. -/
theorem nonempty_iso_flagComplex (d : I → ℕ) (ν : Fin m → I × ℕ) (h : ∑ r, flagType ν r = d)
    {κ : Fin m → I → ℕ} (hκ : κ = flagType ν) :
    Nonempty (flagComplex out inn k ℓ d ν ≅
      ((AdicComplex.pushforward ℓ (flagMap out inn k d κ)).obj
        (.constant ℓ _))⟦(Nat.card (ChartIndex out inn κ) : ℤ)⟧) := by
  subst hκ
  refine ⟨eqToIso ?_⟩
  rw [flagComplex, topologicalKrullDim_flagScheme out inn k fun i => by
    rw [← h, Finset.sum_apply]]
  rfl

end ComparisonTheorems.GeometricCanonicalBasis
