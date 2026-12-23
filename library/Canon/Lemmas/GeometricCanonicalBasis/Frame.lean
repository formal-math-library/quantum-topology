import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.IntegralForm
import Canon.QuantumGroup.LusztigCanonicalBasis

/-!
# Frames of Lusztig's complexes

Let `B` be the canonical basis of Lusztig's algebra `f` of a symmetric Cartan datum. A frame for the
dimension vector `d` of a quiver is a family of complexes `M b` on the space of representations, for
the members `b` of `B` of weight `d`, such that `L_ν` is the direct sum of shifts of the `M b` with
the multiplicities of the `b` in the product of the divided powers of the sequence `ν`.

## Main definitions

* `CanonicalMember C d`: the members of the canonical basis of weight `d`.
* `IsFrame C M`: the family `M` is a frame.
-/

universe u

open CategoryTheory CategoryTheory.Limits QuantumGroup LusztigAlgebraB

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime]

/-- The members of the canonical basis of weight `d`. -/
abbrev CanonicalMember (C : CartanDatum I) (d : I → ℕ) : Type u :=
  {b : LusztigAlgebraB C // b ∈ canonicalBasis C ∧
    b ∈ weightSpace C (Finsupp.equivFunOnFinite.symm d)}

/-- The product of the divided powers `θ_i^(a)` for the pairs `(i, a)` of a sequence. -/
noncomputable def dividedMonomial (C : CartanDatum I) {m : ℕ} (ν : Fin m → I × ℕ) :
    LusztigAlgebraB C :=
  (List.ofFn fun r => (FurtherTheorems.CanonicalBasis.dividedPower C (ν r) : LusztigAlgebraB C)).prod

omit [Finite I] in
/-- The product of the divided powers of a sequence lies in the integral form. -/
theorem dividedMonomial_eq (C : CartanDatum I) {m : ℕ} (ν : Fin m → I × ℕ) : dividedMonomial C ν =
    (((List.ofFn ν).map (FurtherTheorems.CanonicalBasis.dividedPower C)).prod : integralForm C) := by
  rw [List.map_ofFn]
  exact (congrArg List.prod List.map_ofFn.symm).trans (map_list_prod (integralForm C).val _).symm

/-- A family of complexes `M b`, one for each member `b` of the canonical basis of weight `d`, is a
frame if every `L_ν` is a direct sum of shifts of members of the family with the multiplicities of
the canonical basis in the product of the divided powers of `ν`, where the shift is `q⁻¹`, and if
the members have no morphisms of negative degree and in degree zero only scalars. -/
structure IsFrame (C : CartanDatum I) {d : I → ℕ}
    (M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)) : Prop where
  exists_iso {m : ℕ} (ν : Fin m → I × ℕ) (hν : ∑ r, flagType ν r = d) :
    ∃ (n : ℕ) (b : Fin n → CanonicalMember C d) (s : Fin n → ℤ),
      Nonempty (flagComplex out inn k ℓ d ν ≅ ⨁ fun r => (M (b r))⟦s r⟧) ∧
      dividedMonomial C ν = ∑ r, (RatFunc.X : RatFunc ℚ) ^ (-s r) • ((b r).1 : LusztigAlgebraB C)
  eq_zero {b b' : CanonicalMember C d} {n : ℤ} (f : M b ⟶ (M b')⟦n⟧) :
    n < 0 ∨ n = 0 ∧ b ≠ b' → f = 0
  exists_eq_smul {b : CanonicalMember C d} (f : M b ⟶ M b) : ∃ c : PadicAlgCl ℓ, f = c • 𝟙 (M b)
  not_isZero (b : CanonicalMember C d) : ¬ IsZero (M b)

end ComparisonTheorems.GeometricCanonicalBasis
