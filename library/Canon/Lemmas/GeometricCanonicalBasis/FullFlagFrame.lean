import Canon.Lemmas.GeometricCanonicalBasis.FrameClass
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Indecomposables

/-!
# Frames from complete flags

Let `M b` be complexes on the space of representations of dimension vector `d`, for the members `b`
of the canonical basis of weight `d`, that satisfy the conditions of a frame on the morphisms. They
form a frame if the complexes `L_w` of complete flags are direct sums of shifts of the `M b` with
the multiplicities of the canonical basis, and if every `L_ν` has a complex `L_w` that is a direct
sum of shifts of `L_ν`, as many as the products of divided powers predict.
-/

universe u

open CategoryTheory CategoryTheory.Limits QuantumGroup

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : CartanDatum I}

/-- A family of complexes `M b` with the morphisms of a frame is a frame if the complexes `L_w` of
complete flags are direct sums of shifts of the `M b` as the canonical basis predicts, and if every
`L_ν` has an `L_w` that is a direct sum of shifts of `L_ν` as the divided powers predict. -/
theorem isFrame_of_fullFlags {d : I → ℕ}
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}
    (eq_zero : ∀ {b b' : CanonicalMember C d} {n : ℤ} (f : M b ⟶ (M b')⟦n⟧),
      n < 0 ∨ n = 0 ∧ b ≠ b' → f = 0)
    (exists_eq_smul : ∀ {b : CanonicalMember C d} (f : M b ⟶ M b),
      ∃ c : PadicAlgCl ℓ, f = c • 𝟙 (M b))
    (not_isZero : ∀ b, ¬ IsZero (M b))
    (h₁ : ∀ {m : ℕ} (w : Fin m → I), ∑ r, flagType (fun r => (w r, 1)) r = d →
      ∃ (n : ℕ) (b : Fin n → CanonicalMember C d) (s : Fin n → ℤ),
        Nonempty (flagComplex out inn k ℓ d (fun r => (w r, 1)) ≅ ⨁ fun r => (M (b r))⟦s r⟧) ∧
        dividedMonomial C (fun r => (w r, 1)) =
          ∑ r, (RatFunc.X : RatFunc ℚ) ^ (-s r) • ((b r).1 : LusztigAlgebraB C))
    (h₂ : ∀ {m : ℕ} (ν : Fin m → I × ℕ), ∑ r, flagType ν r = d →
      ∃ (n : ℕ) (w : Fin n → I) (p : ℕ) (t : Fin p → ℤ),
        ∑ r, flagType (fun r => (w r, 1)) r = d ∧ p ≠ 0 ∧
        Nonempty (flagComplex out inn k ℓ d (fun r => (w r, 1)) ≅
          ⨁ fun j => (flagComplex out inn k ℓ d ν)⟦t j⟧) ∧
        dividedMonomial C (fun r => (w r, 1)) =
          (∑ j, (RatFunc.X : RatFunc ℚ) ^ (-t j)) • dividedMonomial C ν) : IsFrame C M := by
  refine ⟨fun ν hν => ?_, eq_zero, exists_eq_smul, not_isZero⟩
  have hM b := isLocalRing_end_of_forall_eq_smul _ (not_isZero b) exists_eq_smul
  obtain ⟨m, w, p, t, hw, hp, ⟨e⟩, hθ⟩ := h₂ ν hν
  have : NeZero p := ⟨hp⟩
  obtain ⟨x, hx⟩ : ∃ x, HasClass (fun b => b.1) M (flagComplex out inn k ℓ d ν) x := by
    obtain ⟨f⟩ := nonempty_biprod_biproduct_iso (fun j => (flagComplex out inn k ℓ d ν)⟦t j⟧) 0
    obtain ⟨x, hx⟩ := exists_hasClass_of_biprod_iso hM (h₁ w hw) (f ≪≫ e.symm)
    exact ⟨_, (hasClass_biproduct (fun _ : Unit => hx) fun _ => -t 0).of_iso
      ((shiftShiftNeg _ (t 0)).symm ≪≫ (biproductUniqueIso fun _ : Unit => _).symm)⟩
  have h := HasClass.unique hM (fun _ _ _ ⟨e⟩ => eq_of_iso_shift not_isZero eq_zero e)
    ((hasClass_biproduct (fun _ => hx) t).of_iso e) (h₁ w hw)
  rw [hθ, ← Finset.sum_smul] at h
  exact smul_right_injective _ (PositivityRoute.sum_X_zpow_ne_zero _ Finset.univ_nonempty _) h ▸ hx

end ComparisonTheorems.GeometricCanonicalBasis
