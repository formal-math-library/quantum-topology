import Canon.Lemmas.GeometricCanonicalBasis.FrameModule
import Canon.Lemmas.GeometricCanonicalBasis.InductionAdditive
import Canon.Lemmas.GeometricCanonicalBasis.InductionLaws

/-!
# The algebra of Lusztig's complexes and frames

Let there be frames of simple perverse sheaves for all dimension vectors. Let Lusztig's induction be
defined on their members, unique up to isomorphism and compatible with the complexes `L_ν`. Then it
makes the Grothendieck group `K` an algebra, and the class of `L_ν` corresponds to the product of
the divided powers of `ν` in the integral form of Lusztig's algebra `f`.
-/

universe u

open CategoryTheory CategoryTheory.Limits QuantumGroup LusztigAlgebraB LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard hasBinaryBiproducts_of_finite_biproducts

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : CartanDatum I}

variable {M : ∀ d : I → ℕ, CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}
  (hM : ∀ d, IsFrame C (M d)) (hP : ∀ d b, (M d b).IsSimplePerverse)
  {β : Module.Basis (canonicalBasis C) ℤ[T;T⁻¹] (LusztigModule out inn k ℓ)}
  (hβ : ∀ (d : I → ℕ) (b : CanonicalMember C d),
    β ⟨b.1, b.2.1⟩ = LusztigModule.of (M d b) (lusztigCategory_of_isFrame hM hP b))

include hM hP in
/-- The complexes `L_ν` lie in the category `Q_V`. -/
theorem lusztigCategory_flagComplex {d : I → ℕ} {m : ℕ} (ν : Fin m → I × ℕ)
    (hν : ∑ r, flagType ν r = d) :
    lusztigCategory out inn k ℓ d (flagComplex out inn k ℓ d ν) := by
  obtain ⟨n, b, s, ⟨e⟩, -⟩ := (hM d).exists_iso ν hν
  exact ⟨n, fun r => M d (b r), s, fun r => (lusztigSheaves_iff_of_isFrame hM (hP d)).2
    ⟨b r, ⟨Iso.refl _⟩⟩, ⟨e⟩⟩

include hβ in
open FurtherTheorems.CanonicalBasis in
/-- The class of `L_ν` corresponds to the product of the divided powers of `ν`. -/
theorem lusztigModule_of_flagComplex {d : I → ℕ} {m : ℕ} (ν : Fin m → I × ℕ)
    (hν : ∑ r, flagType ν r = d) :
    LusztigModule.of _ (lusztigCategory_flagComplex hM hP ν hν) =
      basisEquiv β ((List.ofFn ν).map (dividedPower C)).prod := by
  obtain ⟨n, b, s, ⟨e⟩, h⟩ := (hM d).exists_iso ν hν
  have h₁ : ((List.ofFn ν).map (dividedPower C)).prod =
      ∑ r, laurentInvert.symm (T (s r)) • integralBasis C ⟨(b r).1, (b r).2.1⟩ := by
    refine Subtype.ext ((dividedMonomial_eq C ν).symm.trans (h.trans ?_))
    refine ((map_sum (integralForm C).val _ _).trans (Finset.sum_congr rfl fun r _ => ?_)).symm
    rw [← coe_laurentInvert_symm_T]
    exact congrArg (((laurentInvert.symm (T (s r)) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) • ·)
      (coe_integralBasis ⟨(b r).1, (b r).2.1⟩)
  rw [LusztigModule.of_eq_sum _ (fun r => lusztigCategory_of_isFrame hM hP (b r)) e, h₁, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [basisEquiv_smul, basisEquiv_integralBasis, hβ, RingEquiv.apply_symm_apply]

omit [Finite I] in
/-- The weight of a joined sequence is the sum of the weights. -/
theorem sum_flagType_append {m m' : ℕ} (ν : Fin m → I × ℕ) (ν' : Fin m' → I × ℕ) :
    ∑ r, flagType (Fin.append ν ν') r = ∑ r, flagType ν r + ∑ r, flagType ν' r := by
  simp [flagType, Fin.sum_univ_add]

include hM hP hβ in
/-- Lusztig's induction defines a bilinear product on `K`. -/
theorem exists_mul_of_isFrame [Finite Ω] (hI : InductionLaws out inn k ℓ) :
    ∃ mul : LusztigModule out inn k ℓ →ₗ[ℤ[T;T⁻¹]] LusztigModule out inn k ℓ →ₗ[ℤ[T;T⁻¹]]
        LusztigModule out inn k ℓ,
      ∀ (t w : I → ℕ) (A : AdicComplex ℓ (repSpace out inn k t))
        (B : AdicComplex ℓ (repSpace out inn k w)) (hA : lusztigCategory out inn k ℓ t A)
        (hB : lusztigCategory out inn k ℓ w B),
        (∃ D, A.IsInduced B D) ∧ ∀ D, A.IsInduced B D →
          ∃ hD : lusztigCategory out inn k ℓ (t + w) D,
            mul (LusztigModule.of A hA) (LusztigModule.of B hB) = LusztigModule.of D hD := by
  choose N hN using fun x y : Σ d : I → ℕ, CanonicalMember C d =>
    hI.exists_isInduced ((lusztigSheaves_iff_of_isFrame hM (hP x.1)).2 ⟨x.2, ⟨Iso.refl _⟩⟩)
      ((lusztigSheaves_iff_of_isFrame hM (hP y.1)).2 ⟨y.2, ⟨Iso.refl _⟩⟩)
  -- the complex that is induced from two sums of shifts
  have hsum {t w : I → ℕ} {A : AdicComplex ℓ (repSpace out inn k t)}
      {B : AdicComplex ℓ (repSpace out inn k w)} {m m' : ℕ} {a : Fin m → CanonicalMember C t}
      {b : Fin m' → CanonicalMember C w} {n : Fin m → ℤ} {n' : Fin m' → ℤ}
      (e : A ≅ ⨁ fun j => (M t (a j))⟦n j⟧) (e' : B ≅ ⨁ fun j => (M w (b j))⟦n' j⟧) :
      A.IsInduced B (⨁ fun x : Fin m × Fin m' => (N ⟨t, a x.1⟩ ⟨w, b x.2⟩)⟦n x.1 + n' x.2⟧) :=
    (AdicComplex.IsInduced.biproduct (fun a b => hN ⟨t, a⟩ ⟨w, b⟩) a n b n').of_iso e.symm e'.symm
      (Iso.refl _)
  have hNQ (x y : Σ d : I → ℕ, CanonicalMember C d) :
      lusztigCategory out inn k ℓ (x.1 + y.1) (N x y) := by
    obtain ⟨t, a⟩ := x
    obtain ⟨w, b⟩ := y
    obtain ⟨m, ν, p, a', n, r, rfl, rfl, ⟨e⟩⟩ := exists_iso_flagComplex_of_isFrame hM a
    obtain ⟨m', ν', p', b', n', r', rfl, rfl, ⟨e'⟩⟩ := exists_iso_flagComplex_of_isFrame hM b
    obtain ⟨f⟩ := hI.nonempty_iso (lusztigCategory_flagComplex hM hP ν rfl)
      (lusztigCategory_flagComplex hM hP ν' rfl) (hI.flagComplex ν ν') (hsum e e')
    exact lusztigCategory_of_occursUpToShift hM hP
      ((occursUpToShift_biproduct (fun x : Fin p × Fin p' => N ⟨_, a' x.1⟩ ⟨_, b' x.2⟩)
        (fun x => n x.1 + n' x.2) (r, r')).of_iso (Iso.refl _) f.symm)
      (lusztigCategory_flagComplex hM hP _ (sum_flagType_append ν ν'))
  let β' := β.reindex (Equiv.ofBijective _ (bijective_sigma_canonicalMember (C := C))).symm
  have hβ' (x : Σ d : I → ℕ, CanonicalMember C d) :
      β' x = LusztigModule.of (M x.1 x.2) (lusztigCategory_of_isFrame hM hP x.2) :=
    (Module.Basis.reindex_apply _ _ _).trans (hβ x.1 x.2)
  let mul := β'.constr ℤ fun x => β'.constr ℤ fun y => LusztigModule.of (N x y) (hNQ x y)
  have hmul (x y : Σ d : I → ℕ, CanonicalMember C d) :
      mul (LusztigModule.of (M x.1 x.2) (lusztigCategory_of_isFrame hM hP x.2))
        (LusztigModule.of (M y.1 y.2) (lusztigCategory_of_isFrame hM hP y.2)) =
          LusztigModule.of (N x y) (hNQ x y) := by
    rw [← hβ' x, ← hβ' y, Module.Basis.constr_basis, Module.Basis.constr_basis]
  refine ⟨mul, fun t w A B hA hB => ?_⟩
  obtain ⟨m, a, n, ⟨e⟩⟩ := exists_iso_of_lusztigCategory hM hP hA
  obtain ⟨m', b, n', ⟨e'⟩⟩ := exists_iso_of_lusztigCategory hM hP hB
  refine ⟨⟨_, hsum e e'⟩, fun D hD => ?_⟩
  obtain ⟨f⟩ := hI.nonempty_iso hA hB hD (hsum e e')
  have hDQ : lusztigCategory out inn k ℓ (t + w) D := (shiftSums _).prop_of_iso f.symm
    ((shiftSums _).prop_of_isLimit (biproduct.isLimit _) fun x =>
      (shiftSums _).le_shift _ _ (hNQ ⟨t, a x.as.1⟩ ⟨w, b x.as.2⟩))
  refine ⟨hDQ, ?_⟩
  rw [LusztigModule.of_eq_sum hA (fun j => lusztigCategory_of_isFrame hM hP (a j)) e,
    LusztigModule.of_eq_sum hB (fun j => lusztigCategory_of_isFrame hM hP (b j)) e',
    LusztigModule.of_eq_sum hDQ (fun x : Fin m × Fin m' => hNQ ⟨t, a x.1⟩ ⟨w, b x.2⟩) f,
    Fintype.sum_prod_type, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul₂, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [map_smul, smul_smul, ← T_add]
  exact congrArg _ (hmul ⟨t, a j⟩ ⟨w, b j'⟩)

end ComparisonTheorems.GeometricCanonicalBasis
