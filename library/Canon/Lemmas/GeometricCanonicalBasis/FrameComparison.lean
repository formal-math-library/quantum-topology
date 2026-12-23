import Canon.Crystal.GlobalBasis
import Canon.Lemmas.GeometricCanonicalBasis.FrameAlgebra
import Canon.Lemmas.GeometricCanonicalBasis.ModuleClasses
import Canon.FurtherNotions.GeometricCanonicalBasis.GraphCartanDatum
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The canonical basis and frames

Let there be frames of simple perverse sheaves for all dimension vectors of a quiver without loops.
Then the canonical basis defined by perverse sheaves is the one defined by the bar involution.
-/

universe w u v

open CategoryTheory CategoryTheory.Limits QuantumGroup LusztigAlgebraB LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
  {C : CartanDatum I}
  {M : ∀ d : I → ℕ, CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}
  (hM : ∀ d, IsFrame C (M d)) (hP : ∀ d b, (M d b).IsSimplePerverse)
  {β : Module.Basis (canonicalBasis C) ℤ[T;T⁻¹] (LusztigModule out inn k ℓ)}
  (hβ : ∀ (d : I → ℕ) (b : CanonicalMember C d),
    β ⟨b.1, b.2.1⟩ = LusztigModule.of (M d b) (lusztigCategory_of_isFrame hM hP b))

include hβ in
/-- The canonical basis consists of the elements that correspond to classes of simple perverse
sheaves. -/
theorem exists_lusztigSheaves_iff_of_isFrame {b : integralForm C} :
    (∃ (d : I → ℕ) (P : AdicComplex ℓ (repSpace out inn k d))
      (hP : lusztigCategory out inn k ℓ d P), lusztigSheaves out inn k ℓ d P ∧
        basisEquiv β b = LusztigModule.of P hP) ↔ b.1 ∈ canonicalBasis C := by
  constructor
  · rintro ⟨d, P, hPQ, hPd, h⟩
    obtain ⟨b', ⟨e⟩⟩ := (lusztigSheaves_iff_of_isFrame hM (hP d)).1 hPd
    rw [LusztigModule.of_eq_of_iso hPQ (lusztigCategory_of_isFrame hM hP b') e, ← hβ,
      ← basisEquiv_integralBasis] at h
    have h' : b.1 = b'.1 := (congrArg Subtype.val ((basisEquiv β).injective h)).trans
      (coe_integralBasis ⟨b'.1, b'.2.1⟩)
    exact h' ▸ b'.2.1
  · intro hb
    obtain ⟨⟨d, b'⟩, h⟩ := (bijective_sigma_canonicalMember (C := C)).2 ⟨b.1, hb⟩
    have h' : b'.1 = b.1 := congrArg Subtype.val h
    refine ⟨d, M d b', lusztigCategory_of_isFrame hM hP b',
      (lusztigSheaves_iff_of_isFrame hM (hP d)).2 ⟨b', ⟨Iso.refl _⟩⟩, ?_⟩
    rw [← hβ, ← basisEquiv_integralBasis]
    exact congrArg _ (Subtype.ext (h'.symm.trans (coe_integralBasis ⟨b'.1, b'.2.1⟩).symm))

variable [Finite Ω]

open FurtherTheorems.CanonicalBasis in
include hβ in
/-- The isomorphism of the integral form with `K` respects Lusztig's induction. -/
theorem basisEquiv_mul_of_isFrame (hI : InductionLaws out inn k ℓ)
    {mul : LusztigModule out inn k ℓ →ₗ[ℤ[T;T⁻¹]] LusztigModule out inn k ℓ →ₗ[ℤ[T;T⁻¹]]
      LusztigModule out inn k ℓ}
    (hmul : ∀ (t w : I → ℕ) (A : AdicComplex ℓ (repSpace out inn k t))
      (B : AdicComplex ℓ (repSpace out inn k w)) (hA : lusztigCategory out inn k ℓ t A)
      (hB : lusztigCategory out inn k ℓ w B),
      (∃ D, A.IsInduced B D) ∧ ∀ D, A.IsInduced B D →
        ∃ hD : lusztigCategory out inn k ℓ (t + w) D,
          mul (LusztigModule.of A hA) (LusztigModule.of B hB) = LusztigModule.of D hD)
    (x y : integralForm C) : basisEquiv β (x * y) = mul (basisEquiv β x) (basisEquiv β y) := by
  refine basisEquiv_mul β (fun l l' => ?_) x y
  obtain ⟨h, h'⟩ := (hmul _ _ _ _ (lusztigCategory_flagComplex hM hP l.get rfl)
    (lusztigCategory_flagComplex hM hP l'.get rfl)).2 _ (hI.flagComplex l.get l'.get)
  rw [lusztigModule_of_flagComplex hM hP hβ l.get rfl,
    lusztigModule_of_flagComplex hM hP hβ l'.get rfl,
    lusztigModule_of_flagComplex hM hP hβ _ (sum_flagType_append l.get l'.get),
    List.ofFn_fin_append, List.ofFn_get, List.ofFn_get] at h'
  exact h'.symm

/-- A bilinear product that is associative and has a unit makes a module an algebra. -/
theorem exists_algCat {R : Type*} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (hmul : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hone : ∃ e, ∀ x, mul e x = x ∧ mul x e = x) :
    ∃ (K : AlgCat.{w} R) (e : M ≃ₗ[R] K), ∀ x y, e (mul x y) = e x * e y := by
  obtain ⟨e, he⟩ := hone
  let _ : Ring M :=
    { (inferInstance : AddCommGroup M) with
      mul := fun x y => mul x y
      one := e
      mul_assoc := hmul
      one_mul := fun x => (he x).1
      mul_one := fun x => (he x).2
      left_distrib := fun x y z => map_add (mul x) y z
      right_distrib := fun x y z => LinearMap.map_add₂ mul x y z
      zero_mul := fun x => LinearMap.map_zero₂ mul x
      mul_zero := fun x => map_zero (mul x) }
  let _ : Algebra R M := .ofModule (fun r x y => LinearMap.map_smul₂ mul r x y)
    (fun r x y => map_smul (mul x) r y)
  exact ⟨.of R M, .refl R M, fun _ _ => rfl⟩

open Classical FurtherTheorems.CanonicalBasis in
/-- Lusztig's theorem for a quiver with frames: the Grothendieck group is an algebra that is
isomorphic to Lusztig's integral form, and the classes of the simple perverse sheaves correspond to
the elements of the canonical basis. -/
theorem geometricBasis_eq_canonicalBasis_of_isFrame (hloop : ∀ h, out h ≠ inn h)
    {M : ∀ d : I → ℕ, CanonicalMember (graphCartanDatum out inn hloop) d →
      AdicComplex ℓ (repSpace out inn k d)}
    (hM : ∀ d, IsFrame (graphCartanDatum out inn hloop) (M d))
    (hP : ∀ d b, (M d b).IsSimplePerverse) (hI : InductionLaws out inn k ℓ)
    (hone : ∀ (i : I) (n : ℕ), Nonempty (flagComplex out inn k ℓ (Pi.single i n) ![(i, n)] ≅
      AdicComplex.constant ℓ _)) :
    ∃ (K : AlgCat.{u + 2} ℤ[T;T⁻¹]) (e : LusztigModule out inn k ℓ ≃ₗ[ℤ[T;T⁻¹]] K),
      (∀ (t w : I → ℕ) (A : AdicComplex ℓ (repSpace out inn k t))
        (B : AdicComplex ℓ (repSpace out inn k w)) (hA : lusztigCategory out inn k ℓ t A)
        (hB : lusztigCategory out inn k ℓ w B),
        (∃ C, A.IsInduced B C) ∧ ∀ C, A.IsInduced B C →
          ∃ hC : lusztigCategory out inn k ℓ (t + w) C,
            e (LusztigModule.of A hA) * e (LusztigModule.of B hB) = e (LusztigModule.of C hC)) ∧
      let C := graphCartanDatum out inn hloop
      let IsLusztigIso (Φ : LusztigAlgebraB.integralForm C ≃+* K) : Prop :=
        (∀ x y : LusztigAlgebraB.integralForm C, x.1 = (RatFunc.X : RatFunc ℚ) • y.1 →
          (T 1 : ℤ[T;T⁻¹]) • Φ x = Φ y) ∧
        ∀ (i : I) (n : ℕ) (x : LusztigAlgebraB.integralForm C),
          x.1 = dividedPowerB (.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta C i) n →
              ∃ h, Φ x = e (LusztigModule.of (d := Pi.single i n) (AdicComplex.constant ℓ _) h)
      (∃! Φ, IsLusztigIso Φ) ∧ ∀ Φ, IsLusztigIso Φ →
        let B : Set (LusztigAlgebraB C) := (↑) '' (Φ ⁻¹' {x | ∃ (d : I → ℕ)
          (P : AdicComplex ℓ (repSpace out inn k d)) (hP : lusztigCategory out inn k ℓ d P),
            lusztigSheaves out inn k ℓ d P ∧ x = e (LusztigModule.of P hP)})
        B = LusztigAlgebraB.canonicalBasis C ∧
        ∀ (P : Type v) [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam),
          {x | x ≠ 0 ∧ ∃ b ∈ B, x = b • IntegrableModule.vector W lam hlam} =
            IntegrableModule.canonicalBasis W lam hlam := by
  obtain ⟨β, hβ⟩ := exists_basis_lusztigModule_of_isFrame hM hP
  obtain ⟨mul, hmul⟩ := exists_mul_of_isFrame hM hP hβ hI
  have hγ := basisEquiv_mul_of_isFrame hM hP hβ hI hmul
  obtain ⟨K, e, he⟩ := exists_algCat mul (fun x y z => by
      obtain ⟨x, rfl⟩ := (basisEquiv β).surjective x
      obtain ⟨y, rfl⟩ := (basisEquiv β).surjective y
      obtain ⟨z, rfl⟩ := (basisEquiv β).surjective z
      rw [← hγ, ← hγ, ← hγ, ← hγ, mul_assoc])
    ⟨basisEquiv β 1, fun x => by
      obtain ⟨x, rfl⟩ := (basisEquiv β).surjective x
      rw [← hγ, ← hγ, one_mul, mul_one]
      exact ⟨rfl, rfl⟩⟩
  refine ⟨K, e, fun t w A B hA hB => ⟨(hmul t w A B hA hB).1, fun D hD => ?_⟩, ?_⟩
  · obtain ⟨h, h'⟩ := (hmul t w A B hA hB).2 D hD
    exact ⟨h, by rw [← he, h']⟩
  intro C IsLusztigIso
  have hdiv (i : I) (n : ℕ) (x : integralForm C) :
      x.1 = dividedPowerB (genericParameter ℚ) (theta C i) n ↔ x = dividedPower C (i, n) := by
    have h : (dividedPower C (i, n)).1 = dividedPowerB (genericParameter ℚ) (theta C i) n :=
      congrArg (fun v => dividedPowerB v (theta C i) n) (pow_one (genericParameter ℚ))
    rw [← h, Subtype.ext_iff]
  have hdiv' (i : I) (n : ℕ) : ∃ h, basisEquiv β (dividedPower C (i, n)) =
      LusztigModule.of (d := Pi.single i n) (AdicComplex.constant ℓ _) h := by
    obtain ⟨e⟩ := hone i n
    have hν : ∑ r, flagType ![(i, n)] r = Pi.single i n := by simp [flagType]
    have h := lusztigCategory_flagComplex hM hP ![(i, n)] hν
    refine ⟨(lusztigCategory out inn k ℓ _).prop_of_iso e h, ?_⟩
    rw [← LusztigModule.of_eq_of_iso h _ e, lusztigModule_of_flagComplex hM hP hβ _ hν]
    simp [C]
  let Γ : integralForm C ≃+* K :=
    { (basisEquiv β).trans e.toAddEquiv with
      map_mul' := fun x y => (congrArg e (hγ x y)).trans (he _ _) }
  have hiso : IsLusztigIso Γ := by
    refine ⟨fun x y h => ?_, fun i n x hx => ?_⟩
    · exact (e.map_smul _ _).symm.trans (congrArg e (T_smul_basisEquiv β h))
    · obtain ⟨h, h'⟩ := hdiv' i n
      exact ⟨h, congrArg e (((hdiv i n x).1 hx ▸ h' :))⟩
  have huniq (Φ) (hΦ : IsLusztigIso Φ) : Φ = Γ := by
    have h := eq_basisEquiv β hγ (Φ := Φ.toAddEquiv.trans e.symm.toAddEquiv)
      (fun x y => e.injective ?_) (fun x y h => e.injective ?_) fun p => e.injective ?_
    · exact RingEquiv.ext fun x => (e.apply_symm_apply _).symm.trans (congrArg (fun Ψ => e (Ψ x)) h)
    · rw [he]
      simp
    · rw [map_smul]
      simpa using hΦ.1 x y h
    · obtain ⟨h, h'⟩ := hΦ.2 p.1 p.2 _ ((hdiv p.1 p.2 _).2 rfl)
      obtain ⟨h₁, h₂⟩ := hdiv' p.1 p.2
      rw [h₂]
      simpa using h'
  refine ⟨⟨_, hiso, huniq⟩, fun Φ hΦ => ?_⟩
  obtain rfl := huniq Φ hΦ
  intro B
  have h : B = canonicalBasis C := by
    ext b
    constructor
    · rintro ⟨b, ⟨d, P, hPQ, hPd, h⟩, rfl⟩
      exact (exists_lusztigSheaves_iff_of_isFrame hM hP hβ).1 ⟨d, P, hPQ, hPd, e.injective h⟩
    · intro hb
      obtain ⟨d, P, hPQ, hPd, h⟩ := (exists_lusztigSheaves_iff_of_isFrame hM hP hβ
        (b := integralBasis C ⟨b, hb⟩)).2 ((coe_integralBasis ⟨b, hb⟩).symm ▸ hb)
      exact ⟨_, ⟨d, P, hPQ, hPd, congrArg e h⟩, coe_integralBasis ⟨b, hb⟩⟩
  refine ⟨h, fun P _ W lam hlam => ?_⟩
  rw [h]
  rfl

end ComparisonTheorems.GeometricCanonicalBasis
