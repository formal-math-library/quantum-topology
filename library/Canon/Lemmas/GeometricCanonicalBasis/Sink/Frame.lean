import Canon.Lemmas.GeometricCanonicalBasis.BasisEquiv
import Canon.Lemmas.GeometricCanonicalBasis.Frame
import Canon.Lemmas.GeometricCanonicalBasis.Sink.ClosedPart
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Expansion
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Indecomposables

/-!
# The members of a frame in `θ_i^n f`

Let `M` be a frame for the dimension vector `d`. We compare the members `M b` for `b ∈ θ_i^n f` with
the complexes `L_ν` for the sequences `ν` whose product of divided powers lies in `θ_i^n f`.

## Main definitions

* `deepPart`: the complexes that are built from the members of a frame in `θ_i^n f`.

## Main results

* `IsFrame.isSimpleMinded`: the members of a frame have no morphisms of negative degree.
* `IsFrame.deepPart_flagComplex`: the complexes `L_ν` are built from these members.
* `IsFrame.exists_retract`: these members are direct summands, up to shift, of complexes `L_ν` where
  `ν` begins with `(i, n)`.
-/

universe u

open CategoryTheory CategoryTheory.Limits QuantumGroup LusztigAlgebraB FurtherTheorems.CanonicalBasis

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : CartanDatum I} {d : I → ℕ}
  {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)} (hM : IsFrame C M) {i : I}
  {n : ℕ}

/-- The complexes that are built from shifts of the members of a frame in `θ_i^n f`. -/
abbrev deepPart (C : CartanDatum I) (i : I) (n : ℕ)
    (M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)) :
    ObjectProperty (AdicComplex ℓ (repSpace out inn k d)) :=
  (extensionClosure (shiftsIn (fun b : {b : CanonicalMember C d // theta C i ^ n ∣ b.1} => M b)
    Set.univ)).retractClosure

open ObjectProperty in
/-- The complexes that are built from the members of a frame in `θ_i^n f` become fewer when `n`
grows. -/
theorem antitone_deepPart (C : CartanDatum I)
    (M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)) :
    Antitone fun n => deepPart C i n M := fun _ _ h =>
  monotone_retractClosure (extensionClosure_mono fun _ hX => hX.imp id fun ⟨b, r, hr, hX⟩ =>
    ⟨⟨b.1, (pow_dvd_pow _ h).trans b.2⟩, r, hr, hX⟩)

/-- The members of the canonical basis that occur in a sum. -/
theorem theta_pow_dvd_of_sum {m : ℕ} {b : Fin m → CanonicalMember C d} {s : Fin m → ℤ}
    (h : theta C i ^ n ∣ ∑ r, (RatFunc.X : RatFunc ℚ) ^ s r • ((b r).1 : LusztigAlgebraB C))
    (r : Fin m) : theta C i ^ n ∣ (b r).1 := by
  classical
  refine theta_pow_dvd_of_coord_ne_zero (b := ⟨(b r).1, (b r).2.1⟩) h ?_
  rw [map_sum]
  have h₁ (r' : Fin m) : (basis C).coord ⟨(b r).1, (b r).2.1⟩
      ((RatFunc.X : RatFunc ℚ) ^ s r' • ((b r').1 : LusztigAlgebraB C)) =
        if b r' = b r then RatFunc.X ^ s r' else 0 := by
    rw [map_smul]
    split_ifs with h
    · rw [h, coord_self (⟨(b r).1, (b r).2.1⟩ : canonicalBasis C), smul_eq_mul, mul_one]
    · have h' : (⟨(b r').1, (b r').2.1⟩ : canonicalBasis C) ≠ ⟨(b r).1, (b r).2.1⟩ :=
        fun h' => h (Subtype.ext (show (b r').1 = (b r).1 by injection h'))
      rw [not_not.1 (mt eq_of_coord_ne_zero h'), smul_zero]
  rw [Finset.sum_congr rfl fun r' _ => h₁ r', ← Finset.sum_filter]
  exact PositivityRoute.sum_X_zpow_ne_zero _ ⟨r, by simp⟩ _

omit [Finite I] in
/-- A member of the canonical basis in `θ_i^n f` occurs in a product of divided powers that begins
with `θ_i^(n)`. -/
theorem exists_coord_dividedPower_mul_prod_ne_zero {b : canonicalBasis C}
    (h : theta C i ^ n ∣ (b : LusztigAlgebraB C)) : ∃ l : List (I × ℕ),
      (basis C).coord b ((((i, n) :: l).map (dividedPower C)).prod : integralForm C) ≠ 0 := by
  by_contra! h₀
  obtain ⟨y, hy⟩ := dividedPower_dvd h
  have h₁ (x : integralForm C) : (basis C).coord b ((dividedPower C (i, n) * x : integralForm C) :
      LusztigAlgebraB C) = 0 := by
    induction (span_range_prod_dividedPower C).ge (show x ∈ ⊤ from trivial) using
      Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact h₀ l
    | zero => rw [mul_zero, ZeroMemClass.coe_zero, map_zero]
    | add x y _ _ hx hy => rw [mul_add, Subalgebra.coe_add, map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [mul_smul_comm]
      change (basis C).coord b ((a : RatFunc ℚ) • ((dividedPower C (i, n) * x : integralForm C) :
        LusztigAlgebraB C)) = 0
      rw [map_smul, hx, smul_zero]
  have h₂ (x : LusztigAlgebraB C) : (basis C).coord b (dividedPower C (i, n) * x) = 0 := by
    have hx : x ∈ Submodule.span (RatFunc ℚ) (canonicalBasis C) := span_canonicalBasis C ▸ trivial
    induction hx using Submodule.span_induction with
    | mem c hc => exact (congrArg _ (congrArg _ (coe_integralBasis ⟨c, hc⟩).symm)).trans (h₁ _)
    | zero => rw [mul_zero, map_zero]
    | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
  exact one_ne_zero ((coord_self b).symm.trans ((congrArg _ hy).trans (h₂ y)))

include hM

/-- The members of a frame have no morphisms of negative degree, and the nonzero morphisms of degree
zero between them are isomorphisms. -/
theorem IsFrame.isSimpleMinded : IsSimpleMinded M where
  eq_zero b c n f hn := hM.eq_zero f (.inl hn)
  isIso b c f hf := by
    obtain rfl | hbc := eq_or_ne b c
    · obtain ⟨a, rfl⟩ := hM.exists_eq_smul f
      have ha : a ≠ 0 := by
        rintro rfl
        exact hf (zero_smul _ _)
      exact ⟨a⁻¹ • 𝟙 (M b), by simp [smul_smul, ha], by simp [smul_smul, ha]⟩
    · let e := (shiftFunctorZero _ ℤ).symm.app (M c)
      refine (hf ?_).elim
      rw [← cancel_mono e.hom, zero_comp]
      exact hM.eq_zero (f ≫ e.hom) (.inr ⟨rfl, hbc⟩)

/-- The complex `L_ν` is built from the members of the frame in `θ_i^n f` if the product of the
divided powers of `ν` lies there. -/
theorem IsFrame.deepPart_flagComplex {m : ℕ} (ν : Fin m → I × ℕ)
    (hν : ∑ r, flagType ν r = d) (h : theta C i ^ n ∣ dividedMonomial C ν) :
    deepPart C i n M (flagComplex out inn k ℓ d ν) := by
  obtain ⟨m, b, s, ⟨e⟩, hb⟩ := hM.exists_iso ν hν
  rw [hb] at h
  refine ObjectProperty.prop_of_iso _ e.symm
    (ObjectProperty.prop_of_isLimit _ (biproduct.isLimit _) fun r => ?_)
  exact ObjectProperty.le_retractClosure _ _ (le_extensionClosure _
    (shiftsIn_shift (M := fun b : {b : CanonicalMember C d // theta C i ^ n ∣ b.1} => M b)
      ⟨b r.as, theta_pow_dvd_of_sum h r.as⟩ trivial))

omit hM in
/-- The product of the divided powers of `ν` has the weight `∑ a_r i_r`. -/
theorem dividedMonomial_mem_weightSpace {m : ℕ} (ν : Fin m → I × ℕ) : dividedMonomial C ν ∈
    weightSpace C (Finsupp.equivFunOnFinite.symm (∑ r, flagType ν r)) := by
  induction m with
  | zero =>
    have h : dividedMonomial C ν = 1 := by simp [dividedMonomial]
    have h' : Finsupp.equivFunOnFinite.symm (∑ r, flagType ν r) = 0 := by ext; simp
    rw [h, h']
    exact one_mem_weightSpace C
  | succ m ih =>
    have h : dividedMonomial C ν =
        dividedPower C (ν 0) * dividedMonomial C (fun r => ν r.succ) := by
      simp [dividedMonomial, List.ofFn_succ]
    have h' : Finsupp.equivFunOnFinite.symm (∑ r, flagType ν r) = Finsupp.single (ν 0).1 (ν 0).2 +
        Finsupp.equivFunOnFinite.symm (∑ r, flagType (fun r => ν r.succ) r) := by
      classical
      ext j
      simp [Fin.sum_univ_succ, flagType, Finsupp.single_eq_pi_single]
    rw [h, h']
    exact mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C _ _ _) (ih _)

/-- A member of the frame in `θ_i^n f` is a direct summand, up to shift, of a complex `L_ν` where
`ν` begins with `(i, n)`. -/
theorem IsFrame.exists_retract {b : CanonicalMember C d} (h : theta C i ^ n ∣ b.1) :
    ∃ (m : ℕ) (ν : Fin (m + 1) → I × ℕ) (s : ℤ), ν 0 = (i, n) ∧ ∑ r, flagType ν r = d ∧
      Nonempty (Retract (M b) ((flagComplex out inn k ℓ d ν)⟦s⟧)) := by
  classical
  obtain ⟨l, hl⟩ := exists_coord_dividedPower_mul_prod_ne_zero (b := ⟨b.1, b.2.1⟩) h
  have h₀ : b.1 ≠ 0 := basis_apply (⟨b.1, b.2.1⟩ : canonicalBasis C) ▸ (basis C).ne_zero _
  have h₁ : ∑ r, flagType ((i, n) :: l).get r = d := by
    have h₂ := dividedMonomial_mem_weightSpace (C := C) ((i, n) :: l).get
    have h₃ : (basis C).coord ⟨b.1, b.2.1⟩ (dividedMonomial C ((i, n) :: l).get) ≠ 0 := by
      rwa [dividedMonomial_eq, List.ofFn_get]
    exact Finsupp.equivFunOnFinite.symm.injective (eq_of_mem_weightSpace h₀
      (mem_weightSpace_of_coord_ne_zero h₂ h₃) b.2.2)
  obtain ⟨m, b', s, ⟨e⟩, h⟩ := hM.exists_iso ((i, n) :: l).get h₁
  rw [← List.ofFn_get ((i, n) :: l), ← dividedMonomial_eq, h, map_sum] at hl
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  rw [map_smul] at hr
  have hb : (⟨(b' r).1, (b' r).2.1⟩ : canonicalBasis C) = ⟨b.1, b.2.1⟩ :=
    eq_of_coord_ne_zero (right_ne_zero_of_smul hr)
  obtain rfl : b' r = b := Subtype.ext (by injection hb)
  refine ⟨l.length, ((i, n) :: l).get, -s r, rfl, h₁, ⟨?_⟩⟩
  exact (Retract.ofIso (shiftShiftNeg (M (b' r)) (s r)).symm).trans
    ((Retract.trans ⟨biproduct.ι (fun r => (M (b' r))⟦s r⟧) r, biproduct.π _ r, by simp⟩
      (.ofIso e.symm)).map (shiftFunctor _ (-s r)))

end ComparisonTheorems.GeometricCanonicalBasis
