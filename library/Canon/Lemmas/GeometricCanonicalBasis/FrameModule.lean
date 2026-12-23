import Canon.Lemmas.GeometricCanonicalBasis.FrameSheaves
import Canon.Lemmas.GeometricCanonicalBasis.ModuleBasis

/-!
# The Grothendieck group of Lusztig's complexes and frames

Let there be frames of simple perverse sheaves for all dimension vectors. Then the classes of their
members form a basis of the module `K` over `ℤ[v, v⁻¹]` that is indexed by the canonical basis.
-/

universe u

open CategoryTheory CategoryTheory.Limits QuantumGroup LusztigAlgebraB KTheory LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : CartanDatum I}

/-- The class in `K` of a direct sum of shifts. -/
theorem LusztigModule.of_eq_sum {d : I → ℕ} {A : AdicComplex ℓ (repSpace out inn k d)}
    (hA : lusztigCategory out inn k ℓ d A) {J : Type} [Fintype J]
    {L : J → AdicComplex ℓ (repSpace out inn k d)} (hL : ∀ j, lusztigCategory out inn k ℓ d (L j))
    {n : J → ℤ} (e : A ≅ ⨁ fun j => (L j)⟦n j⟧) :
    LusztigModule.of A hA = ∑ j, (T (n j) : ℤ[T;T⁻¹]) • LusztigModule.of (L j) (hL j) := by
  classical
  let P := lusztigCategory out inn k ℓ d
  let X (j : J) : P.FullSubcategory := ⟨L j, hL j⟩
  have h : SplitK0.of ⟨A, hA⟩ = ∑ j, (T (n j) : ℤ[T;T⁻¹]) • SplitK0.of (X j) := by
    rw [SplitK0.of_iso (P.isoMk (Y := ⨁ fun j => (X j)⟦n j⟧) (e ≪≫ biproduct.mapIso (fun j =>
      ((P.ι.commShiftIso (n j)).app (X j)).symm) ≪≫ (P.ι.mapBiproduct _).symm)),
      SplitK0.of_biproduct]
    exact Finset.sum_congr rfl fun j _ => (SplitK0.T_smul_of _ _).symm
  exact (congrArg (DirectSum.lof ℤ[T;T⁻¹] (I → ℕ) (fun d => SplitK0 (lusztigCategory out inn k ℓ
    d).FullSubcategory) d) h).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ =>
      map_smul _ _ _))

open FurtherTheorems.CanonicalBasis in
/-- Every member of the canonical basis has exactly one weight. -/
theorem bijective_sigma_canonicalMember : Function.Bijective
    fun x : Σ d : I → ℕ, CanonicalMember C d => (⟨x.2.1, x.2.2.1⟩ : canonicalBasis C) := by
  constructor
  · rintro ⟨d, b⟩ ⟨d', b'⟩ h
    have hb : b.1 = b'.1 := congrArg Subtype.val h
    obtain rfl : d = d' := Finsupp.equivFunOnFinite.symm.injective (eq_of_mem_weightSpace
      (basis_apply (⟨b.1, b.2.1⟩ : canonicalBasis C) ▸ (basis C).ne_zero _) b.2.2 (hb ▸ b'.2.2))
    rw [Subtype.ext hb]
  · intro b
    obtain ⟨ξ, hξ⟩ := exists_mem_weightSpace_of_mem_globalBasis
      (IntegrableModule.RootForm.loopOutput C) (globalInv C) (mem_globalBasis b)
    exact ⟨⟨Finsupp.equivFunOnFinite ξ, b.1, b.2, by rwa [Equiv.symm_apply_apply]⟩, rfl⟩

open FurtherTheorems.CanonicalBasis in
/-- There are members of the canonical basis of every weight. -/
instance (d : I → ℕ) : Nonempty (CanonicalMember C d) := by
  classical
  have h (s : Multiset I) : ∃ x ∈ weightSpace C s.toFinsupp, x ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty =>
      exact ⟨1, map_zero (Multiset.toFinsupp (α := I)) ▸ one_mem_weightSpace C, one_ne_zero⟩
    | cons i s ih =>
      obtain ⟨x, hx, h0⟩ := ih
      refine ⟨kashiwaraF C i x, ?_, fun h =>
        h0 (kashiwaraF_injective C i (h.trans (map_zero _).symm))⟩
      rw [← Multiset.singleton_add, add_comm, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      exact kashiwaraF_mem_weightSpace C i hx
  obtain ⟨x, hx, h0⟩ := h (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm d))
  rw [Finsupp.toMultiset_toFinsupp] at hx
  obtain ⟨b, hb⟩ : ∃ b, (basis C).coord b x ≠ 0 := by
    by_contra! h
    exact h0 ((basis C).ext_elem fun b => (h b).trans (by simp))
  exact ⟨b, b.2, mem_weightSpace_of_coord_ne_zero hx hb⟩

variable {M : ∀ d : I → ℕ, CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}
  (hM : ∀ d, IsFrame C (M d)) (hP : ∀ d b, (M d b).IsSimplePerverse)

include hM hP

/-- The members of a frame lie in the category `Q_V`. -/
theorem lusztigCategory_of_isFrame {d : I → ℕ} (b : CanonicalMember C d) :
    lusztigCategory out inn k ℓ d (M d b) :=
  le_shiftSums _ _ ((lusztigSheaves_iff_of_isFrame hM (hP d)).2 ⟨b, ⟨Iso.refl _⟩⟩)

/-- The objects of `Q_V` are the finite direct sums of shifts of members of the frame. -/
theorem exists_iso_of_lusztigCategory {d : I → ℕ} {A : AdicComplex ℓ (repSpace out inn k d)}
    (hA : lusztigCategory out inn k ℓ d A) :
    ∃ (n : ℕ) (b : Fin n → CanonicalMember C d) (s : Fin n → ℤ),
      Nonempty (A ≅ ⨁ fun r => (M d (b r))⟦s r⟧) := by
  obtain ⟨n, L, s, hL, ⟨e⟩⟩ := hA
  choose b hb using fun r => (lusztigSheaves_iff_of_isFrame hM (hP d)).1 (hL r)
  exact ⟨n, b, s, ⟨e ≪≫ biproduct.mapIso fun r => (shiftFunctor _ (s r)).mapIso (hb r).some⟩⟩

/-- What occurs up to shift in an object of `Q_V` lies in `Q_V`. -/
theorem lusztigCategory_of_occursUpToShift {d : I → ℕ}
    {A B : AdicComplex ℓ (repSpace out inn k d)} (h : OccursUpToShift A B)
    (hB : lusztigCategory out inn k ℓ d B) : lusztigCategory out inn k ℓ d A := by
  obtain ⟨n, b, s, e⟩ := exists_iso_of_lusztigCategory hM hP hB
  obtain ⟨n', L, s', hL, e'⟩ := shiftSums_of_occursUpToShift (P := fun P => ∃ b, P = M d b)
    (fun _ ⟨b, hb⟩ => hb ▸ (hM d).isLocalRing_end b) h
    ⟨n, fun r => M d (b r), s, fun r => ⟨b r, rfl⟩, e⟩
  refine ⟨n', L, s', fun r => ?_, e'⟩
  obtain ⟨b, hb⟩ := hL r
  exact (lusztigSheaves_iff_of_isFrame hM (hP d)).2 ⟨b, ⟨eqToIso hb⟩⟩

/-- The classes of the members of all frames form a basis of `K` that is indexed by the canonical
basis. -/
theorem exists_basis_lusztigModule_of_isFrame :
    ∃ β : Module.Basis (canonicalBasis C) ℤ[T;T⁻¹] (LusztigModule out inn k ℓ),
      ∀ (d : I → ℕ) (b : CanonicalMember C d),
        β ⟨b.1, b.2.1⟩ = LusztigModule.of (M d b) (lusztigCategory_of_isFrame hM hP b) := by
  obtain ⟨β, hβ⟩ := exists_basis_lusztigModule M
    (fun d b => (lusztigSheaves_iff_of_isFrame hM (hP d)).2 ⟨b, ⟨Iso.refl _⟩⟩)
    (fun d X => (lusztigSheaves_iff_of_isFrame hM (hP d)).1) (fun d => (hM d).isLocalRing_end)
    (fun d b b' s ⟨e⟩ => (hM d).eq_of_iso e)
  let e := Equiv.ofBijective _ (bijective_sigma_canonicalMember (C := C))
  exact ⟨β.reindex e, fun d b => (Module.Basis.reindex_apply _ _ _).trans
    ((congrArg β (e.symm_apply_apply ⟨d, b⟩)).trans (hβ d b))⟩

end ComparisonTheorems.GeometricCanonicalBasis
