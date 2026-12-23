import Canon.Lemmas.GeometricCanonicalBasis.Line.LineDuality
import Canon.Lemmas.GeometricCanonicalBasis.Stout

/-!
# Stout perverse sheaves on a line

The inverse image of a stout perverse sheaf on an affine line, shifted by one, is stout.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Scheme.{u}} {P : AdicComplex ℓ S}

/-- A morphism to a shift of a perverse sheaf. -/
theorem AdicComplex.IsPerverse.eq_zero_of_shift (hP : P.IsPerverse) {N : AdicComplex ℓ S}
    (hN : N.IsConstructible) (hN' : N.SupportLE (-2)) (h : N ⟶ P⟦(1 : ℤ)⟧) : h = 0 := by
  have := hP.eq_zero _ (h⟦(-1 : ℤ)⟧' ≫ (shiftShiftNeg P (1 : ℤ)).hom) (isConstructible_shift hN _)
    (supportLE_shift_iff.2 hN')
  refine (shiftFunctor (AdicComplex ℓ S) (-1 : ℤ)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono (shiftShiftNeg P (1 : ℤ)).hom, zero_comp]
  exact this

/-- A nonzero morphism from a complex with small supports to the shift of a stout one has a cone
with smaller supports. -/
theorem AdicComplex.IsStout.supportLE_of_shift (hP : P.IsStout) {N C : AdicComplex ℓ S}
    (hN : N.IsConstructible) (hN' : N.SupportLE (-1)) {h : N ⟶ P⟦(1 : ℤ)⟧} (hh : h ≠ 0)
    {c : P⟦(1 : ℤ)⟧ ⟶ C} {δ : C ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk h c δ ∈ distTriang _) :
    C.SupportLE (-2) := by
  have := mk_mem_distTriang_of_iso (shiftShiftNeg P (1 : ℤ)).symm
    (Triangle.shift_distinguished _ hT (-1))
  refine (supportLE_shift_iff (m := -1) (n := -1)).1 (hP.supportLE _ _ _ this
    (isConstructible_shift hN _) (supportLE_shift_iff.2 hN') fun h₀ ↦ hh ?_)
  refine (shiftFunctor (AdicComplex ℓ S) (-1 : ℤ)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono (shiftShiftNeg P (1 : ℤ)).hom, zero_comp]
  have h₁ : ((-1 : ℤ).negOnePow • h⟦(-1 : ℤ)⟧' ) ≫ (shiftShiftNeg P (1 : ℤ)).hom = 0 := h₀
  rwa [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.neg_comp,
    neg_eq_zero] at h₁

variable {k : Type u} [Field k]

/-- The inverse image on a line of a complex with small supports. -/
theorem supportLE_pullback_line (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] {N : AdicComplex ℓ S}
    {n m : ℤ} (hN : N.SupportLE n) (h : n + 1 = m) :
    ((AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj N).SupportLE m := by
  have := smoothOfRelativeDimension_line S
  subst h
  exact supportLE_pullback s (𝔸(PUnit.{u + 1}; S) ↘ S) (d := 1) (pointDim_le_add s _ 1) hN

/-- **Stout perverse sheaves on a line**: the inverse image of a stout perverse sheaf on an affine
line, shifted by one, is stout. -/
theorem isStout_pullback_line [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (hP : P.IsStout) : AdicComplex.IsStout
      (((AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj P)⟦(1 : ℤ)⟧) := by
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  have := QuasiCompact.compactSpace_of_compactSpace s
  refine ⟨⟨isConstructible_shift (hP.isPerverse.isConstructible.pullback _) 1,
    supportLE_shift_iff.2 (supportLE_pullback_line s hP.isPerverse.supportLE rfl),
    fun L f hL hL' ↦ ?_⟩, fun h ↦ ?_, fun {L C} f g δ hT hL hL' hf ↦ ?_⟩
  · obtain ⟨N, η, hη⟩ := exists_isLineUnit s hL
    let i := ((AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).commShiftIso (1 : ℤ)).app P
    obtain ⟨h, hh⟩ := hη.exists_eq (f ≫ i.inv)
      (isConstructible_shift hP.isPerverse.isConstructible 1)
    rw [← cancel_mono i.inv, ← hh, hP.isPerverse.eq_zero_of_shift hη.1 (hη.supportLE s hL hL') h,
      Functor.map_zero, comp_zero, zero_comp]
  · exact hP.not_isZero ((plus_isZero_iff P).2 fun n ↦
      isZero_of_isZero_pullback ℓ (f := 𝔸(PUnit.{u + 1}; S) ↘ S)
        ((Functor.map_isZero (Plus.homologyFunctor _ (n - 1)) h).of_iso
          (((AdicComplex.pullbackHomologyIso ℓ _ n).app P).symm ≪≫
            (homologyShiftIso _ 1 (n - 1) n (by lia)).symm)))
  · obtain ⟨N, η, hη⟩ := exists_isLineUnit s hL
    let F := AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)
    let i := (F.commShiftIso (1 : ℤ)).app P
    obtain ⟨h, hh⟩ := hη.exists_eq (f ≫ i.inv)
      (isConstructible_shift hP.isPerverse.isConstructible 1)
    have comm : η ≫ F.map h ≫ i.hom = f := by
      rw [← Category.assoc]
      exact i.eq_comp_inv.1 hh
    have h₀ : h ≠ 0 := fun h₀ ↦ hf (by rw [← comm, h₀, F.map_zero, zero_comp, comp_zero])
    obtain ⟨D, d, d', hD⟩ := distinguished_cocone_triangle h
    obtain ⟨E, e, e', hE⟩ := distinguished_cocone_triangle η
    have hD' := mk_mem_distTriang_of_iso i.symm (F.map_distinguished _ hD)
    have h₁ : E.SupportLE (-1) := hη.supportLE_cone s hL hL' hE
    have h₂ : (F.obj D).SupportLE (-1) := supportLE_pullback_line s
      (hP.supportLE_of_shift hη.1 (hη.supportLE s hL hL') h₀ hD) (by lia)
    let o := Triangulated.someOctahedron comm hE hD' hT
    exact supportLE_of_distTriang (𝔸(PUnit.{u + 1}; S) ↘ S ≫ s) (T := o.triangle) o.mem h₁ h₂

end ComparisonTheorems.GeometricCanonicalBasis
