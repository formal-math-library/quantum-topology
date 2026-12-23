import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.InducedComplex

/-!
# Lusztig's induction is additive

Derived tensor products commute with finite direct sums. So do the other functors in the definition
of Lusztig's induction. Hence the induction commutes with finite direct sums and with shifts.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.symmetricCategory AdicSheaf.monoidalPreadditive Abelian.hasFiniteBiproducts

section KFlat

open MonoidalCategory HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C] {J : Type} [Finite J]

/-- The tensor product of complexes commutes with finite direct sums in the first factor. -/
noncomputable def tensorObjBiproductIso (K : J → CochainComplex C ℤ) (L : CochainComplex C ℤ) :
    tensorObj (⨁ K) L ≅ ⨁ fun j => tensorObj (K j) L :=
  ((curriedTensor C).map₂CochainComplex.flip.obj L).mapBiproduct K

/-- A finite direct sum of K-flat complexes is K-flat. -/
theorem isKFlat_biproduct {K : J → CochainComplex C ℤ} (hK : ∀ j, (K j).IsKFlat) :
    CochainComplex.IsKFlat (⨁ K) := by
  intro L _ hL n
  refine ExactAt.of_iso ?_ (tensorObjBiproductIso K L).symm
  have h j := hK j L hL n
  simp only [exactAt_iff_isZero_homology] at h ⊢
  refine IsZero.of_iso ?_ ((homologyFunctor C (ComplexShape.up ℤ) n).mapBiproduct _)
  exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => (h j).eq_of_tgt _ _)

end KFlat

variable {ℓ : ℕ} [Fact ℓ.Prime] {J : Type} [Finite J]

/-- The derived tensor product commutes with finite direct sums. -/
theorem AdicComplex.IsTensorProduct.biproduct {X : Scheme.{u}} {K M : J → AdicComplex ℓ X}
    {L : AdicComplex ℓ X} (hL : ∃ K M, IsTensorProduct K L M)
    (h : ∀ j, IsTensorProduct (K j) L (M j)) : IsTensorProduct (⨁ K) L (⨁ M) := by
  obtain ⟨K₀, M₀, P₀, Q, -, hQ, -, ⟨b⟩, -⟩ := hL
  choose P Q' hP hQ' a b' c using h
  have e j := nonempty_tensorObj_iso₂ (K := P j) hQ (hP j) (Iso.refl _) (b ≪≫ (b' j).some.symm)
  exact ⟨_, Q, isKFlat_biproduct hP, hQ,
    ⟨DerivedCategory.Q.mapBiproduct P ≪≫ biproduct.mapIso (fun j => (a j).some) ≪≫
      (DerivedCategory.Plus.ι.mapBiproduct K).symm⟩, ⟨b⟩,
    ⟨DerivedCategory.Q.mapIso (tensorObjBiproductIso P Q) ≪≫ DerivedCategory.Q.mapBiproduct _ ≪≫
      biproduct.mapIso (fun j => (e j).some ≪≫ (c j).some) ≪≫
      (DerivedCategory.Plus.ι.mapBiproduct M).symm⟩⟩

section Induction

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  {t w : I → ℕ}

namespace AdicComplex.IsInduced

/-- Lusztig's induction commutes with shifts of the two complexes. -/
theorem shift {A : AdicComplex ℓ (repSpace out inn k t)} {B : AdicComplex ℓ (repSpace out inn k w)}
    {C : AdicComplex ℓ (repSpace out inn k (t + w))} (h : A.IsInduced B C) (m n : ℤ) :
    IsInduced (A⟦m⟧) (B⟦n⟧) (C⟦m + n⟧) :=
  ((h.shift_left m).shift_right n).of_iso (Iso.refl _) (Iso.refl _) (shiftAdd _ m n).symm

/-- Lusztig's induction commutes with finite direct sums in the first complex. -/
theorem biproduct_left {A : J → AdicComplex ℓ (repSpace out inn k t)}
    {B : AdicComplex ℓ (repSpace out inn k w)} {C : J → AdicComplex ℓ (repSpace out inn k (t + w))}
    (hB : ∃ A C, IsInduced (t := t) A B C) (h : ∀ j, (A j).IsInduced B (C j)) :
    (⨁ A).IsInduced B (⨁ C) := by
  obtain ⟨A₀, C₀, M₀, -, hT₀, -⟩ := hB
  choose M hM hT e using h
  refine ⟨⨁ M, (shiftSums _).prop_of_isLimit (biproduct.isLimit _) fun j => hM j.as, ?_, ?_⟩
  · exact (IsTensorProduct.biproduct ⟨_, _, hT₀⟩ hT).of_iso ((pullback ℓ _).mapBiproduct A).symm
      (Iso.refl _) ((pullback ℓ _).mapBiproduct M).symm
  · exact ⟨biproduct.mapIso (fun j => (e j).some) ≪≫
      ((pushforward ℓ _ ⋙ shiftFunctor _ _).mapBiproduct M).symm⟩

/-- Lusztig's induction commutes with finite direct sums in the second complex. -/
theorem biproduct_right {A : AdicComplex ℓ (repSpace out inn k t)}
    {B : J → AdicComplex ℓ (repSpace out inn k w)}
    {C : J → AdicComplex ℓ (repSpace out inn k (t + w))}
    (hA : ∃ B C, IsInduced (w := w) A B C) (h : ∀ j, A.IsInduced (B j) (C j)) :
    A.IsInduced (⨁ B) (⨁ C) := by
  obtain ⟨B₀, C₀, M₀, -, hT₀, -⟩ := hA
  choose M hM hT e using h
  refine ⟨⨁ M, (shiftSums _).prop_of_isLimit (biproduct.isLimit _) fun j => hM j.as, ?_, ?_⟩
  · exact (IsTensorProduct.biproduct ⟨_, _, hT₀.symm⟩ fun j => (hT j).symm).symm.of_iso (Iso.refl _)
      ((pullback ℓ _).mapBiproduct B).symm ((pullback ℓ _).mapBiproduct M).symm
  · exact ⟨biproduct.mapIso (fun j => (e j).some) ≪≫
      ((pushforward ℓ _ ⋙ shiftFunctor _ _).mapBiproduct M).symm⟩

/-- Lusztig's induction commutes with finite direct sums of shifts in both complexes. -/
theorem biproduct {S S' : Type*} [Nonempty S] [Nonempty S'] {J J' : Type} [Fintype J] [Fintype J']
    {A : S → AdicComplex ℓ (repSpace out inn k t)} {B : S' → AdicComplex ℓ (repSpace out inn k w)}
    {C : S → S' → AdicComplex ℓ (repSpace out inn k (t + w))}
    (h : ∀ s s', (A s).IsInduced (B s') (C s s')) (a : J → S) (m : J → ℤ) (b : J' → S')
    (n : J' → ℤ) :
    IsInduced (⨁ fun j => (A (a j))⟦m j⟧) (⨁ fun j => (B (b j))⟦n j⟧)
      (⨁ fun x : J × J' => (C (a x.1) (b x.2))⟦m x.1 + n x.2⟧) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨s'⟩ := ‹Nonempty S'›
  have h₁ (s' : S') (n : ℤ) : IsInduced (⨁ fun j => (A (a j))⟦m j⟧) ((B s')⟦n⟧)
      (⨁ fun j => (C (a j) s')⟦m j + n⟧) :=
    biproduct_left ⟨_, _, (h s s').shift 0 n⟩ fun j => (h (a j) s').shift (m j) n
  refine (biproduct_right ⟨_, _, h₁ s' 0⟩ fun j => h₁ (b j) (n j)).of_iso (Iso.refl _)
    (Iso.refl _) ?_
  exact biproductBiproductIso (fun _ => J) (fun j' j => (C (a j) (b j'))⟦m j + n j'⟧) ≪≫
    biproduct.whiskerEquiv (g := fun x : J × J' => (C (a x.1) (b x.2))⟦m x.1 + n x.2⟧)
      ((Equiv.sigmaEquivProd J' J).trans (Equiv.prodComm J' J)) fun _ => Iso.refl _

end AdicComplex.IsInduced

end Induction

end ComparisonTheorems.GeometricCanonicalBasis
