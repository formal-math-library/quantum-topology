import Canon.Lemmas.GeometricCanonicalBasis.FlagDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal
import Canon.Lemmas.GeometricCanonicalBasis.InducedConstant
import Canon.Lemmas.GeometricCanonicalBasis.StoutOpen

/-!
# Perverse sheaves that are simple near every point

On an irreducible scheme a perverse sheaf is simple if it is simple near every point and does not
vanish on any nonempty open subscheme. So the constant sheaf on a variety of stable flags of
dimension one, placed in degree `-1`, is a simple perverse sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- On an irreducible scheme a perverse sheaf is simple if it is simple near every point and does
not vanish on any nonempty open subscheme. -/
theorem AdicComplex.IsPerverse.isSimplePerverse_of_forall_exists {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [NoetherianSpace X] [IrreducibleSpace X]
    {K : AdicComplex ℓ X} (hK : K.IsPerverse)
    (h₀ : ∀ U : X.Opens, Nonempty U → ¬ IsZero ((AdicComplex.pullback ℓ U.ι).obj K))
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      ((AdicComplex.pullback ℓ j).obj K).IsSimplePerverse) : K.IsSimplePerverse where
  isPerverse := hK
  not_isZero h' := h₀ ⊤ ⟨⟨genericPoint X, trivial⟩⟩ (Functor.map_isZero _ h')
  isZero_or_isZero {A B} f g δ hT hA hB := by
    by_contra! hAB
    choose U j _ hx hj using h
    have one (x : X) : IsZero ((AdicComplex.pullback ℓ (j x)).obj A) ∨
        IsZero ((AdicComplex.pullback ℓ (j x)).obj B) := by
      have := (j x).isOpenEmbedding.isInducing.noetherianSpace
      exact (hj x).isZero_or_isZero _ _ _ ((AdicComplex.pullback ℓ (j x)).map_distinguished _ hT)
        (hA.pullback_of_isOpenImmersion a (j x)) (hB.pullback_of_isOpenImmersion a (j x))
    have key {L : AdicComplex ℓ X} (hL : ¬ IsZero L) :
        ∃ x, ¬ IsZero ((AdicComplex.pullback ℓ (j x)).obj L) := by
      by_contra! h'
      exact hL (AdicComplex.isZero_of_forall_exists fun x =>
        ⟨U x, j x, inferInstance, hx x, h' x⟩)
    obtain ⟨x, hA'⟩ := key hAB.1
    obtain ⟨y, hB'⟩ := key hAB.2
    let W := (j x).opensRange ⊓ (j y).opensRange
    have hz {z : X} (hW : W ≤ (j z).opensRange) {L : AdicComplex ℓ X}
        (hL : IsZero ((AdicComplex.pullback ℓ (j z)).obj L)) :
        IsZero ((AdicComplex.pullback ℓ W.ι).obj L) :=
      IsOpenImmersion.lift_fac (j z) W.ι (W.range_ι.trans_subset hW) ▸
        ((AdicComplex.pullback ℓ _).map_isZero hL).of_iso
          ((AdicComplex.pullbackComp ℓ _ _).symm.app L)
    exact h₀ W (nonempty_preirreducible_inter (j x).opensRange.isOpen (j y).opensRange.isOpen
      ⟨x, hx x⟩ ⟨y, hx y⟩).to_subtype (Triangle.isZero₂_of_isZero₁₃ _
        ((AdicComplex.pullback ℓ W.ι).map_distinguished _ hT)
        (hz inf_le_right ((one y).resolve_right hB')) (hz inf_le_left ((one x).resolve_left hA')))

/-- If the variety of the stable flags has dimension one, the constant sheaf on it, placed in degree
`-1`, is a simple perverse sheaf. -/
theorem isSimplePerverse_constant_flagScheme {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I}
    [Infinite k] {d : I → ℕ} {m : ℕ} {ν : Fin m → I → ℕ} (h : ∀ i, ∑ r, ν r i = d i)
    (h₁ : Nat.card (ChartIndex out inn ν) = 1) : AdicComplex.IsSimplePerverse
      ((AdicComplex.constant ℓ (flagScheme out inn k d ν))⟦(1 : ℤ)⟧) := by
  have := irreducibleSpace_flagScheme out inn k h
  have := isProper_flagMap out inn k d ν
  let p := flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))
  have := isNoetherian_of_finiteType p
  have hP := isPerverse_constant_curve (ℓ := ℓ) ((topologicalKrullDim_flagScheme out inn k h).trans
    (by rw [h₁])) le_rfl
  have e {U : Scheme.{u}} (j : U ⟶ flagScheme out inn k d ν) :=
    ((AdicComplex.pullback ℓ j).commShiftIso (1 : ℤ)).app (.constant ℓ _) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (AdicComplex.pullbackConstantIso ℓ j)
  refine hP.isSimplePerverse_of_forall_exists p
    (fun U _ h' => not_isZero_constant_shift (X := U) 1 (h'.of_iso (e U.ι).symm)) fun x => ?_
  obtain ⟨_, ⟨i⟩⟩ := Nat.card_eq_one_iff_unique.1 h₁
  have := uniqueOfSubsingleton i
  obtain ⟨f, hf, hx, -⟩ := exists_affineSpace_flagScheme out inn k d ν x
  exact ⟨_, f, hf, hx, isSimplePerverse_of_iso (e f).symm (isSimplePerverse_constant_line _ k)⟩

end ComparisonTheorems.GeometricCanonicalBasis
