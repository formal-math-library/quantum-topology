import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.CellExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.Scalars
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Recognition
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Vanishing
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Letters

/-!
# The sheaf of a diagram as a complex with given pieces

For all levels of several letters let constructible complexes of `ℓ`-adic systems on a quotient
stack be given, as in `FurtherNotions.WebsterWilliamson.exists_isGradedComplex_letters`. If all of them
but the constant sheaf vanish on the intersection of the open substacks of the letters, then they
are the graded pieces of the constant sheaf on this intersection, extended to the whole stack by a
direct image for the positive letters and by zero for the negative ones.

## Main result

* `FurtherNotions.WebsterWilliamson.exists_isGradedComplex_openExtension`
-/

open CategoryTheory DerivedCategory Functor Limits Pretriangulated WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {Λ : Type}
  [Fintype Λ] {X : Λ → C} {deg : Λ → ℤ} {d : ∀ I J, X I ⟶ X J}
  {h : ∀ I J, deg I + 1 ≠ deg J → d I J = 0} {h' : ∀ I J, ∑ L, d I L ≫ d L J = 0}

/-- Let the terms of a total complex be the graded pieces of a filtered object. A triangulated
functor that kills all objects of the total complex but one has the same value at this one and at
the filtered object, up to a shift. -/
theorem nonempty_map_iso_of_isGradedComplex {Y : C} (hY : IsGradedComplex Y (totalComplex h h'))
    (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] {I : Λ}
    (hI : ∀ J ≠ I, IsZero (G.obj (X J))) : Nonempty (G.obj Y ≅ (G.obj (X I))⟦-deg I⟧) := by
  have h₁ {J : Λ} (hJ : J ≠ I) {T T' : D} (x : T ⟶ G.obj (X J)) (y : G.obj (X J) ⟶ T') :
      x ≫ y = 0 :=
    (congrArg (· ≫ y) ((hI J hJ).eq_of_tgt x 0)).trans zero_comp
  obtain ⟨e⟩ := nonempty_iso_of_isGradedComplex (hY.map G) (p := deg I) fun q hq ↦
    (IsZero.iff_id_eq_zero _).2 ((eq_sum_map_biproduct G _ _).trans (Finset.sum_eq_zero fun J _ ↦
      h₁ (fun h ↦ hq (J.2.symm.trans (congrArg deg h))) _ _))
  let Y' (J : {J // deg J = deg I}) := X J
  let e' : G.obj (⨁ Y') ≅ G.obj (Y' ⟨I, rfl⟩) :=
    { hom := G.map (biproduct.π Y' ⟨I, rfl⟩)
      inv := G.map (biproduct.ι Y' ⟨I, rfl⟩)
      hom_inv_id := by
        refine .symm ((eq_sum_map_biproduct G Y' (𝟙 _)).trans ((Finset.sum_eq_single ⟨I, rfl⟩
          (fun J _ hJ ↦ h₁ (fun h ↦ hJ (Subtype.ext h)) _ _) (by simp)).trans ?_))
        rw [Category.id_comp]
      inv_hom_id := by rw [← G.map_comp, biproduct.ι_π_self, G.map_id] }
  exact ⟨e ≪≫ (shiftFunctor D _).mapIso e'⟩

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {A : Type} [CommRing A] (O : Type) [CommRing O] [Algebra A O]
  [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O] {Λ : Type} [Fintype Λ]
  {X : Λ → Plus (Charts.WeilSheaf S F A)} {f : ∀ I J, X I ⟶ X J} {U V : OpenPart S} {b : Bool}
  {j : ℤ}

/-- Exactness on a stratum does not change under an extension of scalars. -/
theorem IsExactFamily.scalarExtension (h : IsExactFamily (closedCohomology F A U V b j) f) :
    IsExactFamily (closedCohomology F O U V b j) fun I J ↦
      (scalarExtension S F A O).mapDerivedPlus.map (f I J) := by
  obtain ⟨i⟩ := nonempty_closedCohomology_scalarExtension_iso F A O U V b j
  exact (h.comp (openScalarExtension A O V)).of_iso (fun I ↦ i.app (X I)) fun I J ↦
    i.hom.naturality (f I J)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

section

variable (U : OpenPart S) {K : Plus (Charts.WeilSheaf S F (IntegerRing E))}
  {L : Plus (Adic.ModuleSystem S F E)}
  (e : (toSystem S F _).mapDerivedPlus.obj K ≅ (adicι S F E).mapDerivedPlus.obj L)

include e

/-- The restriction of an `ℓ`-adic complex to an open substack vanishes if and only if the
cohomology of the complex on the charts does. -/
theorem isZero_adicRestriction_iff : IsZero ((Adic.restriction F E U).mapDerivedPlus.obj L) ↔
    ∀ n, IsZero ((Charts.restriction F _ U).obj ((Plus.homologyFunctor _ n).obj K)) := by
  rw [← isZero_openRestriction_iff, ← isZero_restriction_toSystem_iff,
    ← isZero_mapDerivedPlus_iff (adicι (Weil.openSubstack U) F E)]
  let i := NatIso.mapDerivedPlus (FurtherNotions.WebsterWilliamson.restrictionIso F E U).symm
  exact ((mapDerivedPlusComp _ _).symm.app L ≪≫ i.app L ≪≫ (mapDerivedPlusComp _ _).app L ≪≫
    (Weil.restriction F U _).mapDerivedPlus.mapIso e.symm).isZero_iff

end

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] {Λ : Type} [Fintype Λ]
  {X : Λ → Plus (Charts.WeilSheaf S F (IntegerRing E))}
  {L : Λ → (Adic.constructibleComplex S F E).FullSubcategory}
  (e : ∀ I, (toSystem S F _).mapDerivedPlus.obj (X I) ≅ (adicι S F E).mapDerivedPlus.obj (L I).obj)
  {ι : Type*} [Fintype ι] [LinearOrder ι] {ε : ι → ℤˣ} {l : Λ → ι → ℤ} {f : ι → ∀ I J, X I ⟶ X J}

/-- **The sheaf of a diagram as a complex with given pieces** for all levels of the letters. -/
theorem exists_isGradedComplex_openExtension (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hl : Function.Injective l) (hf : IsLetterFamily ε l f) {c : ι → OpenPart S} {b : ι → Bool}
    (h : IsExactOnStrata c b f)
    {U V W : OpenPart S}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A ↔ ∀ t, b t = true → x ∈ (c t).1 A)
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ V.1 A ↔ ∀ t, b t = false → x ∈ (c t).1 A)
    (hW : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ ∀ t, x ∈ (c t).1 A)
    {I : Λ} (hI : l I = 0)
    (hX : ∀ J ≠ I, ∀ n,
      IsZero ((Charts.restriction F _ W).obj ((Plus.homologyFunctor _ n).obj (X J))))
    (hL : Nonempty ((L I).obj ≅ (Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E))) :
    ∃ (g : ι → ∀ I J, L I ⟶ L J) (hg : IsLetterFamily ε l g)
      (A : (Adic.constructibleComplex S F E).FullSubcategory),
      (∀ t I J, (adicι S F E).mapDerivedPlus.map (g t I J).hom =
        (e I).inv ≫ (toSystem S F _).mapDerivedPlus.map (f t I J) ≫ (e J).hom) ∧
      IsGradedComplex A (totalComplex hg.letterSum_eq_zero hg.sum_letterSum_comp) ∧
      Nonempty (A.obj ≅ Adic.openExtension F E U V) := by
  obtain ⟨g, hg, A, hg', hA, hA'⟩ := exists_isGradedComplex_letters e hS hl hf h
  refine ⟨g, hg, A, hg', hA, nonempty_openExtension_letters_iso (c := c) hW (P := {t | b t = true})
    hU (fun A _ _ x ↦ by simpa using hV A x) ?_ (fun t ↦ (hA' t).1) fun t ht ↦
      (hA' t).2 (by simpa using ht)⟩
  obtain ⟨e₁⟩ := nonempty_map_iso_of_isGradedComplex hA ((Adic.constructibleComplex S F E).ι ⋙
    (Adic.restriction F E W).mapDerivedPlus) (I := I) fun J hJ ↦
      (isZero_adicRestriction_iff W (e J)).2 (hX J hJ)
  obtain ⟨e₂⟩ := hL
  obtain ⟨e₃⟩ := nonempty_single_constantSheaf_iso F E W
  have h₁ : -∑ t, ε t * l I t = 0 := by simp [hI]
  rw [h₁] at e₁
  exact ⟨e₁ ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫
    (Adic.restriction F E W).mapDerivedPlus.mapIso e₂ ≪≫ e₃.symm⟩

end FurtherNotions.WebsterWilliamson
