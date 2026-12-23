import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ConstantRestriction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ExtensionSummands
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenIntersection

/-!
# Restrictions of extensions of the constant sheaf

Extend the constant `ℓ`-adic sheaf from one open substack by the direct image, and then from a
second one by zero. The restriction of this complex to the intersection is the constant sheaf. So
the complex is not zero over the algebraic closure of the `ℓ`-adic numbers.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_restriction_extension_iso`
* `FurtherNotions.WebsterWilliamson.not_isZero_ofLattice`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack ZeroObject
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {U U' V : OpenPart S}

variable (F E) in
/-- The constant sheaf on an open substack is the restriction of that on everything. -/
theorem nonempty_single_constantSheaf_iso (U : OpenPart S) :
    Nonempty ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf (Weil.openSubstack U) F E) ≅
      (Adic.restriction F E U).mapDerivedPlus.obj
        ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E))) :=
  (nonempty_restriction_constantSheaf_iso (S := S) (F := F) E U).map fun e ↦
    (Plus.singleFunctor _ 0).mapIso e.symm ≪≫ (singlePlusIso (Adic.restriction F E U)).symm.app _

variable (F E) in
/-- The extension by zero from everything does not change a direct image. -/
theorem nonempty_extension_iso_directImage
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ U'.1 A) :
    Nonempty ((adicExtension F E U' false).obj ((Adic.directImage F E U).obj
        ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) ≅
      (Adic.directImage F E U).obj ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) :=
  (nonempty_adicExtension_top_iso F E h false).map fun e ↦ e.app _

variable (F E) in
/-- The direct image from everything does not change the constant sheaf. So only the extension by
zero remains. -/
theorem nonempty_extension_iso_extensionByZero
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ U.1 A) :
    Nonempty ((adicExtension F E U' false).obj ((Adic.directImage F E U).obj
        ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) ≅
      (Adic.extensionByZero F E U').obj
        ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) := by
  obtain ⟨e⟩ := nonempty_adicExtension_top_iso F E h true
  obtain ⟨e₁⟩ := nonempty_single_constantSheaf_iso F E U
  obtain ⟨e₂⟩ := nonempty_single_constantSheaf_iso F E U'
  exact ⟨(Adic.extensionByZero F E U').mapIso ((Adic.restriction F E U').mapDerivedPlus.mapIso
    ((Adic.directImage F E U).mapIso e₁ ≪≫ e.app _) ≪≫ e₂.symm)⟩

/-- The extension of a complex from an open substack has the same restriction to a smaller one. -/
theorem nonempty_restriction_adicExtension_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A → x ∈ U.1 A) (b : Bool)
    (K : Plus (Adic.ModuleSystem S F E)) : Nonempty
      ((Adic.restriction F E V).mapDerivedPlus.obj ((adicExtension F E U b).obj K) ≅
        (Adic.restriction F E V).mapDerivedPlus.obj K) := by
  let J := (Adic.restriction F E V).mapDerivedPlus
  let adj := extensionByZeroDerivedAdjunction F E V
  let adj' : J ⊣ Adic.directImage F E V :=
    (Adjunction.ofIsLeftAdjoint (Adic.restriction F E V)).derivedPlus
  have : IsIso adj.unit := isIso_unit_extensionByZero F E V
  have : IsIso adj'.counit := (Adjunction.Triple.mk adj adj').isIso_unit_iff_isIso_counit.1 this
  obtain ⟨e⟩ := nonempty_adicExtension_inter_iso F E (U := V) (V := U) (W := V)
    (fun A _ _ x ↦ (and_iff_left_of_imp (h A x)).symm) b
  cases b
  · exact ⟨(asIso adj.unit).app _ ≪≫ J.mapIso (e.app K) ≪≫ ((asIso adj.unit).app _).symm⟩
  · exact ⟨((asIso adj'.counit).app _).symm ≪≫ J.mapIso (e.app K) ≪≫ (asIso adj'.counit).app _⟩

variable (F E) in
/-- The extensions of the constant sheaf restrict to the constant sheaf. -/
theorem nonempty_restriction_extension_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A → x ∈ U.1 A)
    (h' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A → x ∈ U'.1 A) :
    Nonempty ((Adic.restriction F E V).mapDerivedPlus.obj ((adicExtension F E U' false).obj
        ((Adic.directImage F E U).obj ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)))) ≅
      (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)) := by
  obtain ⟨e₁⟩ := nonempty_single_constantSheaf_iso F E U
  obtain ⟨e₂⟩ := nonempty_single_constantSheaf_iso F E V
  obtain ⟨e₃⟩ := nonempty_restriction_adicExtension_iso h' false
    ((Adic.directImage F E U).obj ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)))
  obtain ⟨e₄⟩ := nonempty_restriction_adicExtension_iso h true
    ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E))
  exact ⟨e₃ ≪≫ (Adic.restriction F E V).mapDerivedPlus.mapIso
    ((Adic.directImage F E U).mapIso e₁) ≪≫ e₄ ≪≫ e₂.symm⟩

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] {Q : GeometricPoint S F}
  (hQ : Q.point ∈ U.1 F)

include hQ

/-- Over the algebraic closure, a constructible complex is not zero, if it restricts to the constant
sheaf on an open substack with a point. -/
theorem not_isZero_ofLattice {K : (Adic.constructibleComplex S F E).FullSubcategory}
    (e : Nonempty ((Adic.restriction F E U).mapDerivedPlus.obj K.obj ≅
      (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) :
    ¬ IsZero ((Adic.ofLattice S F E).obj K) := fun h ↦ by
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := nonempty_single_constantSheaf_iso F E U
  let J := (Adic.restriction F E U).mapDerivedPlus
  obtain ⟨m, hm⟩ := ScalarExtension.exists_pow_smul_id_obj_eq_zero
    ((Adic.constructibleComplex S F E).ι ⋙ J) (X := K) (Y := 0)
      ⟨0, 0, h.eq_of_src _ _⟩ (Functor.map_isZero _ (isZero_zero _))
  exact pow_smul_id_single_ne_zero (E := E) hQ m
    (nsmul_id_eq_zero_of_iso (G := 𝟭 _) (e ≪≫ e') hm)

end FurtherNotions.WebsterWilliamson
