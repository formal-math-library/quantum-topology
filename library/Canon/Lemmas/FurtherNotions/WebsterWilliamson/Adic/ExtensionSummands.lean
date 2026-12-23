import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Recollement
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Summands
import Canon.StatementNotions.WebsterWilliamson.Adic.ClosedSubstack
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex

/-!
# The two extensions of the constant sheaf over the algebraic closure

On a connected quotient stack, let `j` be the inclusion of an open substack that is neither empty nor
everything, and `i` that of its complement. Then `j_* O` and `j_! O` are different complexes with
coefficients in the algebraic closure of the `ℓ`-adic numbers: the first one is not a direct summand
of a complex that `i^*` kills, and the second one is not a direct summand of one that `i^!` kills.

## Main results

* `FurtherNotions.WebsterWilliamson.not_isZero_closedRestriction_of_retract`
* `FurtherNotions.WebsterWilliamson.not_isZero_closedSupport_of_retract`
-/

open CategoryTheory Limits Pretriangulated DerivedCategory WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {J : C ⥤ D} [J.Additive]
  {R E : D ⥤ C} (adj : J ⊣ R) (adj' : E ⊣ J) {X Y L Z : C} {f : Y ⟶ L} {g : L ⟶ Z}
  {δ : Z ⟶ Y⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang C) {n : ℕ}

include adj hT

/-- Let an object have no maps to the part of a direct image that is extended by zero. A number that
kills the other part kills the restriction of the object. -/
theorem nsmul_id_eq_zero_of_directImage (e : R.obj (J.obj X) ≅ L) (hX : ∀ u : X ⟶ Y, u = 0)
    (hg : n • g = 0) : n • 𝟙 (J.obj X) = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : L ⟶ Y, n • 𝟙 L = s ≫ f := Triangle.coyoneda_exact₂ _ hT (n • 𝟙 L)
    ((Preadditive.nsmul_comp ..).trans ((congrArg (n • ·) (Category.id_comp g)).trans hg))
  have h : n • adj.unit.app X = 0 := by
    have h₁ : n • (adj.unit.app X ≫ e.hom) = 0 := by
      rw [← Category.comp_id (adj.unit.app X ≫ e.hom), ← Preadditive.comp_nsmul, hs,
        ← Category.assoc, hX ((adj.unit.app X ≫ e.hom) ≫ s), zero_comp]
    rwa [← cancel_mono e.hom, Preadditive.nsmul_comp, zero_comp]
  rw [← adj.left_triangle_components, ← Preadditive.nsmul_comp, ← J.map_nsmul, h, J.map_zero,
    zero_comp]

/-- Let an object have no maps to its extension by zero. A number that kills the sections of this
extension with support in the complement kills the restriction of the object. -/
theorem nsmul_id_eq_zero_of_extensionByZero [IsIso (J.map (adj'.counit.app X))] {W : D}
    (e : Z ≅ R.obj W) (e' : L ≅ E.obj (J.obj X)) (hX : ∀ u : X ⟶ E.obj (J.obj X), u = 0)
    (hf : n • f = 0) : n • 𝟙 (J.obj X) = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : Z ⟶ L, n • 𝟙 L = g ≫ t := Triangle.yoneda_exact₂ _ hT (n • 𝟙 L)
    ((Preadditive.comp_nsmul ..).trans ((congrArg (n • ·) (Category.comp_id f)).trans hf))
  let v : J.obj (E.obj (J.obj X)) ⟶ W := (adj.homEquiv _ _).symm (e'.inv ≫ g ≫ e.hom)
  let u : X ⟶ R.obj W := adj.homEquiv _ _ (inv (J.map (adj'.counit.app X)) ≫ v)
  have hu : adj'.counit.app X ≫ u = e'.inv ≫ g ≫ e.hom :=
    (adj.homEquiv_naturality_left _ _).symm.trans
      ((congrArg _ (IsIso.hom_inv_id_assoc _ _)).trans (Equiv.apply_symm_apply _ _))
  have h : n • adj'.counit.app X = 0 := by
    have h₁ : n • 𝟙 (E.obj (J.obj X)) = e'.inv ≫ (n • 𝟙 L) ≫ e'.hom := by
      rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, e'.inv_hom_id]
    have h₂ : e'.inv ≫ (n • 𝟙 L) ≫ e'.hom = adj'.counit.app X ≫ u ≫ e.inv ≫ t ≫ e'.hom := by
      rw [reassoc_of% hu, ht, e.hom_inv_id_assoc, Category.assoc]
    exact (congrArg (n • ·) (Category.id_comp (adj'.counit.app X))).symm.trans
      ((Preadditive.nsmul_comp ..).symm.trans ((congrArg (· ≫ _) (h₁.trans (h₂.trans
        ((congrArg (_ ≫ ·) (hX _)).trans comp_zero)))).trans zero_comp))
  rw [← adj'.right_triangle_components, ← Preadditive.comp_nsmul, ← J.map_nsmul, h, J.map_zero,
    comp_zero]

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {U : OpenPart S} {P Q : GeometricPoint S F}

section

variable [FiniteDimensional ℚ_[ℓ] E] (hQ : Q.point ∈ U.1 F) (m : ℕ)

include hQ

/-- No power of `ℓ` kills the restriction of the constant sheaf to an open substack with a point. -/
theorem pow_smul_id_restriction_ne_zero :
    ℓ ^ m • 𝟙 ((Adic.restriction F E U).obj (Adic.constantSheaf S F E)) ≠ 0 := fun h ↦ by
  let adj := Adjunction.ofIsRightAdjoint (Adic.restriction F E U)
  have := isIso_adicStalk_counit hQ (Adic.constantSheaf S F E) (.op (m + 1))
  have := adj.left_adjoint_additive
  have h₁ := nsmul_id_eq_zero_of_iso (G := (Adic.restriction F E U).leftAdjoint ⋙
    adicStalk F E Q.toPoint (.op (m + 1))) (asIso ((adicStalk F E Q.toPoint _).map
      (adj.counit.app (Adic.constantSheaf S F E))) ≪≫ adicStalkConstantIso F E Q.toPoint _) h
  have h₂ : Ideal.Quotient.mk (Ideal.span {(ℓ : IntegerRing E)} ^ (m + 1)) (ℓ ^ m • 1) = 0 :=
    congr($h₁ (Ideal.Quotient.mk (Ideal.span {(ℓ : IntegerRing E)} ^ (m + 1)) 1))
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    nsmul_eq_mul, mul_one, Nat.cast_pow, pow_dvd_pow_iff (Nat.cast_ne_zero.2
      (Fact.out : ℓ.Prime).ne_zero) (not_isUnit_natCast ℓ _)] at h₂
  omega

theorem pow_smul_id_single_ne_zero : ℓ ^ m • 𝟙 ((Adic.restriction F E U).mapDerivedPlus.obj
    ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E))) ≠ 0 := fun h ↦ by
  refine pow_smul_id_restriction_ne_zero (E := E) hQ m ((Plus.singleFunctor _ 0).map_injective ?_)
  rw [Functor.map_nsmul, Functor.map_zero, CategoryTheory.Functor.map_id]
  exact nsmul_id_eq_zero_of_iso (G := 𝟭 _)
    ((singlePlusIso (Adic.restriction F E U)).app (Adic.constantSheaf S F E)) h

end

variable (F E U) in
/-- The extension by zero of complexes is left adjoint to the restriction. -/
def extensionByZeroDerivedAdjunction :
    Adic.extensionByZero F E U ⊣ (Adic.restriction F E U).mapDerivedPlus :=
  (Adjunction.ofIsRightAdjoint (Adic.restriction F E U)).derivedPlus.ofNatIsoRight
    (rightDerivedExactIso _)

variable (F E U) in
/-- The extensions by zero restrict to the given complexes. -/
theorem isIso_unit_extensionByZero : IsIso (extensionByZeroDerivedAdjunction F E U).unit := by
  let L := Adic.restriction F E U
  have : IsIso (Adjunction.ofIsRightAdjoint L).unit :=
    (Adjunction.Triple.mk (.ofIsRightAdjoint L)
      (.ofIsLeftAdjoint L)).isIso_unit_iff_isIso_counit.2 inferInstance
  exact Adjunction.isIso_unit_of_iso _ ((L.leftAdjoint.mapDerivedPlusComp L).symm ≪≫
    NatIso.mapDerivedPlus (asIso (Adjunction.ofIsRightAdjoint L).unit).symm ≪≫
      Functor.mapDerivedPlusId _)

section Connected

variable {p₀ : LisseEtale S F} [ConnectedSpace (PrimeSpectrum p₀.ring)]
  (h₀ : ∀ p, Nonempty (p ⟶ p₀)) (hP : P.point ∉ U.1 F)

include h₀ hP

/-- On a connected quotient stack, the constant sheaf has no maps to its extension by zero from an
open substack that is not everything. -/
theorem eq_zero_of_hom_extensionByZero (u : (Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E) ⟶
    (Adic.extensionByZero F E U).obj ((Adic.restriction F E U).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E)))) : u = 0 := by
  have := subsingleton_hom_single (E := (Adic.restriction F E U).leftAdjoint)
    (eq_zero_of_hom_leftAdjoint (E := E) h₀ hP)
  let e : (Adic.restriction F E U).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
      (Adic.constantSheaf S F E)) ≅ (Plus.singleFunctor _ 0).obj ((Adic.restriction F E U).obj
        (Adic.constantSheaf S F E)) := (singlePlusIso (Adic.restriction F E U)).app _
  exact ((Adic.restriction F E U).leftAdjoint.mapDerivedPlus.mapIso e).homToEquiv.subsingleton.elim
    _ _

variable [FiniteDimensional ℚ_[ℓ] E] [S.IsAlgebraic] [NeZero (ℓ : k)] (hQ : Q.point ∈ U.1 F)
  {X Y : (Adic.constructibleComplex S F E).FullSubcategory}
  (r : Retract ((Adic.ofLattice S F E).obj X) ((Adic.ofLattice S F E).obj Y))

include hQ r

/-- Over the algebraic closure, the direct image `j_* O` of the constant sheaf from an open substack
is not a direct summand of a complex that vanishes on the complement. -/
theorem not_isZero_closedRestriction_of_retract
    (e : (Adic.directImage F E U).obj ((Adic.restriction F E U).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E))) ≅ X.obj) :
    ¬ IsZero ((Adic.closedRestriction F E U).obj Y.obj) := fun h ↦ by
  let J := (Adic.restriction F E U).mapDerivedPlus
  let i := (Adic.closedImage F E U).mapDerivedPlus
  let C := Adic.closedRestriction F E U
  let adj : J ⊣ Adic.directImage F E U :=
    (Adjunction.ofIsLeftAdjoint (Adic.restriction F E U)).derivedPlus
  let adj' := extensionByZeroDerivedAdjunction F E U
  have : IsIso adj.counit := (Adjunction.Triple.mk adj' adj).isIso_unit_iff_isIso_counit.1
    (isIso_unit_extensionByZero F E U)
  have : C.Additive := inferInstanceAs (Functor.mapDerivedPlus _).Additive
  obtain ⟨m, hm⟩ := ScalarExtension.exists_pow_smul_id_obj_eq_zero
    ((Adic.constructibleComplex S F E).ι ⋙ C) r h
  obtain ⟨f, g, δ, hT⟩ := exists_triangle_leftAdjoint (Adic.restriction F E U) X.obj
  have hg : ℓ ^ m • g = 0 := by
    have h₁ : ℓ ^ m • 𝟙 (i.obj (C.obj X.obj)) = 0 := by
      rw [← i.map_id, ← i.map_nsmul]
      exact (congrArg i.map hm).trans (i.map_zero _ _)
    rw [← Category.comp_id g, ← Preadditive.comp_nsmul]
    exact (congrArg (g ≫ ·) h₁).trans comp_zero
  refine pow_smul_id_single_ne_zero (E := E) hQ m
    (nsmul_id_eq_zero_of_directImage adj hT e (fun u ↦ ?_) hg)
  have e' : J.obj X.obj ≅ J.obj ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E)) :=
    J.mapIso e.symm ≪≫ (asIso adj.counit).app _
  have h₂ := eq_zero_of_hom_extensionByZero (E := E) h₀ hP
    (u ≫ (Adic.extensionByZero F E U).map e'.hom)
  exact (cancel_mono ((Adic.extensionByZero F E U).map e'.hom)).1 (h₂.trans zero_comp.symm)

/-- Over the algebraic closure, the extension by zero `j_! O` of the constant sheaf from an open
substack is not a direct summand of a complex without sections with support in the complement. -/
theorem not_isZero_closedSupport_of_retract
    (e : X.obj ≅ (Adic.extensionByZero F E U).obj ((Adic.restriction F E U).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E)))) :
    ¬ IsZero ((Adic.closedSupport F E U).obj Y.obj) := fun h ↦ by
  let J := (Adic.restriction F E U).mapDerivedPlus
  let i := (Adic.closedImage F E U).mapDerivedPlus
  let C := Adic.closedSupport F E U
  let adj : J ⊣ Adic.directImage F E U :=
    (Adjunction.ofIsLeftAdjoint (Adic.restriction F E U)).derivedPlus
  let adj' := extensionByZeroDerivedAdjunction F E U
  have : IsIso adj'.unit := isIso_unit_extensionByZero F E U
  have : C.Additive := inferInstanceAs (Functor.rightDerivedFunctorPlus _).Additive
  obtain ⟨m, hm⟩ := ScalarExtension.exists_pow_smul_id_obj_eq_zero
    ((Adic.constructibleComplex S F E).ι ⋙ C) r h
  obtain ⟨f, g, δ, hT⟩ := exists_triangle_rightAdjoint (Adic.restriction F E U) X.obj
  have hf : ℓ ^ m • f = 0 := by
    have h₁ : ℓ ^ m • 𝟙 (i.obj (C.obj X.obj)) = 0 := by
      rw [← i.map_id, ← i.map_nsmul]
      exact (congrArg i.map hm).trans (i.map_zero _ _)
    rw [← Category.id_comp f, ← Preadditive.nsmul_comp]
    exact (congrArg (· ≫ f) h₁).trans zero_comp
  have : IsIso (J.map (adj'.counit.app
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E)))) :=
    isIso_of_hom_comp_eq_id (adj'.unit.app _) (adj'.right_triangle_components _)
  exact pow_smul_id_single_ne_zero (E := E) hQ m (nsmul_id_eq_zero_of_extensionByZero adj adj' hT
    (.refl _) e (eq_zero_of_hom_extensionByZero h₀ hP) hf)

end Connected

end FurtherNotions.WebsterWilliamson
