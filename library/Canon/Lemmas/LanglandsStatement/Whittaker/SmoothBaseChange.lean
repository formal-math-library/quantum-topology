import Canon.Lemmas.CategoryTheory.UniversalArrowTransport
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Projective
import Canon.Lemmas.LanglandsStatement.Whittaker.InverseImageConservative
import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekInverseImage
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothKeptUniversal
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Flat

/-!
# Base change of shriek images along smooth maps, through modules over the operators

Let sheaves on the prestacks of smooth algebras with coordinates be, up to isomorphism and
compatibly with pullback, complexes of modules over the operators with derived inverse image, and
let the sheaves of a class come from complexes built from the free module that have shriek images
built from it. Then pullback along a smooth map keeps these shriek images: it does so along étale
maps and projections, and inverse images to basic opens jointly reflect isomorphisms.

## Main results

* `DerivedGeometry.isKeptUniversalAlong_of_derived`: base change read on modules.
* `DerivedGeometry.isKeptUniversal_of_smooth_of_derived`: base change along smooth maps.
-/

noncomputable section

open CategoryTheory Category Limits Polynomial DerivedCategory
open MulOpposite (op)

universe u

namespace DerivedGeometry

open Prestack

variable {k : Type u} [Field k] [CharZero k] (D : (CommAlgCat.{u} k)ᵒᵖ ⥤ Prestack k)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (E : ∀ (R : Type u) [CommRing R] [Algebra k R],
    DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤ AlgSheaves D R)

section Kept

variable {A B A' B' : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] [CommRing A'] [Algebra k A'] [CommRing B'] [Algebra k B'] [Algebra A A']
  [IsScalarTower k A A'] [Algebra A' B'] [IsScalarTower k A' B'] [Algebra B B']
  [IsScalarTower k B B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
  [(E A).IsEquivalence] [(E B).IsEquivalence] [(E A').IsEquivalence] [(E B').IsEquivalence]
  {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
  {G' : DerivedCategory (ModuleCat.{u} (differentialOperators k A')) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B'))}
  {v : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B'))}
  {w : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k A'))}
  (eG : G ⋙ E B ≅ E A ⋙ algPullback D A B) (eG' : G' ⋙ E B' ≅ E A' ⋙ algPullback D A' B')
  (ev : v ⋙ E B' ≅ E B ⋙ algPullback D B B') (ew : w ⋙ E A' ≅ E A ⋙ algPullback D A A')

include eG eG' ev ew in
/-- **Base change read on modules.** A universal arrow to pullback is kept along a square of
algebras when one on the side of modules is kept by every square of inverse images. -/
theorem isKeptUniversalAlong_of_derived
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    {S : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {η₀ : X ⟶ G.obj S}
    (hη₀ : G.IsUniversalArrowTo η₀)
    (hkept : ∀ e : G ⋙ v ≅ w ⋙ G', G'.IsUniversalArrowTo (v.map η₀ ≫ e.hom.app S))
    {M : AlgSheaves D B} (i : (E B).obj X ≅ M) {N : AlgSheaves D A}
    {η : M ⟶ (algPullback D A B).obj N} (hη : (algPullback D A B).IsUniversalArrowTo η) :
    IsKeptUniversalAlong D A B A' B' η := by
  have hsq := algPullback_square D A B A' B'
  obtain ⟨e, he⟩ := Functor.IsUniversalArrowTo.exists_square_map_iff eG eG' ev ew (eqToIso hsq)
  have h₁ := (he η₀).1 (hkept e)
  rw [Functor.IsUniversalArrowTo.map_eqToIso_iff hsq] at h₁
  have hζ : (algPullback D A B).IsUniversalArrowTo (i.inv ≫ (E B).map η₀ ≫ eG.hom.app S) :=
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.map_equivalence_iff eG η₀).2 hη₀)
  exact Functor.IsUniversalArrowTo.map_of_unique hsq hζ hη
    ((Functor.IsUniversalArrowTo.map_precomp_iff hsq _ _).2 h₁)

end Kept

/-- The functor takes right multiplication on the free module to the action of the operators on the
transfer module. -/
private def IsTransferLinear {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B]
    (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
    (e : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B) : Prop :=
  ∀ r : differentialOperators k A,
    G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
      e.hom ≫ (singleFunctor _ 0).map (DifferentialFrame.transferAction
        (differentialOperators k B) (transferOperators k A B) (op r))

variable (hE : ∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
    (_ : CoordinateSystem k R (Fin n)), (E R).IsEquivalence)
  (hG : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
    (_ : CoordinateSystem k A (Fin n)) (_ : CoordinateSystem k B (Fin d)),
      ∃ (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
          DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
        (_ : G.CommShift ℤ) (_ : G.IsTriangulated)
        (_ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G)
        (e : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B),
        (∀ r : differentialOperators k A,
          G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
            e.hom ≫ (singleFunctor _ 0).map (DifferentialFrame.transferAction
              (differentialOperators k B) (transferOperators k A B) (op r))) ∧
        Nonempty (DerivedCategory.Q ⋙ G ≅
          (CochainComplex.SemifreeResolution.functor (differentialOperators k A) ⋙
            (SmoothCrystals.inverseImage k A B).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
              DerivedCategory.Q) ∧
        Nonempty (G ⋙ E B ≅ E A ⋙ algPullback D A B))
  (Good : ∀ (B : Type u) [CommRing B] [Algebra k B], AlgSheaves D B → Prop)
  (hgood : ∀ (B B' : Type u) [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    [Algebra B B'] [IsScalarTower k B B'] (M : AlgSheaves D B),
      Good B M → Good B' ((algPullback D B B').obj M))
  (hlift : ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.Smooth k B] {d : ℕ}
    (_ : CoordinateSystem k B (Fin d)) (M : AlgSheaves D B), Good B M →
      ∃ X : DerivedCategory (ModuleCat.{u} (differentialOperators k B)),
        (∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
          [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
            P (freeObject _) → P X) ∧
        Nonempty ((E B).obj X ≅ M) ∧
        ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A] [Algebra A B]
          [IsScalarTower k A B] {n : ℕ} (_ : CoordinateSystem k A (Fin n))
          (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
            DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
          [G.CommShift ℤ] [G.IsTriangulated]
          [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
          (e : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B),
          (∀ r : differentialOperators k A,
            G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
              e.hom ≫ (singleFunctor _ 0).map (DifferentialFrame.transferAction
                (differentialOperators k B) (transferOperators k A B) (op r))) →
          ∃ (S : DerivedCategory (ModuleCat.{u} (differentialOperators k A)))
            (η : X ⟶ G.obj S), G.IsUniversalArrowTo η ∧
            ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
              [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
                P (freeObject _) → P S)

include hE hG hgood hlift in
/-- **Base change of shriek images along smooth maps.** -/
theorem isKeptUniversal_of_smooth_of_derived {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.Smooth k A]
    [Algebra.Smooth k B] {n d : ℕ} (cA : CoordinateSystem k A (Fin n))
    (cB : CoordinateSystem k B (Fin d)) {M : AlgSheaves D B} (hM : Good B M)
    {N : AlgSheaves D A} {η : M ⟶ (algPullback D A B).obj N}
    (hη : (algPullback D A B).IsUniversalArrowTo η) {A₂ B₂ : Type u} [CommRing A₂] [Algebra k A₂]
    [CommRing B₂] [Algebra k B₂] [Algebra A A₂] [IsScalarTower k A A₂] [Algebra A₂ B₂]
    [IsScalarTower k A₂ B₂] [Algebra B B₂] [IsScalarTower k B B₂] [Algebra A B₂]
    [IsScalarTower A A₂ B₂] [IsScalarTower A B B₂] [Algebra.IsPushout A A₂ B B₂]
    [Algebra.Smooth A A₂] {n₂ d₂ : ℕ} (cA₂ : CoordinateSystem k A₂ (Fin n₂))
    (cB₂ : CoordinateSystem k B₂ (Fin d₂)) : IsKeptUniversalAlong D A B A₂ B₂ η := by
  replace hG : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
      [IsScalarTower k A B] [Algebra.Smooth k A] [Algebra.Smooth k B] {n d : ℕ}
      (_ : CoordinateSystem k A (Fin n)) (_ : CoordinateSystem k B (Fin d)),
        ∃ (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
            DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
          (_ : G.CommShift ℤ) (_ : G.IsTriangulated)
          (_ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G)
          (e : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B),
          IsTransferLinear G e ∧
          Nonempty (DerivedCategory.Q ⋙ G ≅
            (CochainComplex.SemifreeResolution.functor (differentialOperators k A) ⋙
              (SmoothCrystals.inverseImage k A B).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
                DerivedCategory.Q) ∧
          Nonempty (G ⋙ E B ≅ E A ⋙ algPullback D A B) := hG
  replace hlift : ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.Smooth k B] {d : ℕ}
      (_ : CoordinateSystem k B (Fin d)) (M : AlgSheaves D B), Good B M →
        ∃ X : DerivedCategory (ModuleCat.{u} (differentialOperators k B)),
          (∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
            [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
              P (freeObject _) → P X) ∧
          Nonempty ((E B).obj X ≅ M) ∧
          ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A] [Algebra A B]
            [IsScalarTower k A B] {n : ℕ} (_ : CoordinateSystem k A (Fin n))
            (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
              DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
            [G.CommShift ℤ] [G.IsTriangulated]
            [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
            (e : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B),
            IsTransferLinear G e →
            ∃ (S : DerivedCategory (ModuleCat.{u} (differentialOperators k A)))
              (η : X ⟶ G.obj S), G.IsUniversalArrowTo η ∧
              ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
                [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
                  P (freeObject _) → P S := hlift
  refine isKeptUniversal_of_smooth D Good hgood ?_ ?_ ?_ ?_ cA cB hM hη cA₂ cB₂
  · intro A B _ _ _ _ _ _ _ _ n d cA cB M hM
    obtain ⟨X, -, ⟨i⟩, hS⟩ := hlift B cB M hM
    obtain ⟨G, _, _, _, e, he, -, ⟨eK⟩⟩ := hG A B cA cB
    obtain ⟨S, η₀, hη₀, -⟩ := hS A cA G e he
    have := hE A cA
    have := hE B cB
    exact ⟨_, i.inv ≫ (E B).map η₀ ≫ eK.hom.app S,
      (Functor.IsUniversalArrowTo.precomp_iff _ _).2
        ((Functor.IsUniversalArrowTo.map_equivalence_iff eK η₀).2 hη₀)⟩
  · intro A B A' B' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n d cA cB M N η hM hη
    have : Algebra.IsPushout A B A' B' := Algebra.IsPushout.symm inferInstance
    have : Algebra.Etale B B' := Algebra.Etale.of_equiv (Algebra.IsPushout.equiv A B A' B')
    have : Algebra.IsPushout A A' B B' := Algebra.IsPushout.symm inferInstance
    have : Algebra.Smooth k A' := Algebra.Smooth.comp k A A'
    have : Algebra.Smooth k B' := Algebra.Smooth.comp k B B'
    have : IsScalarTower k A B' := IsScalarTower.to₁₂₄ k A A' B'
    obtain ⟨X, hX, ⟨i⟩, hS⟩ := hlift B cB M hM
    obtain ⟨G, _, _, _, eG, heG, -, ⟨kG⟩⟩ := hG A B cA cB
    obtain ⟨w, _, _, _, ew, hew, -, ⟨kw⟩⟩ := hG A A' cA (cA.ofFormallyEtale A')
    obtain ⟨v, _, _, _, ev, hev, -, ⟨kv⟩⟩ := hG B B' cB (cB.ofFormallyEtale B')
    obtain ⟨G', _, _, _, eG', heG', -, ⟨kG'⟩⟩ :=
      hG A' B' (cA.ofFormallyEtale A') (cB.ofFormallyEtale B')
    obtain ⟨S, η₀, hη₀, hS₀⟩ := hS A cA G eG heG
    have := hE A cA
    have := hE B cB
    have := hE A' (cA.ofFormallyEtale A')
    have := hE B' (cB.ofFormallyEtale B')
    exact isKeptUniversalAlong_of_derived D E kG kG' kv kw hη₀ (fun e =>
      isUniversalArrowTo_map_inverseImage_of_etale G eG heG ev hev cA cB G' eG' heG' e ew hew
        hη₀ hX hS₀ (cA.ofFormallyEtale A') (fun _ => rfl) (cB.ofFormallyEtale B') (fun _ => rfl))
      i hη
  · intro A B B' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n d cA cB M N η hM hη
    obtain ⟨cB', bB, hcB, hz, hbB⟩ := cB.exists_pushout_adjoinVariable (A := A) (B' := B')
    have : Algebra.IsPushout A B A[X] B' := Algebra.IsPushout.symm inferInstance
    have : Algebra.Smooth A A[X] :=
      { formallySmooth := inferInstance
        finitePresentation := Algebra.FinitePresentation.polynomial A A }
    have : Algebra.Smooth B B' := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv A B A[X] B')
    have : Algebra.IsPushout A A[X] B B' := Algebra.IsPushout.symm inferInstance
    have : Algebra.Smooth k A[X] := Algebra.Smooth.comp k A A[X]
    have : Algebra.Smooth k B' := Algebra.Smooth.comp k B B'
    have : IsScalarTower k A B' := IsScalarTower.to₁₂₄ k A A[X] B'
    let σ (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) :=
      (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
    let cA' := cA.adjoinVariable.reindex (σ n)
    let cB'' := cB'.reindex (σ d)
    obtain ⟨X, hX, ⟨i⟩, hS⟩ := hlift B cB M hM
    obtain ⟨G, _, _, _, eG, heG, -, ⟨kG⟩⟩ := hG A B cA cB
    obtain ⟨w, _, _, _, ew, hew, -, ⟨kw⟩⟩ := hG A A[X] cA cA'
    obtain ⟨v, _, _, _, ev, hev, -, ⟨kv⟩⟩ := hG B B' cB cB''
    obtain ⟨G', _, _, _, eG', heG', -, ⟨kG'⟩⟩ := hG A[X] B' cA' cB''
    obtain ⟨S, η₀, hη₀, hS₀⟩ := hS A cA G eG heG
    have := hE A cA
    have := hE B cB
    have := hE A[X] cA'
    have := hE B' cB''
    exact isKeptUniversalAlong_of_derived D E kG kG' kv kw hη₀ (fun e =>
      isUniversalArrowTo_map_inverseImage_of_projection G eG heG ev hev cA cB G' eG' heG' e ew hew
        hη₀ hX hS₀ cA.adjoinVariable cA.adjoinVariable_coord_inl cB' hcB
        (hz.trans (congrArg _ cA.adjoinVariable_coord_inr.symm))
        (Polynomial.basisMonomials A) cA.basisMonomials_eq_pow bB
        fun j => (hbB j).trans (by rw [cA.adjoinVariable_coord_inr]))
      i hη
  · intro A _ _ _ n cA ι f hf N N' φ hφ
    have (j : ι) : Algebra.Smooth k (Localization.Away (f j)) :=
      Algebra.Smooth.comp k A (Localization.Away (f j))
    have (j : ι) : Module.Flat A (Localization.Away (f j)) :=
      IsLocalization.flat _ (Submonoid.powers (f j))
    choose G _ _ _ e he hQ hk using fun j =>
      hG A (Localization.Away (f j)) cA (cA.ofFormallyEtale (Localization.Away (f j)))
    have := hE A cA
    have (j : ι) : (E (Localization.Away (f j))).IsEquivalence :=
      hE _ (cA.ofFormallyEtale (Localization.Away (f j)))
    exact Functor.isIso_of_forall_isIso_of_iso (U := E A) (fun j => (hk j).some)
      (fun ψ hψ => SmoothCrystals.isIso_of_forall_isIso_resolvedInverseImage
        (fun M _ _ h => SmoothCrystals.subsingleton_of_forall_subsingleton_away f hf M h)
        (fun j => (hQ j).some) ψ hψ) φ hφ

end DerivedGeometry

end
