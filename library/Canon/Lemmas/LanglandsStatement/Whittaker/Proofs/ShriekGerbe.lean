import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointwiseCriterion
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.CoproductPushout
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bun
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekAssembly
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothBaseChangeDeRham
import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekRetraction
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Shriek images of sheaves with unit values into the gerbe of square roots

Sheaves with unit values on the de Rham prestacks of smooth algebras have universal arrows to
pullback along every map, kept by smooth changes of base; glued along smooth charts, they give one
along every map of an affine space to the gerbe of square roots over the stack of bundles.

See more: Gaitsgory and others, *Proof of the geometric Langlands conjecture I*, Section 1.3.

## Main results

* `DerivedGeometry.exists_isUniversalArrow_deRhamMap_of_charts`: into a prestack with charts.
* `LanglandsStatement.exists_isUniversalArrow_deRhamMap_gerbeBun`: into the gerbe.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat AlgebraicGeometry
open SSet.Truncated (HomotopyCategory)

namespace DerivedGeometry

open Prestack (QCoh underlyingPullback sheafPullback qcohHo)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemeDeRhamPrestackMap)
open LanglandsStatement (schemeDeRham)

variable {k : Type u} [Field k] [CharZero k]

/-- **Idempotents of sheaves up to homotopy split.** -/
theorem Prestack.isIdempotentComplete_qcohHo (Y : Prestack k) :
    IsIdempotentComplete (qcohHo.obj (op Y)) := by
  obtain ⟨_, _, _, _, _, _, -, -, hcop, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
  have : Limits.HasCoproductsOfShape ℕ (qcohHo.obj (op Y)) :=
    have := hcop Y
    Limits.hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  exact Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
    (C := qcohHo.obj (op Y))

/-- **An edge universal on the homotopy categories is a universal arrow to pullback.** -/
theorem Prestack.isUniversalArrow_of_isUniversalArrowTo {X Y : Prestack k} (f : X ⟶ Y)
    {c : (QCoh X : SSet.{u + 1}) _⦋0⦌} {d : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (η : Edge c ((underlyingPullback f).app _ d))
    (hu : (sheafPullback f).IsUniversalArrowTo (M := (SSet.hoObj c : qcohHo.obj (op X)))
      (N := SSet.hoObj d) (HomotopyCategory.homMk η.toTruncated)) :
    IsUniversalArrow (underlyingPullback f) η := by
  have := (Prestack.isStableCategory_qcoh X).quasicategory
  have := (Prestack.isStableCategory_qcoh Y).quasicategory
  refine underObjects.isUniversalArrow_of_isStronglyInitial
    (Prestack.isStronglyInitial_underObjects_underlyingPullback f η (fun x δ => ?_)
      (fun e he => ?_) (underObjects.base_ofEdge η) ?_)
  · obtain ⟨φ, hφ⟩ := (hu (SSet.hoObj x)).2 (HomotopyCategory.homMk δ.toTruncated)
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    exact ⟨e, hφ⟩
  · have : (HomotopyCategory.homMk e.toTruncated :
        (SSet.hoObj d : qcohHo.obj (op Y)) ⟶ SSet.hoObj d) = 𝟙 _ :=
      (hu _).1 (he.trans ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _)).symm)
    exact this ▸ inferInstanceAs (IsIso (𝟙 _))
  · rw [SSet.yonedaEquiv_symm_zero, underObjects.homotopy_const_ofEdge, lift_snd_assoc,
      Category.id_comp]

/-- **A universal arrow on the homotopy categories gives a universal edge.** -/
theorem Prestack.exists_isUniversalArrow_of_isUniversalArrowTo {X Y : Prestack k} (f : X ⟶ Y)
    (c : (QCoh X : SSet.{u + 1}) _⦋0⦌) {N : qcohHo.obj (op Y)}
    {η : (SSet.hoObj c : qcohHo.obj (op X)) ⟶ (sheafPullback f).obj N}
    (hη : (sheafPullback f).IsUniversalArrowTo η) :
    ∃ (d : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (e : Edge c ((underlyingPullback f).app _ d)),
      IsUniversalArrow (underlyingPullback f) e := by
  have := (Prestack.isStableCategory_qcoh X).quasicategory
  obtain ⟨d, rfl⟩ := HomotopyCategory.mk_surjective N
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq η
  exact ⟨d, e, isUniversalArrow_of_isUniversalArrowTo f e (he.symm ▸ hη)⟩

/-- **Smooth changes of base keep shriek images of sheaves with unit values**, along any map of
smooth algebras. -/
theorem isKeptUniversalAlong_deRham_of_smooth {A C A' C' : Type u} [CommRing A] [Algebra k A]
    [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra.Smooth k A]
    [Algebra.Smooth k C] {M : AlgSheaves (deRhamSpec k) C} (hM : IsUnitValued C M)
    {N : AlgSheaves (deRhamSpec k) A} {η : M ⟶ (algPullback (deRhamSpec k) A C).obj N}
    (hη : (algPullback (deRhamSpec k) A C).IsUniversalArrowTo η) [CommRing A'] [Algebra k A']
    [CommRing C'] [Algebra k C'] [Algebra A A'] [IsScalarTower k A A'] [Algebra A' C']
    [IsScalarTower k A' C'] [Algebra C C'] [IsScalarTower k C C'] [Algebra A C']
    [IsScalarTower A A' C'] [IsScalarTower A C C'] [Algebra.IsPushout A A' C C']
    [Algebra.Smooth A A'] : IsKeptUniversalAlong (deRhamSpec k) A C A' C' η := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  exact isKeptUniversalAlong_of_smooth (deRhamSpec k) IsUnitValued isUnitValued_algPullback
    (exists_isUniversalArrowTo_deRhamPullback (isEquivalence_toAnimated k)) hM
    (isKeptUniversalAlong_deRham (isEquivalence_toAnimated k)) hη

/-- Kept universality along a square of algebras, in terms of the maps of prestacks. -/
theorem isKeptUniversal_of_isKeptUniversalAlong {A C A' C' : Type u} [CommRing A] [Algebra k A]
    [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [CommRing A'] [Algebra k A']
    [CommRing C'] [Algebra k C'] [Algebra A A'] [IsScalarTower k A A'] [Algebra A' C']
    [IsScalarTower k A' C'] [Algebra C C'] [IsScalarTower k C C'] [Algebra A C']
    [IsScalarTower A A' C'] [IsScalarTower A C C'] {M : AlgSheaves (deRhamSpec k) C}
    {N : AlgSheaves (deRhamSpec k) A} {η : M ⟶ (algPullback (deRhamSpec k) A C).obj N}
    (h : IsKeptUniversalAlong (deRhamSpec k) A C A' C' η)
    {v : (deRhamSpec k).obj (op (CommAlgCat.of k C')) ⟶ (deRhamSpec k).obj (op (CommAlgCat.of k C))}
    {a' : (deRhamSpec k).obj (op (CommAlgCat.of k C')) ⟶
      (deRhamSpec k).obj (op (CommAlgCat.of k A'))}
    {w : (deRhamSpec k).obj (op (CommAlgCat.of k A')) ⟶ (deRhamSpec k).obj (op (CommAlgCat.of k A))}
    (hv : v = (deRhamSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k C C')).op)
    (ha' : a' = (deRhamSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A' C')).op)
    (hw : w = (deRhamSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A A')).op)
    (hsq : v ≫ (deRhamSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C)).op = a' ≫ w) :
    Prestack.IsKeptUniversal hsq η := by
  subst hv ha' hw
  exact h

/-- The same along a pushout square of smooth algebras. -/
theorem isKeptUniversal_deRhamSpec {A A' C C' : CommAlgCat.{u} k} (f : A ⟶ A') (g : A ⟶ C)
    (i : A' ⟶ C') (j : C ⟶ C') (hP : IsPushout f g i j) [Algebra.Smooth k A] [Algebra.Smooth k C]
    (hf : f.hom.toRingHom.Smooth)
    (hsq : (deRhamSpec k).map j.op ≫ (deRhamSpec k).map g.op =
      (deRhamSpec k).map i.op ≫ (deRhamSpec k).map f.op)
    {M : qcohHo.obj (op ((deRhamSpec k).obj (op C)))} (hM : IsUnitValued C M)
    {N : qcohHo.obj (op ((deRhamSpec k).obj (op A)))}
    {η : M ⟶ (sheafPullback ((deRhamSpec k).map g.op)).obj N}
    (hη : (sheafPullback ((deRhamSpec k).map g.op)).IsUniversalArrowTo η) :
    Prestack.IsKeptUniversal hsq η := by
  let _ : Algebra A C := g.hom.toRingHom.toAlgebra
  let _ : Algebra A A' := f.hom.toRingHom.toAlgebra
  let _ : Algebra A' C' := i.hom.toRingHom.toAlgebra
  let _ : Algebra C C' := j.hom.toRingHom.toAlgebra
  let _ : Algebra A C' := (f ≫ i).hom.toRingHom.toAlgebra
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun r => (g.hom.commutes r).symm
  have : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq fun r => (f.hom.commutes r).symm
  have : IsScalarTower k A' C' := IsScalarTower.of_algebraMap_eq fun r => (i.hom.commutes r).symm
  have : IsScalarTower k C C' := IsScalarTower.of_algebraMap_eq fun r => (j.hom.commutes r).symm
  have : IsScalarTower A A' C' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A C C' := IsScalarTower.of_algebraMap_eq fun a => congr($(hP.w).hom a)
  have : Algebra.Smooth A A' := RingHom.smooth_algebraMap.1 hf
  have : Algebra.IsPushout A A' C C' :=
    CommAlgCat.algebraIsPushout_of_isPushout hP rfl rfl rfl rfl
  exact isKeptUniversal_of_isKeptUniversalAlong (A := A) (C := C) (A' := A') (C' := C')
    (isKeptUniversalAlong_deRham_of_smooth (M := M) (N := N) (η := η) hM hη) rfl rfl rfl hsq

namespace ClassicalPrestack

variable {X : ClassicalPrestack k}

/-- **Shriek image on a chart.** -/
theorem exists_isUniversalArrow_pointMap {b c : X.obj} (m₁ : b ⟶ c)
    (hb : Algebra.Smooth k (X.p.obj b)) (hc : Algebra.Smooth k (X.p.obj c))
    {x : (QCoh (schemeDeRham (pointSpec c)) : SSet.{u + 1}) _⦋0⦌} (hx : HasUnitValues x) :
    ∃ (B : (QCoh (schemeDeRham (pointSpec b)) : SSet.{u + 1}) _⦋0⦌)
      (u : Edge x ((underlyingPullback (pointMap m₁)).app _ B)),
      IsUniversalArrow (underlyingPullback (pointMap m₁)) u := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  let A := X.p.obj b
  let C := X.p.obj c
  let _ : Algebra A C := (X.p.map m₁).hom.toRingHom.toAlgebra
  have : IsScalarTower k A C :=
    IsScalarTower.of_algebraMap_eq fun r => ((X.p.map m₁).hom.commutes r).symm
  obtain ⟨N, η, hη⟩ := exists_isUniversalArrowTo_of_smooth (deRhamSpec k) IsUnitValued
    isUnitValued_algPullback
    (exists_isUniversalArrowTo_deRhamPullback (isEquivalence_toAnimated k))
    (fun R _ _ => Prestack.isIdempotentComplete_qcohHo _) (A := A) (B := C)
    (M := (SSet.hoObj x : qcohHo.obj (op ((deRhamSpec k).obj (op C))))) ⟨x, hx, ⟨Iso.refl _⟩⟩
  exact Prestack.exists_isUniversalArrow_of_isUniversalArrowTo (pointMap m₁) x hη

/-- **Smooth changes of base keep the shriek images on charts.** -/
theorem keepsUniversalArrows_pointMap {a₀ b c b' c' : X.obj} {m₀ : a₀ ⟶ c} {m₁ : b ⟶ c}
    {m₀' : a₀ ⟶ c'} {m₁' : b' ⟶ c'} (t : b ⟶ b') (t₀ : c ⟶ c')
    (hb : Algebra.Smooth k (X.p.obj b)) (hc : Algebra.Smooth k (X.p.obj c))
    (huniv : ∀ {y : X.obj} (f : a₀ ⟶ y) (g : b ⟶ y), ∃! s : c ⟶ y, m₀ ≫ s = f ∧ m₁ ≫ s = g)
    (huniv' : ∀ {y : X.obj} (f : a₀ ⟶ y) (g : b' ⟶ y), ∃! s : c' ⟶ y, m₀' ≫ s = f ∧ m₁' ≫ s = g)
    (h₀ : m₀ ≫ t₀ = m₀') (h₁ : m₁ ≫ t₀ = t ≫ m₁') (ht : (X.p.map t).hom.toRingHom.Smooth)
    {x : (QCoh (schemeDeRham (pointSpec c)) : SSet.{u + 1}) _⦋0⦌} (hx : HasUnitValues x) :
    KeepsUniversalArrows (underlyingPullback (pointMap m₁)) (underlyingPullback (pointMap m₁'))
      (underlyingPullback (pointMap t₀)) (underlyingPullback (pointMap t)) x := by
  have := fun W : Prestack k => (Prestack.isStableCategory_qcoh W).quasicategory
  obtain ⟨d, e, he⟩ := exists_isUniversalArrow_pointMap m₁ hb hc hx
  have hsq : pointMap t₀ ≫ pointMap m₁ = pointMap m₁' ≫ pointMap t := by
    rw [← pointMap_comp, ← pointMap_comp, h₁]
  have hk : Prestack.IsKeptUniversal hsq (M := (SSet.hoObj x : qcohHo.obj (op _)))
      (N := SSet.hoObj d) (HomotopyCategory.homMk e.toTruncated) :=
    isKeptUniversal_deRhamSpec (X.p.map t) (X.p.map m₁) (X.p.map m₁') (X.p.map t₀)
      (isPushout_map_of_coproduct X huniv huniv' t t₀ h₀ h₁) ht hsq
      (M := (SSet.hoObj x : qcohHo.obj (op ((deRhamSpec k).obj (op (X.p.obj c))))))
      ⟨x, hx, ⟨Iso.refl _⟩⟩
      (N := (SSet.hoObj d : qcohHo.obj (op ((deRhamSpec k).obj (op (X.p.obj b))))))
      (η := HomotopyCategory.homMk e.toTruncated) fun W => by
        obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective W
        exact IsUniversalArrow.bijective_homMk he v
  have happ := Prestack.underlyingPullback_app_of_eq hsq d
  have hh : underlyingPullback (pointMap m₁) ≫ underlyingPullback (pointMap t₀) =
      underlyingPullback (pointMap t) ≫ underlyingPullback (pointMap m₁') := by
    rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_comp, hsq]
  exact keepsUniversalArrows_of_exists hh he (e' := (e.map _).ofEq rfl happ) rfl
    (Prestack.isUniversalArrow_of_isUniversalArrowTo _ _
      (Prestack.isUniversalArrowTo_homMk_map hsq e hk happ))

end ClassicalPrestack

/-- **Shriek images along maps into a prestack with smooth charts**, of sheaves with unit values
on a smooth affine scheme. -/
theorem exists_isUniversalArrow_deRhamMap_of_charts (X : ClassicalPrestack k) {Λ : Type (u + 1)}
    (a : Λ → X.obj)
    (ha : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)), ∃ (i : Λ) (b : X.obj) (m : x ⟶ b),
      Nonempty (a i ⟶ b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (hsmooth : ∀ i, Algebra.Smooth k (X.p.obj (a i)))
    (hpair : ∀ (i : Λ) (b : X.obj), Algebra.Smooth k (X.p.obj b) →
      ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), Algebra.Smooth k (X.p.obj c) ∧
        (X.p.map n).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {Y : Over (Spec (CommRingCat.of k))}
    (e₀ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y) [IsIso e₀]
    (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ X.toBasedCategory)
    {M : (QCoh (schemeDeRham Y) : SSet.{u + 1}) _⦋0⦌} (hM : HasUnitValues M) :
    ∃ (B : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
      (u : Edge M ((underlyingPullback (ClassicalPrestack.deRhamMap h)).app _ B)),
      IsUniversalArrow (underlyingPullback (ClassicalPrestack.deRhamMap h)) u :=
  ClassicalPrestack.exists_isUniversalArrow_deRhamMap X a (fun x _ => ha x) hpair hsmooth e₀ h M
    (fun _ m₁ hb hc _ => ClassicalPrestack.exists_isUniversalArrow_pointMap m₁ hb hc
      (hasUnitValues_underlyingPullback _ hM))
    fun _ _ _ _ t t₀ hb hc _ _ huniv huniv' h₀ h₁ ht =>
      ClassicalPrestack.keepsUniversalArrows_pointMap t t₀ hb hc huniv huniv' h₀ h₁ ht
        (hasUnitValues_underlyingPullback _ hM)

end DerivedGeometry

namespace LanglandsStatement

open DerivedGeometry ClassicalLanglands
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

/-- **Shriek images into the gerbe of square roots over the stack of bundles**, of sheaves with
unit values on affine spaces. -/
theorem exists_isUniversalArrow_deRhamMap_gerbeBun {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    (n : ℕ) :
    let Y := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k)))
    ∀ (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
      (M : (Prestack.QCoh (schemePointsPrestack Y).deRham : SSet.{u + 1}) _⦋0⦌),
      (∀ p : (Prestack.dgPoints (schemePointsPrestack Y).deRham : SSet.{u + 1}) _⦋0⦌,
        Nonempty (hoObj ((InfinityCat.underlyingMap (Prestack.evaluation _ p)
            (Prestack.evaluation_proj _ p)).app _ M) ≅
          hoObj ((InfinityCat.underlyingMap (Prestack.evaluation _ p)
            (Prestack.evaluation_proj _ p)).app _ (Prestack.structureSheaf _)))) →
      ∃ (B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
        (e : Edge M ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap h)).app _ B)),
        IsUniversalArrow (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap h)) e := by
  intro Y h M hM
  obtain ⟨I, a, hsm, hlift, ha⟩ := exists_smooth_gerbeCharts hG C L
  have : Algebra.Smooth k (CommAlgCat.of k (MvPolynomial (Fin n) k)) :=
    { formallySmooth := inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial (Fin n) k))
      finitePresentation :=
        inferInstanceAs (Algebra.FinitePresentation k (MvPolynomial (Fin n) k)) }
  refine exists_isUniversalArrow_deRhamMap_of_charts (squareRootGerbe L) a ha hsm
    (fun i b hb => ?_) (𝟙 Y) h hM
  have := hsm i
  obtain ⟨c, m, n', huniv, hn, hc⟩ :=
    exists_smooth_coproduct_squareRootGerbe_bunStack L (hlift i) b
  exact ⟨c, m, n', hc, hn, huniv⟩

end LanglandsStatement

end
