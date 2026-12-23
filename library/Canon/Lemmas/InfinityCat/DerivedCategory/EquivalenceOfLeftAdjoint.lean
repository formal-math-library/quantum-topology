import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.AdjointFibrant
import Canon.Lemmas.CategoryTheory.Functor.RightDeformation
import Canon.Lemmas.InfinityCat.LocalizationInverse
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Equivalences of derived infinity-categories from left adjoints of complexes

Let `l` be a left adjoint functor from the cochain complexes of an abelian category to those of a
Grothendieck abelian category, preserving monomorphisms and quasi-isomorphisms. If the functor
that it induces on derived categories is an equivalence, then it induces an equivalence of the
localisations of the nerves of complexes at quasi-isomorphisms: an inverse is the right adjoint
applied to fibrant replacements.

## Main results

* `InfinityCat.isEquivalence_of_derived_leftAdjoint`: the criterion.
-/

noncomputable section

universe w w₁ w₂ v u

open CategoryTheory Limits Simplicial SSet

namespace InfinityCat

variable {A B : Type u} [Category.{v} A] [Abelian A] [Category.{v} B] [Abelian B]
  [IsGrothendieckAbelian.{w} B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  {l : CochainComplex A ℤ ⥤ CochainComplex B ℤ} {r : CochainComplex B ℤ ⥤ CochainComplex A ℤ}

open CobordismGeneral.Localisation in
/-- A left adjoint of complexes that preserves monomorphisms and quasi-isomorphisms and induces an
equivalence of derived categories induces an equivalence of localisations at
quasi-isomorphisms. -/
theorem isEquivalence_of_derived_leftAdjoint (adj : l ⊣ r) [l.PreservesMonomorphisms]
    (hl : ∀ ⦃K K' : CochainComplex A ℤ⦄ (f : K ⟶ K'), QuasiIso f → QuasiIso (l.map f))
    (F : DerivedCategory A ⥤ DerivedCategory B) (e : DerivedCategory.Q ⋙ F ≅ l ⋙ DerivedCategory.Q)
    [F.IsEquivalence] {L D : SSet.{max u v}} [Quasicategory L] [Quasicategory D]
    {i : nerve (CochainComplex A ℤ) ⟶ L} {loc : nerve (CochainComplex B ℤ) ⟶ D}
    (hi : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) i)
    (hloc : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))) loc)
    {Φ : L ⟶ D} (hΦ : AreNaturallyEquivalent (i ≫ Φ) (nerveMap l ≫ loc)) :
    IsEquivalence Φ := by
  obtain ⟨R, η, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{w} B
  let WA := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let WB := HomologicalComplex.quasiIso B (ComplexShape.up ℤ)
  have hη : ∀ b, WB (η.app b) := fun b => (hR b).2.1
  -- the right adjoint preserves quasi-isomorphisms between resolved complexes
  have hr : ∀ {b b' : CochainComplex B ℤ} (f : R.obj b ⟶ R.obj b'), QuasiIso f →
      QuasiIso (r.map f) := fun {b b'} f _ => by
    have := (hR b).2.2.1
    have := (hR b').2.2.1
    exact CochainComplex.quasiIso_map_rightAdjoint adj (hR b).2.2.2 (hR b').2.2.2 f
  have hRr : ∀ ⦃b b' : CochainComplex B ℤ⦄ (f : b ⟶ b'), QuasiIso f → QuasiIso (r.map (R.map f)) :=
    fun b b' f _ => hr _ <| by
      have := (hR b).2.1
      have := (hR b').2.1
      have h : f ≫ η.app b' = η.app b ≫ R.map f := η.naturality f
      have : QuasiIso (η.app b ≫ R.map f) := h ▸ inferInstance
      exact quasiIso_of_comp_left (η.app b) _
  have hinv : WB.IsInvertedBy (R ⋙ r ⋙ DerivedCategory.Q) := fun b b' f hf =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 (hRr f hf)
  -- the derived adjunction
  let RF := Localization.lift (R ⋙ r ⋙ DerivedCategory.Q) hinv DerivedCategory.Q
  let β := Functor.resolutionUnit (L := DerivedCategory.Q) (F := r ⋙ DerivedCategory.Q) WB η RF
  have hβ : ∀ b, IsIso (β.app (R.obj b)) := Functor.isIso_resolutionUnit_app WB η RF fun b =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 (hr _ (hη (R.obj b)))
  have : RF.IsRightDerivedFunctor β WB := Functor.isRightDerivedFunctor_of_resolution η β hη hβ
  have : F.IsLeftDerivedFunctor e.hom WA := Functor.isLeftDerivedFunctor_of_inverts WA F e
  have : (F ⋙ RF).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight e.hom RF) WA :=
    Functor.isLeftDerivedFunctor_of_inverts WA (F ⋙ RF)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e RF)
  have : (RF ⋙ F).IsRightDerivedFunctor
      (Functor.whiskerRight β F ≫ (Functor.associator _ _ _).hom) WB :=
    Functor.isRightDerivedFunctor_whiskerRight_of_resolution η β F hη hβ
  let adj' := adj.derived WA WB e.hom β
  have : RF.IsEquivalence := adj'.isEquivalence_right_of_isEquivalence_left
  -- the unit and the counit at resolved complexes are quasi-isomorphisms
  have hunit : ∀ a, QuasiIso (adj.unit.app a ≫ r.map (η.app (l.obj a))) := fun a => by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_comp]
    have h := adj.derivedη_fac_app WA e.hom β a
    rw [Functor.resolutionUnit_app] at h
    have : IsIso ((adj.derivedη WA e.hom β).app (DerivedCategory.Q.obj a) ≫ RF.map (e.hom.app a)) :=
      inferInstanceAs (IsIso (adj'.unit.app (DerivedCategory.Q.obj a) ≫ RF.map (e.hom.app a)))
    rw [h, Functor.comp_map, ← Category.assoc] at this
    exact IsIso.of_isIso_comp_right _ ((Localization.Lifting.iso DerivedCategory.Q WB
      (R ⋙ r ⋙ DerivedCategory.Q) RF).inv.app (l.obj a))
  have hcounit : ∀ b, QuasiIso (adj.counit.app (R.obj b)) := fun b => by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    have h := adj.derivedε_fac_app WB e.hom β (R.obj b)
    have : IsIso (F.map (β.app (R.obj b)) ≫
        (adj.derivedε WB e.hom β).app (DerivedCategory.Q.obj (R.obj b))) := by
      have := hβ b
      exact inferInstanceAs (IsIso (F.map (β.app (R.obj b)) ≫
        adj'.counit.app (DerivedCategory.Q.obj (R.obj b))))
    rw [h] at this
    exact IsIso.of_isIso_comp_left (e.hom.app (r.obj (R.obj b))) _
  -- the right adjoint of resolved complexes is inverse after localising
  let unit : 𝟭 (CochainComplex A ℤ) ⟶ l ⋙ R ⋙ r :=
    adj.unit ≫ Functor.whiskerLeft l (Functor.whiskerRight η r)
  let counit : (R ⋙ r) ⋙ l ⟶ R := Functor.whiskerLeft R adj.counit
  have hA : NatEquiv (nerveMap (l ⋙ R ⋙ r) ≫ i) i :=
    natEquiv_symm (natEquiv_nerveMap_comp_of_app hi.1 unit hunit :)
  have hB : NatEquiv (nerveMap ((R ⋙ r) ⋙ l) ≫ loc) loc :=
    natEquiv_trans (natEquiv_nerveMap_comp_of_app hloc.1 counit hcounit)
      (natEquiv_symm (natEquiv_nerveMap_comp_of_app hloc.1 η hη) :)
  obtain ⟨e', he', hnat⟩ := exists_isEquivalence_of_inverse_functors hi hloc l (R ⋙ r) hl hRr hA hB
  exact he'.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hi
    ‹Quasicategory D› (natEquiv_trans hnat
      (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hΦ)))))

end InfinityCat

end
