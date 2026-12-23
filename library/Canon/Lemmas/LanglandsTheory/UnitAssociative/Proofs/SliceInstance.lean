import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.HeckeSlices
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepSlice

/-!
# Chains of steps over their whole are classified by a presented functor

The chains of steps under a chain of the whole are classified on reduced algebras by the families
of lattices at the cuts, and these are presented by a sequence of schemes projective over the
algebra of the whole.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.Translations.exists_stepSlice_classification`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry InfinityCat
open LanglandsTheory.Hecke

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Translations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)
  (p : ℕ) (v : ChainFibre k H X (outputPart (stepsOperation p)))

include hH in
/-- **The classification of the chains of steps over their whole**: an invariant in a functor
presented by schemes projective over the algebra of the whole, which is natural, lies over the
parameters, determines the chains and takes every value. -/
theorem exists_stepSlice_classification :
    ∃ (F : CommAlgCat.{u} k ⥤ Type (u + 1))
      (π : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
        ((algSpec (CommRingCat.of k)).obj (op v.1.algebra)) ⋙ uliftFunctor.{u + 1})
      (c : ∀ w : (stepSlice p v).obj, F.obj ((stepSlice p v).p.obj w))
      (D : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k)))
      (κ : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (D.obj j) ⋙ uliftFunctor.{u + 1} ⟶ F)
      (q : ∀ j, D.obj j ⟶ (algSpec (CommRingCat.of k)).obj (op v.1.algebra)),
      (∀ {w w' : (stepSlice p v).obj} (φ : w ⟶ w'),
        F.map ((stepSlice p v).p.map φ) (c w) = c w') ∧
      (∀ w : (stepSlice p v).obj, (coyonedaIsoSchemePoints v.1.algebra).inv.app _
        (π.app _ (c w)).down = ClassicalPrestack.valueAt (stepSliceParams p v) w) ∧
      (∀ {w w' : (stepSlice p v).obj} (e : (stepSlice p v).p.obj w = (stepSlice p v).p.obj w'),
        _root_.IsReduced ((stepSlice p v).p.obj w) → F.map (eqToHom e) (c w) = c w' →
          ∃! φ : w ⟶ w', (stepSlice p v).p.map φ = eqToHom e) ∧
      (∀ A : CommAlgCat.{u} k, _root_.IsReduced A → ∀ a : F.obj A,
        ∃ (w : (stepSlice p v).obj) (e : (stepSlice p v).p.obj w = A),
          F.map (eqToHom e) (c w) = a) ∧
      IsIndPresentation D κ ∧ (∀ j, IsProjectiveOver (q j)) ∧
      ∀ j, Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (q j))
        uliftFunctor.{u + 1} = κ j ≫ π := by
  classical
  obtain ⟨K⟩ := hH.nonempty_matrixModel
  let Cs := sliceConditions (isHecke_stepsOperation p) v K.c
  have : Finite Cs.Cond := inferInstanceAs (Finite (ULift _))
  have := Fintype.ofFinite (ULift.{u} (PointsDescend.InputSet (stepsOperation.{u} p)))
  obtain ⟨D, κ, hκ, hq⟩ :=
    Cs.exists_isIndPresentation_familiesPoints K.isComatrix K.adjoin_eq_top K.isIntegral
  choose q hq hqκ using hq
  exact ⟨Cs.families K.isComatrix ⋙ uliftFunctor.{u + 1}, Cs.familiesPoints K.isComatrix,
    fun w => ULift.up (cutFamily (isHecke_stepsOperation p) K.c K.isComatrix w), D, κ, q,
    fun φ => congrArg ULift.up (cutFamily_push (isHecke_stepsOperation p) K.c K.isComatrix φ),
    familiesPoints_cutFamily (isHecke_stepsOperation p) v K.isComatrix,
    fun e _ h => existsUnique_sliceHom_of_cutFamily (isHecke_stepsOperation p) K.c K.isComatrix
      K.adjoin_eq_top e (congrArg ULift.down h),
    fun A _ L => (exists_slice_cutFamily_eq (hC := chainBase_exists_lift)
      (hC' := chainBase_existsUnique_factor) (isHecke_stepsOperation p) v K.isComatrix
      K.adjoin_eq_top L.down).imp fun _ ⟨h, hL⟩ => ⟨h, congrArg ULift.up hL⟩,
    hκ, hq, hqκ⟩

end LanglandsTheory.Translations

end
