import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.FurtherTheorems.PerfectStacks.DualisableFamilies

/-!
# Perfect complexes have duals among the perfect complexes

The dual of a dualisable object is dualisable, so every perfect complex has a dual in the symmetric
monoidal infinity-category of perfect complexes.

## Main results

* `FurtherTheorems.PerfectStacks.isDualisable_perfProj`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

section Colours

variable {E E' : Type*} [Category* E] [Category* E'] {P : E ⥤ FinPtd.{w}} {P' : E' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (R : OperatorMap P P')

/-- A faithful map of categories of operators is faithful on the objects over `{*, 1}`. -/
theorem faithful_colourFunctor [R.functor.Faithful] : (colourFunctor hP hP' R).Faithful where
  map_injective h := Subtype.ext (R.functor.map_injective (congrArg Subtype.val h))

/-- A fully faithful map of categories of operators is full on the objects over `{*, 1}`. -/
theorem full_colourFunctor [R.functor.Full] [R.functor.Faithful] :
    (colourFunctor hP hP' R).Full where
  map_surjective {x y} u := by
    obtain ⟨v, hv⟩ := R.functor.map_surjective u.1
    refine ⟨⟨v, IsHomLift.of_fac' P _ _ x.2 y.2 ?_⟩, Subtype.ext hv⟩
    have h := (R.map_eq v).symm.trans ((congrArg P'.map hv).trans
      (map_colourHom (P := P') (x := R.colour x) (y := R.colour y) u))
    rw [← cancel_epi (eqToHom (R.obj_eq x.1)), ← cancel_mono (eqToHom (R.obj_eq y.1).symm)]
    simpa using h

end Colours

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The perfect complexes on a prestack, as a symmetric monoidal infinity-category. -/
noncomputable abbrev perfMonoidal : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨_, perfProj Y, isSymmetricMonoidal_perfProj Y⟩

/-- **Every perfect complex has a dual that is a perfect complex.** -/
theorem isDualisable_perfProj (M : (underlying (perfProj Y) : SSet.{u + 1}) _⦋0⦌) :
    IsDualisable (perfProj Y) M := by
  let R := ofSymMon (C := perfMonoidal Y) (D := qcMonoidal Y) (isSymMonFunctor_perfTensor_ι Y)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := (qcMonoidal Y).isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (QCTensor Y : SSet.{u + 1}) := quasicategory_of_innerFibration (qcProj Y)
  have : R.functor.Full := ⟨fun {a b} => (bijective_map_ι_fullSubcomplex a.as.as b.as.as).2⟩
  have : R.functor.Faithful := ⟨fun {a b} => by
    exact (bijective_map_ι_fullSubcomplex a.as.as b.as.as).1⟩
  have := faithful_colourFunctor (isOperatorCategory_homotopyIndex (perfMonoidal Y))
    (isOperatorCategory_homotopyIndex (qcMonoidal Y)) R
  have := full_colourFunctor (isOperatorCategory_homotopyIndex (perfMonoidal Y))
    (isOperatorCategory_homotopyIndex (qcMonoidal Y)) R
  let F := colourFunctor (isOperatorCategory_homotopyIndex (perfMonoidal Y))
    (isOperatorCategory_homotopyIndex (qcMonoidal Y)) R
  let M' : (QC Y : SSet.{u + 1}) _⦋0⦌ := ⟨M.1.1, M.2⟩
  obtain ⟨y, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := qcMonoidal Y)).1
    ((mem_perfTensor_iff (M := M')).1 M.1.2)
  obtain ⟨v, hv⟩ := exists_fibreObj_eq (qcMonoidal Y) y.1 y.2
  obtain rfl : (underlyingToColours (qcMonoidal Y)).obj (Truncated.HomotopyCategory.mk v) = y :=
    Subtype.ext hv
  have hv' : v.1 ∈ (perfTensor Y).obj _ := (mem_perfTensor_iff (M := v)).2
    ((isDualisable_iff_exactPairing (C := qcMonoidal Y)).2
      ⟨_, ⟨BraidedCategory.exactPairing_swap (colourAt (qcMonoidal Y) M') _⟩⟩)
  let N : (underlying (perfProj Y) : SSet.{u + 1}) _⦋0⦌ := ⟨⟨v.1, hv'⟩, v.2⟩
  have q : ExactPairing (F.obj (colourAt (perfMonoidal Y) M))
    (F.obj (colourAt (perfMonoidal Y) N)) := p
  exact (isDualisable_iff_exactPairing (C := perfMonoidal Y)).2
    ⟨_, ⟨ExactPairing.ofFullyFaithful F _ (colourAt (perfMonoidal Y) N)⟩⟩

end FurtherTheorems.PerfectStacks
