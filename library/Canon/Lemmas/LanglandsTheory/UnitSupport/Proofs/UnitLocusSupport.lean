import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionValues
import Canon.Lemmas.LanglandsTheory.UnitLocus.CutOut
import Canon.Lemmas.LanglandsTheory.UnitSupport.Proofs.ConnectiveSupport

/-!
# A perverse crystal with strictly bounded values off the unit locus lives on it

The pullback to the Grassmannian of one point of a perverse sheaf on the local Hecke space, whose
values at the points off the unit locus are one degree below the bound of perversity, vanishes
there: it is supported on the unit locus.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `LanglandsTheory.UnitSupport.homologyVanishes_of_avoiding`: from bounds at models.
* `LanglandsTheory.UnitSupport.homologyVanishes_of_avoiding_of_positions`: from bounds by position.
* `LanglandsTheory.UnitSupport.mem_zeroCrystals_avoiding`: the crystal is zero off the unit locus.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement AlgebraicGeometry
open FactorisationOperation

namespace LanglandsTheory.UnitSupport

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))

/-- The points of the Grassmannian of one point avoiding the unit locus. -/
abbrev offUnit : Set (grassmannianGerbe k H X 0).obj :=
  Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0)

/-- **Values off the unit locus vanish when they are strictly below the bound of perversity**: for
a perverse pullback to the Grassmannian, if at the field points off the unit locus that models of
dimension `e` reach there is no homology above degree `-e`, there is none off the unit locus. -/
theorem homologyVanishes_of_avoiding (hp : IsShiftedPerverse M hM)
    (hbound : ∀ (a : (grassmannianGerbe k H X 0).obj),
      IsDomain ((grassmannianGerbe k H X 0).p.obj a) →
      Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a) →
      HasFiniteRationalFibres _ a → ∀ (e : ℕ),
      ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e →
        ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
          ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
            SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
              ClassicalPrestack.classicalPointAt y ∈ offUnit →
              ∀ φ : a ⟶ ClassicalPrestack.classicalPointAt y,
                Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom →
                ∀ n : ℤ, -(e : ℤ) < n → ∀ i,
                  ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
                    ).toDGModule.HomologyVanishes n)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈ offUnit) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  obtain ⟨N, hN, hperv⟩ := hp
  have hshift : ∀ z m, (∀ i, ((Prestack.valueTuple _ N z).obj i).toDGModule.HomologyVanishes m) ↔
      ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) z).obj i
        ).toDGModule.HomologyVanishes (m + 1) := fun z m => by
    have h := valueVanishes_iff_of_isShift _ (perverseShift 0) hN z m
    unfold ValueVanishes at h
    rw [tupleOf_sectionValue, tupleOf_sectionValue] at h
    rwa [show m - perverseShift 0 = m + 1 by simp [perverseShift]] at h
  have hall := Kashiwara.CutOut.homologyVanishes_of_leftOrthogonal
    (UnitLocus.cutOut_unitLocus k H X 0) N hperv.1
    (fun a ha hft hfin e he R hR z hz hoff φ hφ j hj => (hshift z j).2
      (hbound a ha hft hfin e he R hR z hz hoff φ hφ (j + 1) (by omega))) y hy (n - 1)
  simpa using (hshift y (n - 1)).1 hall

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

/-- **The same from bounds by position**: off the unit locus the values vanish at rational labels
and, at the others of the shape of `l` after an extension, above `β l`, where `β l ≤ -e` whenever a
model of dimension `e` reaches such a point. -/
theorem homologyVanishes_of_avoiding_of_positions (hp : IsShiftedPerverse M hM)
    (β : (Λ →+ ℤ) → ℤ)
    (hzero : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ClassicalPrestack.classicalPointAt y ∈ offUnit →
        ∀ x, RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt y) → ∀ (n : ℤ) i,
          ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
            ).toDGModule.HomologyVanishes n)
    (hpos : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ∀ (c : (grassmannianGerbe k H X 0).obj) (_ : ClassicalPrestack.classicalPointAt y ⟶ c)
          (l : Λ →+ ℤ), IsField ((grassmannianGerbe k H X 0).p.obj c) → c ∈ offUnit →
          (∀ x, ¬ RootedGrassmannianPoint.IsAt x c) → HasPositionShape c.obj P l →
          ∀ n, β l < n → ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
            ).toDGModule.HomologyVanishes n)
    (hdim : ∀ (a b : (grassmannianGerbe k H X 0).obj),
      IsDomain ((grassmannianGerbe k H X 0).p.obj a) →
      Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a) → HasFiniteRationalFibres _ a →
      ∀ (e : ℕ), ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e → ∀ φ : a ⟶ b,
        Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom →
        IsField ((grassmannianGerbe k H X 0).p.obj b) → b ∈ offUnit →
        (∀ x, ¬ RootedGrassmannianPoint.IsAt x b) →
        ∃ (c : (grassmannianGerbe k H X 0).obj) (_ : b ⟶ c) (l : Λ →+ ℤ),
          IsField ((grassmannianGerbe k H X 0).p.obj c) ∧ HasPositionShape c.obj P l ∧
            β l ≤ -(e : ℤ))
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈ offUnit) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  refine homologyVanishes_of_avoiding M hM hp
    (fun a ha hft hfin e he R hR z hz hoff φ hφ j hj => ?_) y hy n
  by_cases hx : ∃ x, RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt z)
  · obtain ⟨x, hx⟩ := hx
    exact hzero R hR z hz hoff x hx j
  obtain ⟨c, m, l, hc, hsc, hle⟩ :=
    hdim a _ ha hft hfin e he φ hφ (isField_classicalPointAt hR hz) hoff fun x h => hx ⟨x, h⟩
  have := hc.nontrivial
  exact hpos R hR z hz c m l hc (fun b ψ hb => hoff b (m ≫ ψ) hb)
    (fun x h => hx ⟨x, isAt_of_hom (isField_classicalPointAt hR hz) m h⟩) hsc j (hle.trans_lt hj)

omit [IsAlgClosed k] in
/-- **So the crystal is zero off the unit locus**, and comes from the unit locus by Kashiwara's
theorem. -/
theorem mem_zeroCrystals_avoiding
    (h : ∀ y, ClassicalPrestack.classicalPointAt y ∈
      (offUnit : Set (grassmannianGerbe k H X 0).obj) →
      ∀ (n : ℤ) i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
        ).toDGModule.HomologyVanishes n) :
    grassmannianRestriction M hM ∈ Kashiwara.zeroCrystals (grassmannianGerbe k H X 0) offUnit :=
  Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ h

end LanglandsTheory.UnitSupport

end
