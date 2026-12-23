import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.LanglandsStatement.RankOne.EigenRestriction

/-!
# A Poincaré bundle over families of points of the Picard stack

Over a family `h` of local systems, a Poincaré bundle at the image of `x` under the Abel–Jacobi
map is the universal local system at `(h, x)`, and at a tensor product of two families of line
bundles it is the tensor product of its values at the two.

## Main results

* `LanglandsStatement.HasPoincareLaws.isTensorOf_familyValue`: multiplicativity.
* `LanglandsStatement.HasPoincareLaws.nonempty_iso_familyValue_abelJacobi`: the values at
  points of the curve.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {W X X' Y Y' : Prestack k}

/-- A map into a product followed by a product of maps is given by the composites. -/
theorem prod.lift_map (f : W ⟶ X) (g : W ⟶ Y) (α : X ⟶ X') (β : Y ⟶ Y') :
    prod.lift f g ≫ prod.map α β = prod.lift (f ≫ α) (g ≫ β) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
    ((Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.points α)
        (Limits.pullback.lift_fst _ _ _)))).trans (Limits.pullback.lift_fst _ _ _).symm))
    ((Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.points β)
        (Limits.pullback.lift_snd _ _ _)))).trans (Limits.pullback.lift_snd _ _ _).symm))))

/-- Tensor products of sheaves pull back to tensor products. -/
theorem isTensorOf_underlyingPullback [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) {n : ℕ}
    {M : Fin n → (QCoh Y : SSet.{u + 1}) _⦋0⦌} {t : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj Y) (fun i => (M i).1) t.1) :
    IsTensorOf (qcohProj X) (fun i => ((underlyingPullback f).app (op ⦋0⦌) (M i)).1)
      ((underlyingPullback f).app (op ⦋0⦌) t).1 := by
  have := quasicategory_dgAlgebra k
  exact h.map (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)

end DerivedGeometry.Prestack

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  {W : Prestack k} (h : W ⟶ localSystems X Z)

/-- The value of a sheaf on `LS × Pic_dR` at a family `h` of local systems and `p` of points of
`Pic_dR`. -/
abbrev familyValue (P : (Prestack.QCoh (Prestack.prod (localSystems X Z)
      (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌)
    (p : W ⟶ (picardPrestack X).deRham) : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (Prestack.prod.lift h p)).app (op ⦋0⦌) P

/-- **A Poincaré bundle at a tensor product of line bundles is the tensor product of its
values.** -/
theorem HasPoincareLaws.isTensorOf_familyValue (hP : HasPoincareLaws L a m P)
    (p : W ⟶ (picardSquare X).deRham) :
    IsTensorOf (Prestack.qcohProj W)
      ![(familyValue h P (p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X))).1,
        (familyValue h P (p ≫ ClassicalPrestack.deRhamMap (picardSquareSnd X))).1]
      (familyValue h P (p ≫ ClassicalPrestack.deRhamMap m)).1 := by
  let pull (F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :=
    (Prestack.underlyingPullback (Prestack.prod.map (𝟙 (localSystems X Z))
      (ClassicalPrestack.deRhamMap F))).app (op ⦋0⦌) P
  have key : ∀ F, familyValue h P (p ≫ ClassicalPrestack.deRhamMap F) =
      (Prestack.underlyingPullback (Prestack.prod.lift h p)).app (op ⦋0⦌) (pull F) := fun F =>
    ((Prestack.underlyingPullback_underlyingPullback _ _ P).trans (congrArg
      (fun t => (Prestack.underlyingPullback t).app (op ⦋0⦌) P)
      ((Prestack.prod.lift_map _ _ _ _).trans (by rw [Category.comp_id])))).symm
  have hm := Prestack.isTensorOf_underlyingPullback (Prestack.prod.lift h p)
    (M := ![pull (picardSquareFst X), pull (picardSquareSnd X)]) (t := pull m)
    (by convert hP.2.2 using 1; funext i; fin_cases i <;> rfl)
  rw [key, key, key]
  convert hm using 1
  funext i
  fin_cases i <;> rfl

/-- **A Poincaré bundle at a point of the curve is the universal local system there.** -/
theorem HasPoincareLaws.nonempty_iso_familyValue_abelJacobi (hP : HasPoincareLaws L a m P)
    (x : W ⟶ schemeDeRham X) :
    Nonempty (hoObj (familyValue h P (x ≫ ClassicalPrestack.deRhamMap a)) ≅
      hoObj ((Prestack.underlyingPullback (Prestack.prod.lift h x ≫
        (ObjectProperty.homMk (universalLocalSystem X Z) :
          Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z))).app (op ⦋0⦌) L)) := by
  obtain ⟨i⟩ := hP.2.1
  obtain ⟨e⟩ := Prestack.ZeroOnPoint.map_iso
    (Prestack.underlyingPullback (Prestack.prod.lift h x)) ⟨i⟩
  have hl : (Prestack.underlyingPullback (Prestack.prod.lift h x)).app (op ⦋0⦌)
      ((Prestack.underlyingPullback (Prestack.prod.map (𝟙 (localSystems X Z))
        (ClassicalPrestack.deRhamMap a))).app (op ⦋0⦌) P) =
      familyValue h P (x ≫ ClassicalPrestack.deRhamMap a) :=
    (Prestack.underlyingPullback_underlyingPullback _ _ P).trans (congrArg
      (fun t => (Prestack.underlyingPullback t).app (op ⦋0⦌) P)
      ((Prestack.prod.lift_map _ _ _ _).trans (congrArg (Prestack.prod.lift · _)
        (Category.comp_id h))))
  exact ⟨(eqToIso (congrArg hoObj hl.symm)) ≪≫ e ≪≫ eqToIso (congrArg hoObj
    (Prestack.underlyingPullback_underlyingPullback _ _ L))⟩

end LanglandsStatement
