import Canon.Lemmas.LanglandsTheory.Tori.EigenValues
import Canon.Lemmas.LanglandsTheory.Tori.ModificationAtPoint
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.PuncturedCurveClasses

/-!
# The eigen property of a Poincaré bundle for families of line bundles with related classes

Over an affine base a family of line bundles is its class.  So two families whose classes differ by
a power of the class `O(x)` of a moving point of the curve, as they do for a modification at `x`,
have values of a Poincaré bundle that differ by the same power of the universal local system
at `x`.

## Main results

* `LanglandsTheory.classAt_addPoints`: the classes of families with points added.
* `LanglandsTheory.familyClass_eq_mul_zpow_of_classAt_eq`: families whose classes differ by a power
  of a point.
* `LanglandsTheory.classAt_familyAtlas_eq_mul_zpow`: a modification gives such families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
open ClassicalLanglands LanglandsStatement LanglandsStatement.RankOne LanglandsSpectral.RK1
open AlgebraicGeometry.Scheme.LineClass (along along_along)

namespace LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- The class of a family with points added is its class times the classes of the points. -/
theorem classAt_addPoints (hm : HasTensorValues m) {Y : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (l : List (Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)) (z : Y.obj) :
    classAt (addPoints a m F l) z =
      classAt F z * (l.map fun x => classAt (x.comp a) z).prod := by
  induction l generalizing F with
  | nil => exact (mul_one _).symm
  | cons x l ih =>
    refine (ih (addPoint a m F x)).trans ?_
    rw [show classAt (addPoint a m F x) z = classAt F z * classAt (x.comp a) z from
      classAt_prodLift_comp hm F (x.comp a) z, List.map_cons, List.prod_cons, mul_assoc]

variable [CharZero k] {Z W : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  {Y : ClassicalPrestack k} {z : Y.obj}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The eigen property from classes**: over a base with an initial point, a family whose class is
that of another times the `n`-th power of the class of a point has the value of the other times
the `n`-th power of the universal local system at the point. -/
theorem familyClass_eq_mul_zpow_of_classAt_eq (hm : HasTensorValues m)
    (hP : HasPoincareLaws L a m P) (hW : IsSymmetricMonoidal (Prestack.qcohProj W))
    (h : W ⟶ localSystems X Z)
    (T : W ⟶ Y.deRham) (hz : Limits.IsInitial z)
    {F G : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (x : Y.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) (n : ℤ)
    (e : classAt G z = classAt F z * classAt (x.comp a) z ^ n) :
    familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap G) =
      familyClass hW h P (T ≫ ClassicalPrestack.deRhamMap F) *
        ↑((isUnit_universalClass hP hW h (T ≫ ClassicalPrestack.deRhamMap x)).unit ^ n) := by
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℕ, n = p - q := ⟨n.toNat, (-n).toNat, by omega⟩
  have hc : classAt (addPoints a m G (List.replicate q x)) z =
      classAt (addPoints a m F (List.replicate p x)) z := by
    rw [classAt_addPoints hm, classAt_addPoints hm, List.map_replicate, List.map_replicate,
      List.prod_replicate, List.prod_replicate, e, zpow_sub, zpow_natCast, zpow_natCast,
      ← mul_assoc, inv_mul_cancel_right]
  obtain ⟨α⟩ := nonempty_natTrans_of_classAt_eq hz hc
  have key := familyClass_mul_prod_eq hP hW h T α
  rw [List.map_replicate, List.map_replicate, List.prod_replicate, List.prod_replicate] at key
  obtain ⟨u, hu⟩ := isUnit_universalClass hP hW h (T ≫ ClassicalPrestack.deRhamMap x)
  rw [show (isUnit_universalClass hP hW h (T ≫ ClassicalPrestack.deRhamMap x)).unit = u from
    Units.ext hu.symm, zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, ← mul_assoc]
  rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at key
  exact (Units.eq_mul_inv_iff_mul_eq _).2 key

omit [CharZero k] in
/-- The families of two line bundles on `X × S` whose classes differ by a power of the class of a
point `y` of the curve have classes that differ by that power of the class at `y`. -/
theorem classAt_familyAtlas_eq_mul_zpow [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (ha : HasPointValues a) {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X)
    {L M : (X ⊗ S).left.LineBundle} (n : ℤ)
    (e : Scheme.LineClass.mk M.1 M.2 =
      Scheme.LineClass.mk L.1 L.2 * (Autoduality.graphIdealClass y)⁻¹ ^ n)
    (z : (schemePrestack S).obj) :
    classAt (familyAtlas M) z =
      classAt (familyAtlas L) z * classAt ((schemePrestackMap y).comp a) z ^ n := by
  let g := (algSpec (CommRingCat.of k)).map (eqToHom ((schemePrestackMap y).w_obj z)).op
  have hg : g ≫ z.2 ≫ y = z.2 ≫ y :=
    (congrArg (· ≫ z.2 ≫ y) ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _)
  have hy : classAt ((schemePrestackMap y).comp a) z =
      along (X ◁ z.2) (Autoduality.graphIdealClass y)⁻¹ := by
    refine (classAt_comp a (schemePrestackMap y) z).trans ((congrArg _ (classAt_abelJacobi ha _)).trans
      ((map_inv (Scheme.LineClass.pullback _) _).trans (Eq.trans (congrArg (·⁻¹) ?_)
        (map_inv (Scheme.LineClass.pullback (X ◁ z.2).left) _).symm)))
    exact (Autoduality.along_graphIdealClass g (z.2 ≫ y)).trans
      ((congrArg Autoduality.graphIdealClass hg).trans
        (Autoduality.along_graphIdealClass z.2 y).symm)
  refine (classAt_familyAtlas M z).trans ?_
  refine (congrArg (Scheme.LineClass.pullback (X ◁ z.2).left) e).trans ?_
  refine (map_mul (Scheme.LineClass.pullback (X ◁ z.2).left) _ _).trans ?_
  exact congrArg₂ (· * ·) (classAt_familyAtlas L z).symm
    ((map_zpow (Scheme.LineClass.pullback (X ◁ z.2).left) _ n).trans (congrArg (· ^ n) hy.symm))

end LanglandsTheory

end
