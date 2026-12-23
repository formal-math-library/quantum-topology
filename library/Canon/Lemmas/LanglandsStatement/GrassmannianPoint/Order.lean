import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.BunBorel.MultiplicativeGroup
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Position

/-!
# Relative positions for the multiplicative group

For the multiplicative group the double coset of a loop is the order of a Laurent series.

## Main results

* `LanglandsStatement.GrassmannianPoint.exists_doubleCoset_iff_order`
* `LanglandsStatement.GrassmannianPoint.hasPosition_unique`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands.MultiplicativeGroup
open LanglandsTheory (loopTranslation cocharacterUnitPoint variableUnit)
open scoped PowerSeries LaurentSeries LaurentPolynomial

namespace LanglandsStatement.GrassmannianPoint

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The value of a cocharacter of the multiplicative group. -/
theorem gmPointValue_cocharacterUnitPoint {R : Type} [CommRing R] [Algebra k R] (l : ℤ →+ ℤ)
    (v : Rˣ) : gmPointValue k R (cocharacterUnitPoint (borelTorus k) l v) = v ^ l 1 := by
  refine Units.ext ?_
  change AddMonoidAlgebra.lift k R ℤ _
    (AddMonoidAlgebra.mapDomain l (AddMonoidAlgebra.single 1 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single]
  simp

variable {K : Type} [Field K] [Algebra k K]

/-- A loop of the multiplicative group is in the double coset of `t^l` if its order is `l(1)`. -/
theorem exists_doubleCoset_iff_order (g : LoopGroup k k[T;T⁻¹] K) (l : ℤ →+ ℤ) :
    (∃ a b : ArcGroup k k[T;T⁻¹] K, g = ArcGroup.toLoopGroup k k[T;T⁻¹] K a *
        loopTranslation (borelTorus k) l K * ArcGroup.toLoopGroup k k[T;T⁻¹] K b) ↔
      (gmPointValue k K⸨X⸩ g : K⸨X⸩).order = l 1 := by
  have harc (a : ArcGroup k k[T;T⁻¹] K) :
      gmPointValue k K⸨X⸩ (ArcGroup.toLoopGroup k k[T;T⁻¹] K a) =
        Units.map (HahnSeries.ofPowerSeries ℤ K : K⟦X⟧ →* K⸨X⸩) (gmPointValue k K⟦X⟧ a) :=
    Units.ext rfl
  have ht : gmPointValue k K⸨X⸩ (loopTranslation (borelTorus k) l K) =
      LaurentSeries.singleUnit K (l 1) :=
    (gmPointValue_cocharacterUnitPoint l _).trans (Units.ext
      ((Units.val_zpow_eq_zpow_val _ _).trans (RatFunc.single_zpow (l 1)).symm))
  constructor
  · rintro ⟨a, b, rfl⟩
    rw [map_mul, map_mul, LaurentSeries.order_units_mul, LaurentSeries.order_units_mul, ht,
      (LaurentSeries.order_eq_zero_iff_mem_range _).2 ⟨_, (harc a).symm⟩,
      (LaurentSeries.order_eq_zero_iff_mem_range _).2 ⟨_, (harc b).symm⟩,
      LaurentSeries.order_singleUnit, zero_add, add_zero]
  · intro h
    obtain ⟨p, hp⟩ := (LaurentSeries.order_eq_zero_iff_mem_range
      (gmPointValue k K⸨X⸩ g * (LaurentSeries.singleUnit K (l 1))⁻¹)).1 (by
        rw [LaurentSeries.order_units_mul, LaurentSeries.order_units_inv, h,
          LaurentSeries.order_singleUnit, add_neg_cancel])
    refine ⟨gmPointOfUnit k K⟦X⟧ p, 1, gmPointValue_injective k _ ?_⟩
    rw [map_one, mul_one, map_mul, harc, gmPointValue_gmPointOfUnit, ht, hp, inv_mul_cancel_right]

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type} [Unique I]
  [IsAlgClosed K] {R : CommAlgCat.{0} k} {A : GrassmannianPoint X (hopfGroup k k[T;T⁻¹]) I R}
  {f : R ⟶ CommAlgCat.of k K}

/-- A point of the Grassmannian of the multiplicative group has at most one position. -/
theorem hasPosition_unique {l m : ℤ →+ ℤ} (hl : A.HasPosition f (borelTorus k) l)
    (hm : A.HasPosition f (borelTorus k) m) : l = m := by
  obtain ⟨φ, ψ, h⟩ := exists_series (A.map f).points
  have hl' := hl
  obtain ⟨E, s, -, -, -, hE, hs, -⟩ := hl'
  obtain ⟨c, hc⟩ := exists_toClass_eq_ofSection E hs
  have key (n : ℤ →+ ℤ) := (hasPosition_iff_doubleCoset (borelTorus k) rfl (h _ rfl)
    (hE.symm.trans hc) n).trans (exists_doubleCoset_iff_order _ n)
  exact AddMonoidHom.ext_int (((key l).1 hl).symm.trans ((key m).1 hm))

end LanglandsStatement.GrassmannianPoint
