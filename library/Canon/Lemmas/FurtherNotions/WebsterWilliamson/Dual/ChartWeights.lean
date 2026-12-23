import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Twists

/-!
# The weights of the duals on the charts

A complex of Weil systems on a quotient stack has weights at least `v`, if for every chart in a
smooth affine scheme the dual of its direct image there has weights at most `-v`.

## Main definitions

* `WebsterWilliamson.Weil.HasChartWeights ℓ v`: the complexes with this property.

## Main results

* `WebsterWilliamson.Weil.HasChartWeights.shift`, `WebsterWilliamson.Weil.HasChartWeights.twist`:
  the weights of shifts and of half Tate twists.
-/

open CategoryTheory DerivedCategory Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O]

/-- The complexes of Weil systems with weights at least `v`: the cohomology sheaf in degree `j` of
the dual on a chart has weights at most `-v + j`. -/
def HasChartWeights (ℓ : ℕ) (v : ℤ) : ObjectProperty (Plus (WeilSystem S F O)) := fun K ↦
  ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B) (x : S.Points (B ⧸ I))
    (hx : IsSmooth x) (j : ℤ), HasPointwiseWeights ((dualHomology (affineStack k B) F O ℓ j).obj
      (op ((chartImage F hx O).mapDerivedPlus.obj K))) (Set.Iic (-v + j))

namespace HasChartWeights

variable {ℓ : ℕ} {v w : ℤ} {K : Plus (WeilSystem S F O)}

instance :
    (HasChartWeights ℓ v : ObjectProperty (Plus (WeilSystem S F O))).IsClosedUnderIsomorphisms where
  of_iso e h B _ _ _ I x hx j := (h B I x hx j).of_iso ((dualHomology (affineStack k B) F O ℓ
    j).mapIso ((chartImage F hx O).mapDerivedPlus.mapIso e).op)

theorem mono (h : HasChartWeights ℓ v K) (hw : w ≤ v) : HasChartWeights ℓ w K :=
  fun B _ _ _ I x hx j ↦ (h B I x hx j).mono (Set.Iic_subset_Iic.2 (by lia))

/-- A shift adds to the weights. -/
theorem shift (h : HasChartWeights ℓ v K) (d : ℤ) : HasChartWeights ℓ (v + d) (K⟦d⟧) :=
  fun B _ _ _ I x hx j ↦ hasPointwiseWeights_dual_shift (h B I x hx) d j

/-- A half Tate twist lowers the weights. -/
theorem twist (h : HasChartWeights ℓ v K) {r : Oˣ} (hr : (r : O) ^ 2 = Nat.card k) (d : ℤ) :
    HasChartWeights ℓ (v - d) ((unitTwist S F (r ^ (-d))).mapDerivedPlus.obj K) :=
  fun B _ _ _ I x hx j ↦ hasPointwiseWeights_dual_twist (h B I x hx) d j hr
    (chartImageTwistIso hx _)

end HasChartWeights

end WebsterWilliamson.Weil
