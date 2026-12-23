import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AlgebraicClosure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistWeights
import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage

/-!
# The duals of images of shifts and twists

An exact functor between systems of Weil sheaves on two quotient stacks commutes with shifts. If it
also commutes with the twists by units, then the weights of the dual of the image of a complex give
those for its shifts and its twists. The direct images on an affine scheme of the inverse images on
a chart are an example.

## Main definitions

* `WebsterWilliamson.Weil.chartImageTwistIso`: these direct images commute with twists.

## Main results

* `WebsterWilliamson.Weil.hasPointwiseWeights_dual_shift`,
  `WebsterWilliamson.Weil.hasPointwiseWeights_dual_twist`: the weights of the duals.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section Chart

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {B : Type} [CommRing B] [Algebra k B]
  {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x) (u : Rˣ)

/-- The direct image on an affine scheme of the inverse image on a chart commutes with the twists by
units. -/
def chartImageTwistIso : unitTwist S F u ⋙ chartImage F hx R ≅
    chartImage F hx R ⋙ unitTwist (affineStack k B) F u :=
  NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (Iso.refl _)
    (NatTrans.ext (funext fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))))))) fun _ ↦
        ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
          ((Category.comp_id _).trans (Category.id_comp _).symm))

end Chart

variable [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {ℓ : ℕ}
  {G : WeilSystem S F O ⥤ WeilSystem T F O} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] {K : Plus (WeilSystem S F O)} {v : ℤ}
  (h : ∀ j, HasPointwiseWeights ((dualHomology T F O ℓ j).obj (op (G.mapDerivedPlus.obj K)))
    (Set.Iic (-v + j))) (d j : ℤ)

include h

/-- The weights of the dual of the image of a shift. -/
theorem hasPointwiseWeights_dual_shift : HasPointwiseWeights ((dualHomology T F O ℓ j).obj
    (op (G.mapDerivedPlus.obj (K⟦d⟧)))) (Set.Iic (-(v + d) + j)) := by
  obtain ⟨i⟩ := nonempty_shift_dualHomology_iso (S := T) (F := F) (R := O) (ℓ := ℓ)
    (sub_add_cancel j d)
  rw [show -(v + d) + j = -v + (j - d) by ring]
  exact (h (j - d)).of_iso ((dualHomology T F O ℓ j).mapIso
    ((G.mapDerivedPlus.commShiftIso d).app K).symm.op ≪≫ i.app (op (G.mapDerivedPlus.obj K)))

/-- The weights of the dual of the image of a half Tate twist. -/
theorem hasPointwiseWeights_dual_twist {r : Oˣ} (hr : (r : O) ^ 2 = Nat.card k)
    (e : unitTwist S F (r ^ (-d)) ⋙ G ≅ G ⋙ unitTwist T F (r ^ (-d))) :
    HasPointwiseWeights ((dualHomology T F O ℓ j).obj (op (G.mapDerivedPlus.obj
      ((unitTwist S F (r ^ (-d))).mapDerivedPlus.obj K)))) (Set.Iic (-(v - d) + j)) := by
  obtain ⟨i⟩ := nonempty_dualHomology_unitTwist_iso (ℓ := ℓ) (j := j) (r ^ (-d))
    (G.mapDerivedPlus.obj K)
  rw [← zpow_neg, neg_neg] at i
  refine HasPointwiseWeights.of_iso ((h j).unitTwist hr (d := d) fun u (hu : u ≤ -v + j) ↦
    Set.mem_Iic.2 (by lia)) ((dualHomology T F O ℓ j).mapIso
      ((derivedPlusCompIso e ≪≫ G.mapDerivedPlusComp _).app K).symm.op ≪≫ i)

end WebsterWilliamson.Weil
