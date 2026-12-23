/-
The rational points of a complex curve on its Riemann surface.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.GlobalFunctions
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.Points

/-!
# Rational points, uniformisers and regular functions

A rational point `x` of a smooth projective connected curve `X` over `ℂ` is a place of its field
of rational functions, a uniformiser at `x` is one at the place, and the expansion of rational
functions on the punctured disc at `x` is the one in powers of the uniformiser.  Rational functions
regular at the places of an open subset are the sections over it.

## Main definitions

* `StackVerlinde.Bridge.ratPlace x`: the place of a rational point.

## Main results

* `StackVerlinde.Bridge.isExpansion_laurentExpansion`: the expansion at a rational point.
* `StackVerlinde.Bridge.exists_toRational_eq`: regular rational functions are sections.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet ClassicalLanglands
open CurveField CurveField.Complex

noncomputable section

namespace StackVerlinde.Bridge

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]

/-- Rational functions regular at the places of an open subset are sections over it. -/
theorem exists_toRational_eq {U : X.left.Opens} [Nonempty U] {f : RationalFunctions X}
    (hf : ∀ y : Surface (RationalFunctions X), (closedPoint y : X.left) ∈ U → f ∈ y.place.ring) :
    ∃ s : Γ(X.left, U), toRational U s = f := by
  refine CurveBridge.exists_germToFunctionField_eq (U := U) f fun x hx => ?_
  rcases CurveBridge.eq_genericPoint_or_isClosed X.hom x with rfl | hcl
  · exact ⟨f, congrArg (fun e => (e : X.left.presheaf.stalk _ ⟶ _) f)
      (X.left.presheaf.stalkSpecializes_refl (genericPoint X.left))⟩
  · have h : closedPoint (CurveBridge.placeEquiv X.hom ⟨x, hcl⟩) = ⟨x, hcl⟩ :=
      (CurveBridge.placeEquiv X.hom).symm_apply_apply _
    exact (CurveBridge.mem_toPlace_ring_iff X.hom ⟨x, hcl⟩ f).1
      (hf (CurveBridge.placeEquiv X.hom ⟨x, hcl⟩) (by rw [h]; exact hx))

variable (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X)

/-- The local ring at a rational point is a discrete valuation ring. -/
instance isDiscreteValuationRing_stalk :
    IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x)) :=
  CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)

/-- The place of a rational point. -/
def ratPlace : Surface (RationalFunctions X) :=
  CurveBridge.placeEquiv X.hom ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩

/-- The point of the place is the rational point. -/
theorem closedPoint_ratPlace : (closedPoint (ratPlace x) : X.left) = ratPointImage x :=
  congrArg Subtype.val ((CurveBridge.placeEquiv X.hom).symm_apply_apply _)

variable {x} {t : X.left.presheaf.stalk (ratPointImage x)}

/-- A germ at a rational point as a rational function. -/
def germToRational : X.left.presheaf.stalk (ratPointImage x) →+* RationalFunctions X :=
  algebraMap _ X.left.functionField

/-- The germs are the rational functions regular at the point. -/
theorem mem_ratPlace_ring_iff {f : RationalFunctions X} :
    f ∈ (ratPlace x).place.ring ↔ ∃ a, germToRational (x := x) a = f :=
  CurveBridge.mem_toPlace_ring_iff X.hom _ f

/-- A uniformiser at the point is one at the place. -/
theorem ord_germToRational (ht : IsUniformizerAt x t) :
    ord (ratPlace x).place (germToRational t) = 1 := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hexp : ht.laurentExpansion (algebraMap _ _ t) = HahnSeries.single 1 1 :=
    (ht.laurentExpansion_algebraMap t).trans ht.laurentExpansionStalk_self
  have h0 : algebraMap _ X.left.functionField t ≠ 0 := fun h => by
    rw [h, map_zero] at hexp
    exact HahnSeries.single_ne_zero one_ne_zero hexp.symm
  exact (CurveBridge.ord_toPlace X.hom ⟨_, isClosed_singleton_ratPointImage x⟩ _).symm.trans
    ((ht.order_laurentExpansion h0).symm.trans
      (by rw [hexp, HahnSeries.order_single one_ne_zero]))

/-- **The expansion at a rational point** is the one in powers of the uniformiser. -/
theorem isExpansion_laurentExpansion (ht : IsUniformizerAt x t) :
    IsExpansion (ratPlace x) (germToRational t) ht.laurentExpansion where
  map_const c := by
    have h : algebraMap ℂ (RationalFunctions X) c =
        germToRational (constantsToStalk X (ratPointImage x) c) :=
      (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf (U := ⊤) trivial
        (genericPoint_specializes (ratPointImage x)) _).symm
    rw [h]
    refine (ht.laurentExpansion_algebraMap _).trans ?_
    have hc : ht.expansion (constantsToStalk X (ratPointImage x) c) = PowerSeries.C c :=
      congrArg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of (PowerSeries ℂ) => φ c)
        ht.constantsToStalk_comp_expansion
    rw [IsUniformizerAt.laurentExpansionStalk, RingHom.comp_apply, hc, HahnSeries.ofPowerSeries_C]
    rfl
  coeff_eq_zero f hf n hn := by
    obtain ⟨a, rfl⟩ := mem_ratPlace_ring_iff.1 hf
    refine (congrArg (HahnSeries.coeff · n) (ht.laurentExpansion_algebraMap a)).trans ?_
    exact (PowerSeries.coeff_coe _ _).trans (if_pos hn)
  map_self := (ht.laurentExpansion_algebraMap t).trans ht.laurentExpansionStalk_self

end StackVerlinde.Bridge
