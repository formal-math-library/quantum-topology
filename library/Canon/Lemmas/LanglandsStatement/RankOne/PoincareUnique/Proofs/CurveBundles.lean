import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.CurveCohomology
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.SchemeClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TrivialAlongPoint

/-!
# Line bundles on the product of a derived point with a curve

A line bundle on the product of a prestack with a derived point of one generator is, up to a line
bundle on the prestack, given by a class of degree two of the structure sheaf.  A curve has no such
class, so the line bundles on its product with the derived point come from the curve.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.exists_eq_pullbackClass_snd`: prestacks without classes.
* `LanglandsSpectral.RankOne.DerivedPoint.exists_eq_pullbackClass_snd_of_curve`: curves.
-/

universe u

open CategoryTheory Limits SSet InfinityCat AlgebraicGeometry DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.Prestack (pullbackClass pullbackClass_pullbackClass
  SheafClasses exists_sheafClass_eq pullbackClass_sheafClass)
open DerivedGeometry.Prestack (isStableCategory_qcoh eq_zero_of_curve isLocalAlong_prodMap toPoint
  underlyingPullback_id)
open ClassicalLanglands (schemePrestack)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)

include D

/-- **Line bundles on the product of a derived point with a prestack** come from the prestack if its
structure sheaf has no classes of degree two. -/
theorem exists_eq_pullbackClass_snd {U : Prestack k}
    (hU : ∀ e : unitSheaf U ⟶ (unitSheaf U)⟦(2 : ℤ)⟧, e = 0)
    {c : SheafClasses (Prestack.prod O U)} (hc : IsUnit c) :
    ∃ b, c = pullbackClass (Prestack.prod.snd O U) b := by
  obtain ⟨v, rfl⟩ := hc
  obtain ⟨o, ho⟩ := D.exists_point_detecting
  let s : U ⟶ Prestack.prod O U := Prestack.prod.lift (toPoint U ≫ o) (𝟙 U)
  let q := Units.map (pullbackClass (Prestack.prod.snd O U)) (Units.map (pullbackClass s) v)
  have hq : pullbackClass s (Units.val (v * q⁻¹)) = 1 := by
    rw [← Units.coe_map, Units.val_eq_one, map_mul, map_inv, mul_inv_eq_one, ← Units.val_inj]
    change _ = pullbackClass _ (pullbackClass _ (pullbackClass _ (Units.val v)))
    obtain ⟨x, hx⟩ := exists_sheafClass_eq (pullbackClass s (Units.val v))
    rw [pullbackClass_pullbackClass s, _root_.DerivedGeometry.Prestack.prod.lift_snd, ← hx,
      pullbackClass_sheafClass, underlyingPullback_id]
    exact hx.symm
  obtain ⟨δ⟩ := D.nonempty_colourFromPoint_iso_degree
    (L := (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) (Iso.refl _)
  obtain ⟨e, he⟩ := D.exists_isBundleOfClass_of_pullback_eq_one δ (ho U _ hq)
  have he0 : e = 0 := by
    obtain ⟨i⟩ := RK1.nonempty_iso_hoPullback_shift (toPoint U) 2
    rw [← cancel_mono i.hom, zero_comp]
    exact hU _
  exact ⟨_, congrArg Units.val (mul_inv_eq_one.1 (Units.val_eq_one.1 (he.eq_one_iff_prod.2 he0)))⟩

/-- **Line bundles on the product of a derived point with a curve** come from the curve. -/
theorem exists_eq_pullbackClass_snd_of_curve [IsAlgClosed k]
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    {c : SheafClasses (Prestack.prod O (schemePrestack X).toPrestack)} (hc : IsUnit c) :
    ∃ b, c = pullbackClass (Prestack.prod.snd O (schemePrestack X).toPrestack) b := by
  obtain ⟨F, θ, hθ⟩ := exists_schemeStacks k (𝟭 (Over (AlgebraicGeometry.Spec (CommRingCat.of k))))
  obtain ⟨μ, hμ⟩ := (schemePrestack X).exists_toPrestackUnit_comp_eq (U := F.obj X) (θ.app X)
  have hb : Function.Bijective (pullbackClass (Prestack.prod.map (𝟙 O) μ)) :=
    _root_.LanglandsSpectral.RankOne.bijective_pullbackClass_of_isLocalAlong fun V hV =>
      isLocalAlong_prodMap O (fun V hV => IsLocalAlong.of_comp_left
        (ClassicalPrestack.isLocalAlong_toPrestackUnit _ hV.1) (hμ ▸ (hθ X).2.2 V hV.1 hV)) hV
  obtain ⟨c', rfl⟩ := hb.2 c
  obtain ⟨b, rfl⟩ := D.exists_eq_pullbackClass_snd
    (fun e => eq_zero_of_curve (suspensionShiftIso (isStableCategory_qcoh (F.obj X)))
      (fun _ => Iff.rfl) (hθ X) e) ((isUnit_map_iff (MulEquiv.ofBijective _ hb) c').1 hc)
  refine ⟨pullbackClass μ b, ?_⟩
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    _root_.DerivedGeometry.Prestack.prod.map_snd]

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
