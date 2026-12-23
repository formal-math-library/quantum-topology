/-
The 3-sphere with faces of the unit colour.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.GluedSphere
import Canon.Lemmas.DefectTQFT.Walls.UnitPhase
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Weights
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Systems
import Canon.Lemmas.FurtherNotions.CommutativeDatum
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Systems of the 3-sphere with the unit colour

The unit of a modular category is a simple special orbifold datum without weights.  So a system of
the 3-sphere whose faces have the unit colour has the number of the 3-sphere.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.unitDatum`: the unit as a datum.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.datumCoupon_unitDatum`: its coupons are identities.
* `FurtherTheorems.GeneralisedOrbifolds.number_unitSystem`: the 3-sphere with faces of the unit colour.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT DGGPR TensorCat FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

attribute [local instance] DomainWallModels.unitFrobenius

section Datum

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The unit as a special orbifold datum without weights. -/
def unitDatum [IsTensor k C] (hθ : IsRibbon θ) : SpecialOrbifoldDatum k θ :=
  FurtherNotions.CommutativeDatum.datum (𝟙_ C)
    ⟨MulEquiv.ofBijective (algebraMap k (End (𝟙_ C))) IsTensor.unit_end,
      Algebra.algebraMap_eq_smul_one⟩
    hθ (Walls.unit_isSymmetricAlgebra hθ) (λ_ (𝟙_ C)).inv_hom_id

variable [IsTensor k C] (hθ : IsRibbon θ)

/-- The unit is a simple datum. -/
theorem isSimple_unitDatum : (unitDatum (k := k) hθ).IsSimple := by
  refine ⟨fun h => id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))
    (h.eq_of_src _ _), fun f _ _ _ => ?_⟩
  obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := C)).2 f
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

/-- The datum does not change the root of the dimension. -/
theorem sqrtDim_unitDatum (r : k) : (unitDatum hθ).sqrtDim r = r := by
  have h : endScalar k (ribbonTrace θ (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C))) = 1 := by
    simp only [Category.comp_id]
    exact IsTwist.ribbonScalarDim_unit k hθ.1
      (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k)))
  have h' : (unitDatum hθ).sqrtDim r = r / (((1 ^ 4 : kˣ) : k) * endScalar k (ribbonTrace θ
    (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)))) := rfl
  rw [h', h, one_pow, Units.val_one, _root_.one_mul, div_one]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The coupons of the datum are identities. -/
theorem datumCoupon_unitDatum (p : Bool) (m : Fin 4 → Fin 4 → ℕ) :
    datumCoupon (unitDatum (k := k) hθ) p m = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  let D := unitDatum (k := k) hθ
  have hreg : ∀ a, regionWeight D a = 1 := by
    intro a
    fin_cases a
    · exact actLeftBy_id D.bimodule.one_actLeft
    · exact actRightBy_id (D.actAt_one 0)
    · exact actRightBy_id (D.actAt_one 1)
  have hrow : ∀ u, rowWeight D u = 𝟙 _ := fun u => by
    simp only [rowWeight, lineWeight, hreg, one_pow, _root_.mul_one]
    exact id_tensorHom_id _ _
  have hα : D.alpha = 𝟙 _ := (λ_ (𝟙_ C)).hom_inv_id
  have hα' : D.alphaBar = 𝟙 _ := (λ_ (𝟙_ C)).hom_inv_id
  have hw : ∀ o u v, weightedCoupon D o u v = 𝟙 _ := fun o u v => by
    rw [weightedCoupon, hrow, hrow, hα, hα', ite_self, Category.comp_id, Category.comp_id]
  rw [datumCoupon, couponLabel, orientedCoupon, hw, hw, ite_self]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The datum has no weights at the vertices. -/
theorem systemFactor_unitDatum {W : Type} [TopologicalSpace W] {B : Set W}
    (T : DefectTQFT.TetraSystem W B) : systemFactor (unitDatum (k := k) hθ) T = 1 := by
  rw [systemFactor, show (unitDatum (k := k) hθ).phi = 1 from rfl, one_pow, Units.val_one]

end Datum

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **The number of the 3-sphere with faces of the unit colour** is that of the 3-sphere. -/
theorem number_unitSystem (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (Z : RTTheory k θ r) {T : TetraSystem (BordismB.sphere 2).carrier
      ((𝓡∂ (2 + 1)).boundary (BordismB.sphere 2).carrier)}
    (hor : T.IsOriented (BordismB.sphere 2).orientation) (hglue : T.IsGlued)
    (hT : ∀ a, T.mate a ≠ none) {f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty}
    (hf : (constData (T := T) (𝟙_ C) fun _ => 𝟙 _).IsGraphMap (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) (V := BordismB.sphere 2) Z.map 0 f) :
    Z.unit.hom ≫ f ≫ Z.unit.inv = r⁻¹ • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  have := hθ.1.1
  have : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  obtain ⟨w, hw⟩ := exists_isCentreWeighting T
  have hd : datumData (unitDatum (k := k) hθ.1.2) T w = constData (𝟙_ C) fun _ => 𝟙 _ :=
    congrArg (constData _) (funext fun t => datumCoupon_unitDatum hθ.1.2 _ _)
  have h := FurtherProofs.Orbifold.number_isGluedValue_sphere hθ hr
    (isSimple_unitDatum hθ.1.2) Z hT ⟨hor, hglue, w, hw, ⟨fun a ha => (hT a ha).elim,
      RetractPair.marksMatch_of_closed hT _⟩, f, hd ▸ hf,
      (by rw [systemFactor_unitDatum, one_smul])⟩
  rwa [sqrtDim_unitDatum] at h

end FurtherTheorems.GeneralisedOrbifolds

end
