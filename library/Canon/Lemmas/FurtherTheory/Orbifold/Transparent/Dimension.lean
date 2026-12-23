/-
The dimension of `C_A` from the pipes around the unit.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.Transparent.Muger
import Canon.Lemmas.FurtherTheory.Orbifold.Transparent.UnitLoops

/-!
# The dimension of `C_A`

The pipes around the unit, summed with the dimensions of `C`, give `(tr ψ⁴)²` times the dimension
of `C_A` on one side and `φ⁻⁸` times that of `C` on the other.

## Main results

* `FurtherTheory.Orbifold.sqrtDim_sq_eq_premodularDim`: the dimension formula.
-/

universe w v u

noncomputable section

namespace FurtherTheory.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [IsAlgClosed k]
  [CharZero k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

omit [IsIdempotentComplete C] [CharZero k] in
set_option backward.isDefEq.respectTransparency false in
/-- The map of elements of `A` around the pipes of the unit has trace `φ⁻⁸`. -/
theorem trace_pipeLoops_unit (hD : D.IsSimple) :
    LinearMap.trace k (𝟙_ C ⟶ D.unitObject.X)
      (Linear.rightComp k (𝟙_ C) (innerLoop D.unitObject ≫ outerLoop D.unitObject ≫
        loop θ (dualFront D.unitObject ≫ pipeGo D.unitObject) ≫
        loop θ ((β_ D.unitObject.X (D.Tᘁ : C)).hom ≫ pipeGi D.unitObject))) =
      ((D.phi ^ (-8 : ℤ) : kˣ) : k) := by
  let t : k := endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))
  let p : k := ((D.phi ^ 4 : kˣ) : k)
  let Ro : D.A ⟶ D.A := loop θ (dualFront D.unitObject ≫ pipeGo D.unitObject)
  let Ri : D.A ⟶ D.A := loop θ ((β_ D.unitObject.X (D.Tᘁ : C)).hom ≫ pipeGi D.unitObject)
  let ev : (𝟙_ C ⟶ D.A) →ₗ[k] k :=
    { toFun := fun q => (p * t)⁻¹ * endScalar k (q ≫ (D.psi.hom ≫ D.psi.hom) ≫ ε[D.A])
      map_add' := fun a b => by rw [Preadditive.add_comp, endScalar_add IsTensor.unit_end, mul_add]
      map_smul' := fun c a => by
        rw [Linear.smul_comp, endScalar_smul IsTensor.unit_end, RingHom.id_apply, smul_eq_mul]
        ring }
  let v : 𝟙_ C ⟶ D.A := (η[D.A] ≫ D.psi.hom ≫ D.psi.hom) ≫ Ro ≫ Ri
  have hpt : p * t ≠ 0 := mul_ne_zero (Units.ne_zero _) hD.endScalar_psi_ne_zero
  have hG : Linear.rightComp k (𝟙_ C) (innerLoop D.unitObject ≫ outerLoop D.unitObject ≫
      Ro ≫ Ri) = ev.smulRight v := by
    ext q
    change q ≫ innerLoop D.unitObject ≫ outerLoop D.unitObject ≫ Ro ≫ Ri =
      ((p * t)⁻¹ * endScalar k (q ≫ (D.psi.hom ≫ D.psi.hom) ≫ ε[D.A])) • v
    rw [mul_smul, ← Linear.smul_comp, ← smul_comp_innerLoop_comp_outerLoop_unit hD q,
      Linear.smul_comp, smul_smul, inv_mul_cancel₀ hpt, one_smul]
    simp
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) D.unitObject.X
  rw [hG, LinearMap.trace_smulRight]
  change (p * t)⁻¹ * endScalar k (v ≫ (D.psi.hom ≫ D.psi.hom) ≫ ε[D.A]) = _
  have e1 : v ≫ (D.psi.hom ≫ D.psi.hom) ≫ ε[D.A] =
      (((D.phi ^ (-2 : ℤ) : kˣ) : k) * ((D.phi ^ (-2 : ℤ) : kˣ) : k)) •
        ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) := by
    simp only [v, Category.assoc]
    have hi := innerRightLoop_unit (D := D)
    have ho := outerRightLoop_unit (D := D)
    simp only [Category.assoc] at hi ho
    erw [hi]
    simp only [Linear.comp_smul, mul_smul]
    erw [ho]
  rw [e1, endScalar_smul IsTensor.unit_end]
  have e2 : ((D.phi ^ (-8 : ℤ) : kˣ) : k) * p =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) * ((D.phi ^ (-2 : ℤ) : kˣ) : k) := by
    simp only [p, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    norm_num
  rw [← e2]
  change (p * t)⁻¹ * (_ * p * t) = _
  field_simp
  exact div_self hpt

omit [CharZero k] in
set_option backward.isDefEq.respectTransparency false in
/-- **The dimension of `C_A`**, given objects that represent `x ↦ (x ⟶ a)` whose weighted
monodromy with the unit has the trace of the unit around a pipe. -/
theorem sqrtDim_sq_eq_premodularDim (hC : IsModular k θ) (hD : D.IsSimple) {r : k}
    (hr : r ^ 2 = premodularDim k θ) (R : C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ R a) ≃ₗ[k] (X.X ⟶ a))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ R a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    (h : ∀ a, endScalar k (ribbonTrace (orbifoldTwist D)
          (((β_ (𝟙_ D.CrossingObject) (R a)).hom ≫ (β_ (R a) (𝟙_ D.CrossingObject)).hom) ≫
            𝟙_ D.CrossingObject ◁ weightEndo (φ a))) •
          ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
        ribbonTrace θ (pipeFront (D.unitObject) (dualFront D.unitObject) a ≫
          pipeBack D.unitObject (pipeGi D.unitObject) (pipeGo D.unitObject) a)) :
    D.sqrtDim r ^ 2 = premodularDim k (orbifoldTwist D) := by
  have := isFusion_crossingObject D hD
  have : Simple (𝟙_ D.CrossingObject) := simple_unit_of_isSemisimple k
  have hA : IsPremodular k (orbifoldTwist D) := ⟨inferInstance, isRibbon_orbifoldTwist D hD⟩
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have key := sum_dim_mul_ribbonTrace_pipe_eq_of_transparent hC.1 hD
    (X := 𝟙_ D.CrossingObject) (mugerCenter_unit D.CrossingObject) R φ hφ (dualFront D.unitObject)
    (pipeGi D.unitObject) (pipeGo D.unitObject) h
  have h1 : ribbonScalarDim k (orbifoldTwist D) (𝟙_ D.CrossingObject) = 1 :=
    (congrArg (endScalar k) (ribbonDim_unit (orbifoldTwist D) hA.2.1.app_unit)).trans
      (endScalar_id k (id_nonzero (𝟙_ D.CrossingObject)))
  have e : ∑ a : SimpleClass C, ribbonScalarDim k θ a.out * endScalar k (ribbonTrace θ
      (pipeFront D.unitObject (dualFront D.unitObject) a.out ≫
        pipeBack D.unitObject (pipeGi D.unitObject) (pipeGo D.unitObject) a.out)) =
      premodularDim k θ * ((D.phi ^ (-8 : ℤ) : kˣ) : k) := by
    rw [← trace_pipeLoops_unit hD, hC.premodularDim_mul_trace_rightComp k]
    simp only [ribbonTrace_pipeFront_pipeBack]
  erw [e, h1, _root_.mul_one] at key
  let t : k := endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))
  have h8 : ((D.phi ^ (-8 : ℤ) : kˣ) : k) * ((D.phi ^ 4 : kˣ) : k) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_mul, ← zpow_natCast, ← zpow_add]
    simp
  change (r / (((D.phi ^ 4 : kˣ) : k) * t)) ^ 2 = _
  rw [div_pow, hr, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (Units.ne_zero _)
    hD.endScalar_psi_ne_zero))]
  linear_combination -premodularDim k θ * h8 + ((D.phi ^ 4 : kˣ) : k) ^ 2 * key

end FurtherTheory.Orbifold

end
