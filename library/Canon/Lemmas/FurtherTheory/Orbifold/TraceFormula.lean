/-
The trace formula of `C_A` for every structure of bubble diagrams.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Nonzero
import Canon.Lemmas.FurtherTheory.Orbifold.Uniqueness
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The trace formula of `C_A`

For a simple datum the trace of a morphism of `C_A` is the trace in `C` of the morphism with the
weights `ψ` of both sides, divided by the trace of `ψ⁴`.

## Main results

* `FurtherTheory.Orbifold.unitComparison_ribbonTrace`: the trace is the loop of the cup and the cap.
* `FurtherTheory.Orbifold.endScalar_ribbonTrace_eq_div`: the trace formula.
-/

universe w v u

noncomputable section

namespace FurtherTheory.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X : D.CrossingObject}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (forget D).LaxMonoidal}

/-- In a structure of bubble diagrams the trace is the loop of the cup and the cap. -/
theorem unitComparison_ribbonTrace (hL : D.IsCanonicalStructure θ' L) (f : X ⟶ X) :
    D.unitComparison L ≫ (TensorCat.ribbonTrace θ' f).1 =
      (X.cupLeft ≫ f.1 ▷ (X.Xᘁ : C) ≫ X.capRight) ≫ D.unitComparison L := by
  obtain ⟨d, -, -, -, h₁, h₂, -⟩ := hL.duality X
  let m (Y Z : D.CrossingObject) : Y.X ⊗ Z.X ⟶ (Y ⊗ Z).X := L.μ Y Z
  have ml : ∀ {Y Y' : D.CrossingObject} (f : Y ⟶ Y') (Z : D.CrossingObject),
      f.1 ▷ Z.X ≫ m Y' Z = m Y Z ≫ (f ▷ Z).1 := fun f Z => L.μ_natural_left f Z
  replace h₁ : D.unitComparison L ≫ (η_ X (Xᘁ : D.CrossingObject)).1 =
    X.cupLeft ≫ X.X ◁ d.inv ≫ m X (Xᘁ : D.CrossingObject) := h₁
  replace h₂ : m X (Xᘁ : D.CrossingObject) ≫ (evaluationTwisted θ' X).1 =
    X.X ◁ d.hom ≫ X.capRight ≫ D.unitComparison L := h₂
  have e : TensorCat.ribbonTrace θ' f =
      η_ X (Xᘁ : D.CrossingObject) ≫ f ▷ (Xᘁ : D.CrossingObject) ≫ evaluationTwisted θ' X := by
    rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation, evaluationTwisted]
    simp
  rw [e, comp_fst, comp_fst, reassoc_of% h₁, ← reassoc_of% ml f, h₂, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc, d.inv_hom_id]
  simp

/-- The trace formula for every structure of bubble diagrams. -/
theorem smul_ribbonTrace_psi_of_isCanonicalStructure (hL : D.IsCanonicalStructure θ' L)
    (hD : D.IsSimple) (f : X ⟶ X) :
    TensorCat.endScalar k (TensorCat.ribbonTrace θ' f) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ (f.1 ≫ X.weightSq) := by
  obtain ⟨u, -⟩ := exists_unitObject_iso hL
  refine smul_ribbonTrace_psi (cancel_unitComparison hL ?_)
  have e : (TensorCat.ribbonTrace θ' f).1 =
      TensorCat.endScalar k (TensorCat.ribbonTrace θ' f) • 𝟙 (𝟙_ D.CrossingObject).X :=
    congrArg Subtype.val
      (TensorCat.endScalar_smul_id_eq (hD.bijective_algebraMap_of_iso u) _).symm
  rw [← unitComparison_ribbonTrace hL, e, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
    Category.id_comp]

omit [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] in
/-- The weight is the square of the two actions of `ψ`. -/
theorem omega_comp_omega (X : D.CrossingObject) :
    (actLeftBy X.bimodule.actLeft D.psi.hom ≫ actRightBy X.bimodule.actRight D.psi.hom) ≫
        actLeftBy X.bimodule.actLeft D.psi.hom ≫ actRightBy X.bimodule.actRight D.psi.hom =
      X.weightSq := by
  have hp := D.isCentralEnd_psi
  have e : actRightBy X.bimodule.actRight D.psi.hom ≫ actLeftBy X.bimodule.actLeft D.psi.hom =
      actLeftBy X.bimodule.actLeft D.psi.hom ≫ actRightBy X.bimodule.actRight D.psi.hom :=
    actRightBy_naturality (actLeftBy_actRight X.bimodule.actLeft_actRight _) _
  rw [Category.assoc, reassoc_of% e, weightSq,
    ← actLeftBy_comp X.bimodule.mul_actLeft D.psi.hom hp.mul_right,
    ← actRightBy_comp X.bimodule.actRight_mul D.psi.hom hp.mul_left, Category.assoc]

/-- **The trace formula**: the trace of `C_A` is that of `C` with `ψ` acting twice on both sides,
divided by the trace of `ψ⁴`. -/
theorem endScalar_ribbonTrace_eq_div [IsAlgClosed k] [TensorCat.IsFusion k C]
    (hL : D.IsCanonicalStructure θ' L) (hD : D.IsSimple) (f : X ⟶ X) :
    TensorCat.endScalar k (TensorCat.ribbonTrace θ' f) =
      TensorCat.endScalar k (TensorCat.ribbonTrace θ (f.1 ≫
          (actLeftBy X.bimodule.actLeft D.psi.hom ≫ actRightBy X.bimodule.actRight D.psi.hom) ≫
            actLeftBy X.bimodule.actLeft D.psi.hom ≫ actRightBy X.bimodule.actRight D.psi.hom)) /
        TensorCat.endScalar k
          (TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) := by
  rw [eq_div_iff hD.endScalar_psi_ne_zero, ← TensorCat.endScalar_smul TensorCat.IsFusion.unit_end,
    smul_ribbonTrace_psi_of_isCanonicalStructure hL hD, ← omega_comp_omega]

end FurtherTheory.Orbifold

end
