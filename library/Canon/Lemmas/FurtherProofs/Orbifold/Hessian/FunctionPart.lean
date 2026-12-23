/-
Function parts of the pairs of a section and a one-form over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.FieldTerm

/-!
# Function parts

The pairs `(h, 0)` of the smooth pairs `(h, b)` of a section and a one-form over a closed
three-orbifold.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.functionPart`: the pairs `(h, 0)`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isFieldTerm_functionPart`: they are of order zero.
* `FurtherProofs.Orbifold.QuaternionBundle.isSymmetric_functionPart`: symmetry.
-/

open Module

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (imaginary pairsIn valuesIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3}

/-- The pair `(h, 0)` of a pair `(h, b)`. -/
def functionMap : End ℝ (pairsIn imaginary (valuesIn 3 imaginary)) where
  toFun p := ⟨WithLp.toLp 2 (p.1.fst, 0), p.2.1, (valuesIn 3 imaginary).zero_mem⟩
  map_add' _ _ := Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext rfl (add_zero 0).symm
  map_smul' c _ := Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext rfl (smul_zero c).symm

namespace QuaternionBundle

variable (F : QuaternionBundle T)

/-- The function parts are smooth. -/
private theorem isSmoothField_functionMap :
    F.imaginaryPairs.IsSmoothField fun _ => functionMap := fun _ hw =>
  InstantonKnot.QuaternionBundle.isSmooth_imaginaryPairs (F := F.onCover).2
    ⟨(InstantonKnot.QuaternionBundle.isSmooth_imaginaryPairs (F := F.onCover).1 hw).1,
      InstantonKnot.MetricBundle.isSmooth_zero⟩

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace X]

/-- The smooth pair `(h, 0)` of a smooth pair `(h, b)`. -/
def functionPart : Module.End ℝ (SmoothSection F.imaginaryPairs) where
  toFun u := .mk _ (fun x => functionMap (u x)) (F.isSmoothField_functionMap.isSmooth u.isSmooth)
  map_add' u v := DFunLike.ext _ _ fun x => map_add functionMap (u x) (v x)
  map_smul' c u := DFunLike.ext _ _ fun x => map_smul functionMap c (u x)

theorem functionPart_apply (u : SmoothSection F.imaginaryPairs) (x : X) :
    F.functionPart u x = functionMap (u x) := rfl

theorem isFieldTerm_functionPart : IsFieldTerm F.functionPart :=
  ⟨_, F.isSmoothField_functionMap, F.functionPart_apply⟩

theorem isSymmetric_functionPart : F.functionPart.IsSymmetric := fun u v => by
  borelize X
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
  simp [functionPart_apply, functionMap, WithLp.prod_inner_apply]

end QuaternionBundle

end FurtherProofs.Orbifold
