/-
The modular category of a simple special orbifold datum.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.CanonicalStructure
import Canon.Lemmas.FurtherTheory.Orbifold.Transparent.PipeMonodromy
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularityCriterion

/-!
# The modular category of a simple special orbifold datum

The category `C_A` of a simple datum in a braided fusion category has the monoidal, braided and
ribbon structure of the bubble diagrams.  If `C` is modular and the characteristic is zero, then
`C_A` is modular, and the square of `sqrtDim` is its dimension.

## Main results

* `FurtherTheory.Orbifold.exists_isCanonicalStructure`: the structure.
* `FurtherTheory.Orbifold.exists_isCanonicalStructure_isModular`: it is modular, and its dimension.
-/

universe v u

noncomputable section

namespace FurtherTheory.Orbifold

open CategoryTheory MonoidalCategory DefectTQFT SpecialOrbifoldDatum.CrossingObject

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

/-- The category `C_A` of a simple datum in a braided fusion category has the structure of the
bubble diagrams. -/
theorem exists_isCanonicalStructure [TensorCat.IsFusion k C] (hD : D.IsSimple) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (forget D).LaxMonoidal), D.IsCanonicalStructure θ' L :=
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k (C := C)
  ⟨monoidalCategory, braidedCategory, rightRigidCategory, orbifoldTwist D, laxForget,
    isCanonicalStructure_orbifoldTwist D hD⟩

/-- The category `C_A` of a simple datum in a modular category is modular with the structure of the
bubble diagrams, and `sqrtDim` is a square root of its dimension. -/
theorem exists_isCanonicalStructure_isModular [CharZero k] (hC : TensorCat.IsModular k θ)
    (hD : D.IsSimple) {r : k} (hr : r ^ 2 = TensorCat.premodularDim k θ) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (forget D).LaxMonoidal), D.IsCanonicalStructure θ' L ∧ TensorCat.IsModular k θ' ∧
        D.sqrtDim r ^ 2 = TensorCat.premodularDim k θ' := by
  have := hC.1.1
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k (C := C)
  let _ : MonoidalCategory D.CrossingObject := monoidalCategory
  let _ : BraidedCategory D.CrossingObject := braidedCategory
  let _ : RightRigidCategory D.CrossingObject := rightRigidCategory
  have := isFusion_crossingObject D hD
  have hθ := isRibbon_orbifoldTwist D hD
  refine ⟨monoidalCategory, braidedCategory, rightRigidCategory, orbifoldTwist D, laxForget,
    isCanonicalStructure_orbifoldTwist D hD,
    (TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _
      ⟨inferInstance, hθ⟩ fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X).2
        ⟨fun h0 => ?_, hasTrivialMugerCenter_crossingObject hC hD⟩,
    sqrtDim_sq_eq_premodularDim_crossingObject hC hD hr⟩
  obtain ⟨x, hx, hx'⟩ := TensorCat.isTotallyPositive_globalDim k D.CrossingObject 0
    (by rw [hθ.globalDim_eq_premodularDim k, h0, minpoly.zero, Polynomial.aeval_X])
  exact hx.ne' (Complex.ofReal_eq_zero.1 hx'.symm)

end FurtherTheory.Orbifold

end
