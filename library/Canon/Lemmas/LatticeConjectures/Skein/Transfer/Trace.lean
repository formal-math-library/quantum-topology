import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.LatticeConjectures.Modular.QTrace
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Dimension
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Realise

/-!
# The trace of a realised morphism

In a premodular category with coordinates the scalar of the trace of a realised endomorphism is
the quantum trace: a copy of a label projected to itself has the dimension of the label.

## Main results

* `LatticeConjectures.Skein.endScalar_ribbonTrace_realMap`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat
open LatticeConjectures.Modular (qtrace)

namespace LatticeConjectures.Skein

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- **The trace of a realised endomorphism is its quantum trace.** -/
theorem endScalar_ribbonTrace_realMap (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
    {X : T.Obj} (f : X ⟶ X) :
    endScalar ℂ (ribbonTrace θ (realMap S f)) = qtrace f := by
  have := hC.1
  have hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) :=
    IsTensor.unit_end (k := ℂ) (C := C)
  simp only [realMap, qtrace, Matrix.trace, Matrix.diag, Finset.mul_sum,
    CraneYetter.endScalar_ribbonTrace_sum hu, CraneYetter.endScalar_ribbonTrace_smul hu]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single x]
  · rw [ribbonTrace_comm, realIncl_realProj, if_pos rfl, mul_comm]
    exact congrArg (· * _) (ribbonScalarDim_eq_qdim hC hS a)
  · intro y hy
    rw [ribbonTrace_comm, realIncl_realProj, if_neg hy, ribbonTrace_zero, endScalar_zero, mul_zero]

end LatticeConjectures.Skein
