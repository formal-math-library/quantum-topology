/-
The vacua of a simple Lie algebra on the pointed curves of a labelled marked surface, with the
operators by which they propagate and by which the motions of curves act.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.Lemmas.FurtherProofs.LevelVacua.LevelData

/-!
# Vacua on pointed curves

For weights of one level of a simple Lie algebra at the marked points of a surface, the vacua of a
pointed curve are the linear forms on the tensor product of the integrable modules of these weights
and of the weight `0` at the further points that are killed by the functions with values in the
algebra that are regular off all the points.  A form for the curve with more of these points
restricts to one for fewer by inserting highest vectors, and a motion of curves acts by Sugawara's
operators.

## Main definitions

* `LevelVacua.vacua`: the vacua of a pointed curve.
* `LevelVacua.IsPropagation`: forms which propagation of vacua relates.
* `LevelVacua.motionOperator`: the operator of the expansions of a motion.
-/

noncomputable section

open scoped TensorProduct Topology Manifold ContDiff
open BordismB CFT LieAlgebra ModularFunctor FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData) {S : MarkedSurface} {m : ℕ}

/-- The weights at all points of a pointed curve: the given ones at the marked points and `0` at
the further points. -/
def pointWeight (l : S.points → D.Label) : PointIndex S m → D.Label :=
  Sum.elim l fun _ => LabelSet.one

/-- The tensor product of the integrable modules at all points of a pointed curve. -/
abbrev StateSpace (l : S.points → D.Label) (m : ℕ) : Type :=
  ⨂[ℂ] i : PointIndex S m, D.module (pointWeight D l i)

/-- The **space of vacua** of a pointed curve with weights at the marked points: the linear forms on
the tensor product of the integrable modules of these weights, and of the weight `0` at the further
points, which vanish on the image of every `f ⊗ x`, for `x` in the algebra and `f` holomorphic off
the points and meromorphic at them; that is, the dual of the coinvariants.  The surface may be
disconnected or empty: on the empty surface the space is `ℂ`, and on a disjoint union the functions
of the components are independent. -/
def vacua (c : PointedCurve S m) (l : S.points → D.Label) :
    Submodule ℂ (Module.Dual ℂ (StateSpace D l m)) :=
  haveI := Classical.decEq (PointIndex S m)
  (conformalRelations c.insertion fun i => D.rep (pointWeight D l i)).dualAnnihilator

/-- The form `Φ'` for more points and the form `Φ` for fewer are related by **propagation of
vacua** along `j`: `Φ'` takes a tensor with the highest vector of weight `0` at every new point to
the value of `Φ` at the tensor of the other factors. -/
def IsPropagation {m' : ℕ} (j : Fin m ↪ Fin m') (l : S.points → D.Label)
    (Φ : Module.Dual ℂ (StateSpace D l m)) (Φ' : Module.Dual ℂ (StateSpace D l m')) : Prop :=
  ∀ (u : ∀ i : PointIndex S m, D.module (pointWeight D l i))
      (u' : ∀ i : PointIndex S m', D.module (pointWeight D l i)),
    (∀ p, u' (Sum.inl p) = u (Sum.inl p)) → (∀ k, u' (Sum.inr (j k)) = u (Sum.inr k)) →
      (∀ k ∉ Set.range j, u' (Sum.inr k) = D.highestVector LabelSet.one) →
        Φ' (PiTensorProduct.tprod ℂ u') = Φ (PiTensorProduct.tprod ℂ u)

/-- Sugawara's operator `L n` on the integrable module of a weight, for the invariant form. -/
def sugawaraOperator (w : D.Label) (n : ℤ) : Module.End ℂ (D.module w) :=
  (AffineLaurent.currents (D.rep w) (D.isSmoothModule_rep w)).sugawara
    D.form_nondegenerate (Module.finBasis ℂ D.algebra)
    D.form_symm (D.coxeter : ℂ) n

/-- Each vector is killed by the operators `L n` of high index. -/
theorem exists_sugawaraOperator_apply_eq_zero (w : D.Label) (u : D.module w) :
    ∃ b : ℤ, ∀ n, b < n → sugawaraOperator D w n u = 0 :=
  (AffineLaurent.currents (D.rep w)
    (D.isSmoothModule_rep w)).exists_sugawara_apply_eq_zero _ _ _ u

/-- The operator of the vector field `ℓ(s) d/ds` on the module of a weight: `-∑ aₖ L (k - 1)`
for `ℓ = ∑ aₖ sᵏ`, whose bracket with a loop `f ⊗ x` is `ℓ f' ⊗ x`. -/
def fieldOperator (w : D.Label) (ℓ : LaurentSeries ℂ) : Module.End ℂ (D.module w) :=
  -LaurentSeries.seriesOperator (exists_sugawaraOperator_apply_eq_zero D w)
    (HahnSeries.single (-1) 1 * ℓ)

/-- The **operator of a motion**, by the Sugawara construction: for expansions `ℓ i` at the
points, the sum over the points of the operator of `ℓ i` on the factor there. -/
def motionOperator (l : S.points → D.Label) (ℓ : PointIndex S m → LaurentSeries ℂ) :
    Module.End ℂ (StateSpace D l m) :=
  haveI := Classical.decEq (PointIndex S m)
  ∑ i, PiTensorProduct.map
    (Function.update (fun _ => LinearMap.id) i (fieldOperator D (pointWeight D l i) (ℓ i)))

end LevelVacua

end
